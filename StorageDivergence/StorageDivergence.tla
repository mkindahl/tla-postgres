----------------------- MODULE StorageDivergence -----------------------
(**************************************************************************)
(* Variant of the Promotion model that demonstrates the storage           *)
(* inconsistency caused by the duplicate-timeline bug.                   *)
(*                                                                        *)
(* The only behavioural change from Promotion.tla is in StandbyReconnect: *)
(* the WAL-prefix guard is removed, allowing a server on the same         *)
(* timeline as the primary but with diverged WAL to reconnect anyway.     *)
(* This mirrors what PostgreSQL does: pg_rewind declares no rewind needed  *)
(* when source and target are on the same timeline, so the standby        *)
(* connects and streams from its current LSN without truncating its        *)
(* diverged history.                                                      *)
(*                                                                        *)
(* The StorageConsistency invariant then detects that the reconnected     *)
(* standby's storage contains write IDs absent from the primary.         *)
(**************************************************************************)
EXTENDS Sequences, Naturals, FiniteSets, TLC

CONSTANTS Servers,    \* set of server IDs
         Clients,    \* set of client IDs
         InitPrimary,    \* server ID for the initial primary
         MaxLsnIncr,    \* max LSN increase per commit
         MaxCrashes,    \* max number of primary crashes to explore
         SyncStandbys,    \* number of standbys that must ack before commit (ANY N)
         EndOfRecovery
ASSUME InitPrimary \in Servers
ASSUME MaxLsnIncr \in Nat \ { 0 }
ASSUME MaxCrashes \in Nat \ { 0 }
ASSUME SyncStandbys \in Nat \ { 0 }

PS == INSTANCE PromotionServer

\* --- Variables ---
VARIABLES
  server,    \* [Servers -> server record]
  role,    \* [Servers -> {"primary", "promoting", "standby", "down"}]
  connected,    \* [Servers -> BOOLEAN] — standby connected to primary
  clientStatus,    \* [Clients -> {"idle", "waiting"}]
  pendingCommits,    \* set of [client |-> c, lsn |-> n] awaiting sync ack
  ackedCommitLsns,    \* set of Nat — LSNs of commits acked to clients (history)
  sentIdx,    \* [Servers -> Nat] — WAL index sent to each standby
  ackedLsn,    \* [Servers -> Nat] — LSN acked by each standby (primary's view)
  clientReq,    \* [Clients -> Seq(String)] — commit requests, client -> primary
  clientResp,    \* [Clients -> Seq(String)] — commit acks, primary -> client
  replChan,    \* [Servers -> Seq(WalEntry)] — WAL replication, primary -> standby
  ackChan,    \* [Servers -> Seq(Nat)] — LSN acks, standby -> primary
  crashCount
vars ==
  << server,
     role,
     connected,
     clientStatus,
     pendingCommits,
     ackedCommitLsns,
     sentIdx,
     ackedLsn,
     clientReq,
     clientResp,
     replChan,
     ackChan,
     crashCount
  >>


\* --- Helpers ---
HasPrimary == \E s \in Servers: role[s] = "primary"

ThePrimary == CHOOSE s \in Servers: role[s] = "primary"

\* --- Init ---
InitPrimaryServer == PS!Commit(PS!InitServer(1), 4)

Init ==
  /\ server =
       [s \in Servers |->
         IF s = InitPrimary THEN InitPrimaryServer ELSE PS!InitServer(1)
       ]
  /\ role = [s \in Servers |-> IF s = InitPrimary THEN "primary" ELSE "standby"]
  /\ connected = [s \in Servers |-> s /= InitPrimary]
  /\ clientStatus = [c \in Clients |-> "idle"]
  /\ pendingCommits = {}
  /\ ackedCommitLsns = {}
  /\ sentIdx = [s \in Servers |-> 0]
  /\ ackedLsn = [s \in Servers |-> 0]
  /\ clientReq = [c \in Clients |-> <<>>]
  /\ clientResp = [c \in Clients |-> <<>>]
  /\ replChan = [s \in Servers |-> <<>>]
  /\ ackChan = [s \in Servers |-> <<>>]
  /\ crashCount = 0


\* ================================================================
\* Helper definitions
\* ================================================================
\* A "best candidate" for promotion is a connected standby with the most
\* advanced WAL position, as measured by timeline and LSN.  This is the one that
\* pg_autoctl would choose to promote, and the one that pg_rewind would compare
\* against when deciding whether a standby needs rewinding.
BestCandidate(s) ==
  /\ s \in Servers
  /\ role[s] = "standby"
  /\ \A t \in Servers:
       role[t] = "standby" =>
         \/ PS!Timeline(server[t]) < PS!Timeline(server[s])
         \/ /\ PS!Timeline(server[t]) = PS!Timeline(server[s])
            /\ PS!Lsn(server[t]) <= PS!Lsn(server[s])


\* ================================================================
\* Client Actions
\* ================================================================
\* Client c sends a commit request to the primary.  The request is buffered
\* until the primary processes it and sends a commit ack back to the client.
ClientRequest(c) ==
  /\ clientStatus[c] = "idle"
  /\ HasPrimary
  /\ clientReq' = [clientReq EXCEPT ![c] = Append(@, "commit")]
  /\ clientStatus' = [clientStatus EXCEPT ![c] = "waiting"]
  /\ UNCHANGED << server,
        role,
        connected,
        pendingCommits,
        ackedCommitLsns,
        sentIdx,
        ackedLsn,
        clientResp,
        replChan,
        ackChan,
        crashCount
     >>

\* Client receives a response from the primary.  The response is buffered until
\* the client processes it and becomes idle again.
ClientResponse(c) ==
  /\ clientResp[c] /= <<>>
  /\ clientResp' = [clientResp EXCEPT ![c] = Tail(@)]
  /\ clientStatus' = [clientStatus EXCEPT ![c] = "idle"]
  /\ UNCHANGED << server,
        role,
        connected,
        pendingCommits,
        ackedCommitLsns,
        sentIdx,
        ackedLsn,
        clientReq,
        replChan,
        ackChan,
        crashCount
     >>



\* ================================================================
\* Primary Operations
\* ================================================================
\* Primary processes a client commit request: appends to WAL, updates storage,
\* and adds to pending commits awaiting sync ack from standbys.
PrimaryProcessCommit ==
  /\ HasPrimary
  /\ LET p == ThePrimary
     IN \E c \in Clients:
           /\ clientReq[c] /= <<>>
           /\ \E lsnIncr \in 1 .. MaxLsnIncr:
                LET newLsn == server[p].lsn + lsnIncr
                IN /\ server' =
                        [server EXCEPT ![p] = PS!Commit(server[p], lsnIncr)]
                   /\ pendingCommits' =
                        pendingCommits \cup { [ client |-> c, lsn |-> newLsn ] }
                   /\ clientReq' = [clientReq EXCEPT ![c] = Tail(@)]
  /\ UNCHANGED << role,
        connected,
        clientStatus,
        ackedCommitLsns,
        sentIdx,
        ackedLsn,
        clientResp,
        replChan,
        ackChan,
        crashCount
     >>

\* Primary processes a client commit request with no writes: still appends a WAL
\* entry and advances the LSN, but does not update storage.
PrimarySendWal(s) ==
  /\ HasPrimary
  /\ LET p == ThePrimary
     IN /\ role[s] = "standby"
        /\ connected[s]
        /\ sentIdx[s] < PS!WalLen(server[p])
        /\ LET entries == PS!WalEntriesAfter(server[p], sentIdx[s])
           IN /\ replChan' = [replChan EXCEPT ![s] = @ \o entries]
              /\ sentIdx' = [sentIdx EXCEPT ![s] = PS!WalLen(server[p])]
  /\ UNCHANGED << server,
        role,
        connected,
        clientStatus,
        pendingCommits,
        ackedCommitLsns,
        ackedLsn,
        clientReq,
        clientResp,
        ackChan,
        crashCount
     >>

\* Primary processes a client commit request that generates no WAL entry: still
\* advances the LSN, but does not update storage or pending commits.
PrimaryReceiveAck(s) ==
  /\ HasPrimary
  /\ ackChan[s] /= <<>>
  /\ ackedLsn' = [ackedLsn EXCEPT ![s] = Head(ackChan[s])]
  /\ ackChan' = [ackChan EXCEPT ![s] = Tail(@)]
  /\ UNCHANGED << server,
        role,
        connected,
        clientStatus,
        pendingCommits,
        ackedCommitLsns,
        sentIdx,
        clientReq,
        clientResp,
        replChan,
        crashCount
     >>

\* Primary checks pending commits to see if any have received enough sync acks
\* to confirm the commit to the client.  If so, sends commit ack to client and
\* moves the commit from pending to acked.
PrimaryConfirmCommits ==
  /\ HasPrimary
  /\ LET confirmed ==
           {pc \in pendingCommits:
             Cardinality({s \in Servers:
                   role[s] = "standby" /\ ackedLsn[s] >= pc.lsn
                 }) >=
               SyncStandbys
           }
     IN /\ confirmed /= {}
        /\ LET confirmedClients == {pc.client: pc \in confirmed}
               confirmedLsns == {pc.lsn: pc \in confirmed}
           IN /\ clientResp' =
                   [c \in Clients |->
                     IF c \in confirmedClients
                     THEN Append(clientResp[c], "commit_ack")
                     ELSE clientResp[c]
                   ]
              /\ ackedCommitLsns' = ackedCommitLsns \cup confirmedLsns
        /\ pendingCommits' = pendingCommits \ confirmed
  /\ UNCHANGED << server,
        role,
        connected,
        clientStatus,
        sentIdx,
        ackedLsn,
        clientReq,
        replChan,
        ackChan,
        crashCount
     >>



\* ================================================================
\* Standby Operations
\* ================================================================
\* Standby receives the next WAL entry from the primary and appends it to its
\* storage.  This models the replication of commits with no writes, which still
\* generate WAL entries and advance the LSN, but do not update storage or
\* pending commits.
ReceiveWalEntry(s) ==
  /\ replChan[s] /= <<>>
  /\ server' =
       [server EXCEPT ![s] = PS!ReceiveWalEntry(server[s], Head(replChan[s]))]
  /\ replChan' = [replChan EXCEPT ![s] = Tail(@)]
  /\ UNCHANGED << role,
        connected,
        clientStatus,
        pendingCommits,
        ackedCommitLsns,
        sentIdx,
        ackedLsn,
        clientReq,
        clientResp,
        ackChan,
        crashCount
     >>

\* Standby acknowledges the next WAL entry to the primary, advancing the
\* primary's view of the standby's LSN.  This models the replication of commits
\* with no writes, which still generate WAL entries and advance the LSN, but do
\* not update storage or pending commits.
AckWalEntry(s) ==
  /\ connected[s]
  /\ PS!Lsn(server[s]) > 0
  /\ IF ackChan[s] = <<>>
     THEN TRUE
     ELSE PS!Lsn(server[s]) > ackChan[s][Len(ackChan[s])]
  /\ ackChan' = [ackChan EXCEPT ![s] = Append(@, PS!Lsn(server[s]))]
  /\ UNCHANGED << server,
        role,
        connected,
        clientStatus,
        pendingCommits,
        ackedCommitLsns,
        sentIdx,
        ackedLsn,
        clientReq,
        clientResp,
        replChan,
        crashCount
     >>

\* Standby replays the next WAL entry, applying it to storage and advancing the
\* LSN.  This models the replication of commits with writes, which generate WAL
\* entries that advance the LSN and update storage, but do not generate pending
\* commits or client responses.
ReplayWalEntry(s) ==
  /\ role[s] = "standby"
  /\ PS!CanReplay(server[s])
  /\ server' = [server EXCEPT ![s] = PS!Replay(server[s])]
  /\ UNCHANGED << role,
        connected,
        clientStatus,
        pendingCommits,
        ackedCommitLsns,
        sentIdx,
        ackedLsn,
        clientReq,
        clientResp,
        replChan,
        ackChan,
        crashCount
     >>



\* ================================================================
\* Failover Actions
\* ================================================================

\* Primary crashes: role changes to down, all servers disconnected, pending
\* commits cleared, clients reset to idle with empty buffers, replication and
\* ack channels cleared, and crash count incremented.
PrimaryCrash ==
  /\ HasPrimary
  /\ crashCount < MaxCrashes
  /\ LET p == ThePrimary
     IN /\ role' = [role EXCEPT ![p] = "down"]
        /\ connected' = [s \in Servers |-> FALSE]
        /\ pendingCommits' = {}
        /\ clientStatus' = [c \in Clients |-> "idle"]
        /\ clientReq' = [c \in Clients |-> <<>>]
        /\ clientResp' = [c \in Clients |-> <<>>]
        /\ replChan' = [s \in Servers |-> <<>>]
        /\ ackChan' = [s \in Servers |-> <<>>]
        /\ crashCount' = crashCount + 1
        /\ UNCHANGED << server, ackedCommitLsns, sentIdx, ackedLsn >>

\* Standby begins promotion: role changes to promoting, WAL replay continues
\* until the server is caught up with the primary's LSN, then promotion
\* completes. This models the case where a standby is promoted without crashing,
\* but is not fully caught up with the primary.
\*
\* The promotion process waits until the standby has replayed all WAL entries up
\* to the primary's current LSN, but does not wait for the standby to apply
\* those entries to storage.  This can lead to the standby being promoted with
\* unapplied WAL entries in its buffer, which are then applied after promotion
\* completes and cause the new primary's storage to diverge from the old
\* primary's.
BeginPromote(s) ==
  /\ ~HasPrimary
  /\ \A t \in Servers: role[t] /= "promoting"
  /\ BestCandidate(s)
  /\ ~PS!CanReplay(server[s])
  /\ \E lsnIncr \in 1 .. MaxLsnIncr:
       server' = [server EXCEPT ![s] = PS!Promote(server[s], lsnIncr)]
  /\ role' = [role EXCEPT ![s] = "promoting"]
  /\ UNCHANGED << connected,
        clientStatus,
        pendingCommits,
        ackedCommitLsns,
        sentIdx,
        ackedLsn,
        clientReq,
        clientResp,
        replChan,
        ackChan,
        crashCount
     >>

\* Promotion completes: role changes to primary, all servers disconnected, sent
\* and acked LSNs reset to 0 (since the new primary's WAL starts at LSN 0), and
\* all other state unchanged.
CompletePromote(s) ==
  /\ role[s] = "promoting"
  /\ role' = [role EXCEPT ![s] = "primary"]
  /\ connected' = [connected EXCEPT ![s] = FALSE]
  /\ sentIdx' = [t \in Servers |-> 0]
  /\ ackedLsn' = [t \in Servers |-> 0]
  /\ UNCHANGED << server,
        clientStatus,
        pendingCommits,
        ackedCommitLsns,
        clientReq,
        clientResp,
        replChan,
        ackChan,
        crashCount
     >>

\* Promoting server crashes: role changes to down, all servers disconnected,
\* pending commits cleared, clients reset to idle with empty buffers,
\* replication and ack channels cleared, and crash count incremented.  This
\* models the case where a standby is promoted and then crashes before promotion
\* completes, which can lead to the new primary having applied some but not all
\* of the old primary's WAL entries, and thus having storage that diverges from
\* the old primary's.   This is a different scenario from the standby crashing
\* during promotion, which is modelled by PrimaryCrash and does not lead to
\* storage divergence, since the standby's WAL entries are never applied to
\* storage until promotion completes.
PromotingCrash(s) ==
  /\ role[s] = "promoting"
  /\ crashCount < MaxCrashes
  /\ role' = [role EXCEPT ![s] = "down"]
  /\ crashCount' = crashCount + 1
  /\ UNCHANGED << server,
        connected,
        clientStatus,
        pendingCommits,
        ackedCommitLsns,
        sentIdx,
        ackedLsn,
        clientReq,
        clientResp,
        replChan,
        ackChan
     >>

\* Standby recovers from crash: role changes to standby, all other state
\* unchanged.
\*
\* This models the case where a standby crashes and recovers without being
\* promoted, which can lead to the standby reconnecting to the primary with a
\* diverged WAL and thus having storage that diverges from the primary's. This
\* is a different scenario from the primary crashing and the standby being
\* promoted, which is modelled by PrimaryCrash and does not lead to storage
\* divergence, since the standby's WAL entries are never applied to storage
\* until promotion completes.
ServerRecover(s) ==
  /\ role[s] = "down"
  /\ role' = [role EXCEPT ![s] = "standby"]
  /\ UNCHANGED << server,
        connected,
        clientStatus,
        pendingCommits,
        ackedCommitLsns,
        sentIdx,
        ackedLsn,
        clientReq,
        clientResp,
        replChan,
        ackChan,
        crashCount
     >>

\* pg_rewind always runs before a standby reconnects.
\* When the standby is on an older timeline, pg_rewind finds the fork point
\* in the primary's WAL and rewinds (correct behaviour).
\* When the standby is already on the same timeline as the primary, pg_rewind
\* declares no rewind is needed and the server streams from its current LSN —
\* even if its WAL has diverged from the primary's.  That is the bug: the
\* reconnected server brings write IDs into its storage that the current
\* primary never had.
StandbyConnect(s) ==
  /\ HasPrimary
  /\ LET p == ThePrimary
         forkIdx == PS!ForkIndex(server[p], PS!Timeline(server[s]))
         rewound == PS!Rewind(server[s], forkIdx)
     IN /\ s /= p
        /\ role[s] = "standby"
        /\ ~connected[s]
        /\ server' =
             [server EXCEPT
             ![s] =
             IF PS!Timeline(server[s]) = PS!Timeline(server[p])
             THEN [server[s] EXCEPT !.timeline = PS!Timeline(server[p])]
             ELSE [rewound EXCEPT !.timeline = PS!Timeline(server[p])]]
        /\ sentIdx' =
             [sentIdx EXCEPT
             ![s] =
             IF PS!Timeline(server[s]) = PS!Timeline(server[p])
             THEN PS!WalLen(server[s])
             ELSE PS!WalLen(rewound)]
        /\ connected' = [connected EXCEPT ![s] = TRUE]
  /\ UNCHANGED << role,
        clientStatus,
        pendingCommits,
        ackedCommitLsns,
        ackedLsn,
        clientReq,
        clientResp,
        replChan,
        ackChan,
        crashCount
     >>


\* ================================================================
\* Next state relation
\* ================================================================
Next ==
  \/ \E c \in Clients: ClientRequest(c)
  \/ \E c \in Clients: ClientResponse(c)
  \/ PrimaryProcessCommit
  \/ \E s \in Servers: PrimarySendWal(s)
  \/ \E s \in Servers: PrimaryReceiveAck(s)
  \/ PrimaryConfirmCommits
  \/ \E s \in Servers: role[s] = "standby" /\ ReceiveWalEntry(s)
  \/ \E s \in Servers: role[s] = "standby" /\ AckWalEntry(s)
  \/ \E s \in Servers: role[s] = "standby" /\ ReplayWalEntry(s)
  \/ PrimaryCrash
  \/ \E s \in Servers: role[s] = "standby" /\ BeginPromote(s)
  \/ \E s \in Servers: CompletePromote(s)
  \/ \E s \in Servers: PromotingCrash(s)
  \/ \E s \in Servers: ServerRecover(s)
  \/ \E s \in Servers: StandbyConnect(s)

Spec ==
  Init /\ [][Next]_vars /\ WF_vars(PrimaryProcessCommit) /\
      WF_vars(PrimaryConfirmCommits) /\
    \A s \in Servers: /\ WF_vars(PrimarySendWal(s))
                      /\ WF_vars(PrimaryReceiveAck(s))
                      /\ WF_vars(role[s] = "standby" /\ ReceiveWalEntry(s))
                      /\ WF_vars(role[s] = "standby" /\ AckWalEntry(s))
                      /\ WF_vars(role[s] = "standby" /\ ReplayWalEntry(s))
                      /\ WF_vars(role[s] = "standby" /\ BeginPromote(s))
                      /\ WF_vars(CompletePromote(s))
                      /\ WF_vars(ServerRecover(s))
                      /\ WF_vars(StandbyConnect(s))
      /\ \A c \in Clients: WF_vars(ClientResponse(c))

StateConstraint == \A s \in Servers: /\ PS!WalLen(server[s]) <= 3
                                     /\ PS!Lsn(server[s]) <= 6


\* ================================================================
\* Safety Properties
\* ================================================================
TypeOK ==
  /\ \A s \in Servers: PS!ServerTypeOK(server[s])
  /\ role \in [Servers -> { "primary", "promoting", "standby", "down" }]
  /\ connected \in [Servers -> BOOLEAN]
  /\ clientStatus \in [Clients -> { "idle", "waiting" }]
  /\ sentIdx \in [Servers -> Nat]
  /\ ackedLsn \in [Servers -> Nat]
  /\ ackedCommitLsns \subseteq Nat

SinglePrimary == Cardinality({s \in Servers: role[s] = "primary"}) <= 1

NoDataLoss ==
  HasPrimary =>
    LET p == ThePrimary
    IN \A lsn \in ackedCommitLsns:
          \E i \in 1 .. PS!WalLen(server[p]): server[p].wal[i].lsn = lsn

\* A connected standby must not have write IDs in storage that are absent
\* from the primary. Violated when a server with diverged WAL reconnects
\* without rewinding: it brings write IDs from its old history that the
\* current primary never had.
StorageConsistency ==
  HasPrimary =>
    LET p == ThePrimary
    IN \A s \in Servers:
          ( role[s] = "standby" /\ connected[s] ) =>
            server[s].storage \subseteq server[p].storage


\* ================================================================
\* Liveness Properties
\* ================================================================
EventualPromotion == ( ~HasPrimary ) ~> HasPrimary

EventualRecovery ==
  \A s \in Servers: ( role[s] = "down" ) ~> ( role[s] = "standby" )


\* ================================================================
\* Alias — extra expressions shown in TLC error traces
\* ================================================================
Alias ==
  [ downServers |-> {s \in Servers: role[s] = "down"},
    promotingServers |-> {s \in Servers: role[s] = "promoting"},
    primaryTimeline |->
      IF HasPrimary THEN PS!Timeline(server[ThePrimary]) ELSE 0,
    standbyTimeline |-> [s \in Servers |-> PS!Timeline(server[s])],
    serverStorage |-> [s \in Servers |-> server[s].storage],
    \* For each connected standby: write IDs it has that the primary does
      \* not (extra) and write IDs the primary has that it lacks (missing).
      storageVsPrimary |->
      IF ~HasPrimary
      THEN {}
      ELSE LET p == ThePrimary
        IN [s \in {t \in Servers: role[t] = "standby" /\ connected[t]} |->
              [ extra |-> server[s].storage \ server[p].storage,
                missing |-> server[p].storage \ server[s].storage
              ]
            ]
  ]

========================================================================
