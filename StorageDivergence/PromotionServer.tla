----------------------- MODULE PromotionServer -----------------------
(**************************************************************************)
(* Server module for PostgreSQL with timeline support and pg_rewind.      *)
(* Operators are functional: take a server record, return a new one.      *)
(* Used via INSTANCE in the Promotion spec.                               *)
(**************************************************************************)
EXTENDS Sequences, Naturals

CONSTANT EndOfRecovery
\* symbolic WAL record type for end-of-recovery
WriteRecord == Nat \union { EndOfRecovery }
\* client write IDs are >0, system records = 0 or special values
\* WAL entry: write ID (0 = system record, >0 = client write), LSN, timeline
WalEntry == [write:WriteRecord, lsn:Nat \ { 0 }, timeline:Nat \ { 0 } ]

\* Initial server state on the given timeline
InitServer(tl) ==
  [ storage |-> {},
    wal |-> <<>>,
    lsn |-> 0,
    timeline |-> tl,
    replayIndex |-> 0,
    nextWrite |-> 1
  ]


\* --- Primary operations ---
\* Commit: append WAL entry with unique write ID, advance LSN.
\* The primary is always fully replayed.
Commit(srv, lsnIncr) ==
  LET newLsn == srv.lsn + lsnIncr
      entry ==
        [ write |-> srv.nextWrite, lsn |-> newLsn, timeline |-> srv.timeline ]
  IN [ storage |-> srv.storage \cup { srv.nextWrite },
        wal |-> Append(srv.wal, entry),
        lsn |-> newLsn,
        timeline |-> srv.timeline,
        replayIndex |-> Len(srv.wal) + 1,
        nextWrite |-> srv.nextWrite + 1
      ]


\* --- Standby operations ---
\* Receive a single WAL entry from the primary (append to local WAL)
ReceiveWalEntry(srv, entry) ==
  [srv EXCEPT !.wal = Append(@, entry), !.lsn = entry.lsn]

\* Replay the next pending WAL entry.
\* EndOfRecovery advances the server's timeline (matching PostgreSQL's
\* replayTLI update on XLOG_END_OF_RECOVERY), so a standby that replays
\* a promotion record from TL N will promote to TL N+1, not N.
\* Refs:
\*   xlogrecovery.c: ApplyWalRecord() — XLOG_END_OF_RECOVERY case sets
\*     newReplayTLI = xlrec.ThisTimeLineID then assigns *replayTLI = newReplayTLI
\*   xlog_internal.h: xl_end_of_recovery — ThisTimeLineID field
Replay(srv) ==
  LET entry == srv.wal[srv.replayIndex + 1]
  IN [srv EXCEPT
      !.storage =
        IF entry.write /= EndOfRecovery THEN @ \cup { entry.write } ELSE @,
      !.timeline =
        IF entry.write = EndOfRecovery THEN entry.timeline ELSE @,
      !.replayIndex = @ + 1]


\* --- Promotion ---
\* Promote standby to primary: increment timeline and write
\* end-of-recovery WAL record (matches PostgreSQL's XLOG_END_OF_RECOVERY).
\* The record advances the LSN on the new timeline, which affects
\* standby selection if the new primary crashes before replicating.
Promote(srv, lsnIncr) ==
  LET newTl == srv.timeline + 1
      newLsn == srv.lsn + lsnIncr
      entry == [ write |-> EndOfRecovery, lsn |-> newLsn, timeline |-> newTl ]
  IN [ storage |-> srv.storage,
        wal |-> Append(srv.wal, entry),
        lsn |-> newLsn,
        timeline |-> newTl,
        replayIndex |-> Len(srv.wal) + 1,
        nextWrite |-> srv.nextWrite
      ]


\* --- Rewind (pg_rewind) ---
\* Collect write IDs from a WAL sequence
RECURSIVE WriteSet(_,_)
WriteSet(entries, idx) ==
  IF idx > Len(entries)
  THEN {}
  ELSE LET w == entries[idx].write
           rest == WriteSet(entries, idx + 1)
    IN IF w /= EndOfRecovery THEN { w } \cup rest ELSE rest

\* Rewind server to forkIdx: truncate WAL, recompute storage
Rewind(srv, forkIdx) ==
  LET clampIdx == IF forkIdx > Len(srv.wal) THEN Len(srv.wal) ELSE forkIdx
      truncWal == IF clampIdx > 0 THEN SubSeq(srv.wal, 1, clampIdx) ELSE <<>>
      newLsn == IF clampIdx > 0 THEN truncWal[clampIdx].lsn ELSE 0
  IN [ storage |-> WriteSet(truncWal, 1),
        wal |-> truncWal,
        lsn |-> newLsn,
        timeline |-> srv.timeline,
        replayIndex |-> clampIdx,
        nextWrite |-> srv.nextWrite
      ]


\* --- Queries ---
Lsn(srv) == srv.lsn
WalLen(srv) == Len(srv.wal)
Wal(srv) == srv.wal
Timeline(srv) == srv.timeline
CanReplay(srv) == srv.replayIndex < Len(srv.wal)

\* WAL entries after index fromIdx
WalEntriesAfter(srv, fromIdx) ==
  IF fromIdx < Len(srv.wal)
  THEN SubSeq(srv.wal, fromIdx + 1, Len(srv.wal))
  ELSE <<>>

\* Last WAL index with timeline <= tl (the fork point)
ForkIndex(srv, tl) ==
  LET indices == {i \in 1 .. Len(srv.wal): srv.wal[i].timeline <= tl}
  IN IF indices = {} THEN 0 ELSE CHOOSE i \in indices: \A j \in indices: j <= i


\* --- Type checking ---
ServerTypeOK(srv) ==
  /\ srv.storage \subseteq Nat \ { 0 }
  \* client write IDs start at 1; 0 is never assigned
  /\ srv.wal \in Seq(WalEntry)
  /\ srv.lsn \in Nat
  /\ srv.timeline \in Nat \ { 0 }
  /\ srv.replayIndex \in Nat
  /\ srv.replayIndex <= Len(srv.wal)
  /\ srv.nextWrite \in Nat \ { 0 }

=========================================================================
