# Storage Divergence After Duplicate-Timeline Reconnection

Models the data inconsistency that arises when a server affected by the
duplicate-timeline bug reconnects to the primary through `pg_rewind`. Because
`pg_rewind` declares no rewind is needed when source and target are on the
same timeline, the server connects with its diverged WAL history intact and
brings write IDs into its storage that the primary never had.

## The bug

The scenario requires two crashes to produce a duplicate timeline ID; the
storage divergence then happens at the reconnection step.

1. **s1** is primary on timeline 1. **s2** and **s3** are standbys.
2. **s1 crashes.**
3. **s1 recovers and begins promotion.** It writes `XLOG_END_OF_RECOVERY` for
   timeline 2 to its local WAL (`CreateEndOfRecoveryRecord()`,
   `src/backend/access/transam/xlog.c`). Because this record was never
   replicated and the corresponding `00000002.history` file was never
   archived, the other servers are unaware that timeline 2 is in use.
4. **s1 crashes again before completing promotion.** s1's WAL now contains
   a partial promotion record on timeline 2, and s1 has write IDs in its
   storage from its time as primary on timeline 1.
5. **s2 promotes independently.** `findNewestTimeLine()` finds no
   `00000002.history` file and promotes to timeline **2** — the same ID s1
   already used. The two servers now have timeline 2 with incompatible WAL
   histories.
6. **s1 recovers as a standby on timeline 2.** It calls `pg_rewind` against
   s2 (the new primary). Both are on timeline 2, so `pg_rewind` logs
   *"source and target cluster are on the same timeline"* and exits without
   rewinding (`pg_rewind.c`, `if (target_tli == source_tli)`).
7. **s1 reconnects and begins streaming from its current WAL position.**
   Its storage still contains the write IDs from step 4 that s2 never
   committed. `StorageConsistency` is violated.

## Running

```sh
make check
```

## Properties checked

### Safety (invariants)
- **TypeOK** — all variables have expected types
- **SinglePrimary** — at most one primary at any time
- **NoDataLoss** — every client-acked commit survives in the current primary's WAL
- **StorageConsistency** — no connected standby holds write IDs absent from the
  primary; violated when the diverged server reconnects via the same-timeline
  pg_rewind path

### Liveness (temporal)
- **EventualPromotion** — a primary is eventually elected after a crash
- **EventualRecovery** — crashed servers eventually recover to standby status

## Reading the trace

The `Alias` in the spec includes a `storageVsPrimary` field that shows, for
each connected standby, the write IDs it holds that the primary does not
(`extra`) and those it is missing (`missing`). The violation state will have a
non-empty `extra` set for the reconnected server.

The critical sequence in the counterexample trace is:

1. A server writes an end-of-recovery record and crashes mid-promotion
   (`BeginPromote` then `PromotingCrash`).
2. A second server independently promotes to the same timeline
   (`BeginPromote` then `CompletePromote`).
3. The first server recovers (`ServerRecover`).
4. `StandbyConnect` fires on the first server with matching timelines,
   connecting without rewind and exposing the write IDs in its storage.
