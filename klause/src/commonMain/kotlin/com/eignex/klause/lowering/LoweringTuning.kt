package com.eignex.klause.lowering

// Bit-vector slice materialization: chunk size for cancellation polling while copying one backing
// leaf array into an incrementally grown literal buffer, matching `QUOTED_SYMBOL_SCAN_POLL_CADENCE`
// so wide leaves respond promptly to cancellation without paying per-bit callback overhead.
internal const val INT_BIT_SLICE_COPY_POLL_CADENCE: Int = 64

// Recorded clause and literal limits for [ProblemRecorder] during eager lowering into a factor
// problem. Four times the live SMT session's eager bit-vector clause budget (`262,144`) keeps
// typical and large circuits (up to ~900k clauses) inside the lowered portfolio model while
// bounding the recorded clause buffer and materialized `Clause` array to ~100 MiB during lowering
// so wide-word scripts stay well within a 2.5 GiB heap alongside presolve, portfolio workers, and
// a paused live session. Exceeding either limit throws [RecordedClauseLimitExceeded]: single-query
// SMT runs hand back to their paused live session, snapshot callers route to a lazy incremental
// session (blasting wide words on demand), and runs that opted out of session execution end cleanly
// as `UNKNOWN` instead of exhausting the heap.
internal const val RECORDED_CLAUSE_LIMIT: Int = 1_048_576
internal const val RECORDED_CLAUSE_LITERAL_LIMIT: Int = RECORDED_CLAUSE_LIMIT * 4
