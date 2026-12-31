package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi

// Every tuning constant of propagation, in one place so that each can be read against the others.

// Cancellation polls. Each mask is a power of two minus one so the poll gate is a single `and`.
internal const val PROPAGATION_CANCEL_POLL_MASK: Int = 1023

// Fires a runToFixpoint must exceed before its cancellation poll engages, so only a runaway fixpoint (an O(span)
// bound crawl) pays for it. A multiple of PROPAGATION_CANCEL_POLL_MASK + 1 so the aligned poll lands on it. A floor
// counts fires while a deadline is spent in work, so atom-allocating fires can overrun it; BacktrackParams has a
// per-run override.
@InternalKlauseApi
const val PROPAGATION_CANCEL_FLOOR: Int = 1 shl 20

// Poll the deadline every 4096 propagated literals.
internal const val NATIVE_CANCEL_POLL_MASK: Int = 0xFFF

// Postings and scanned clause literals handled in one unpolled native BCP chunk before consulting StopPolling
// or the unbounded watch-visit gate. Divides StopPolling's 1024 quantum and NATIVE_CANCEL_POLL_MASK + 1 (4096),
// keeping short watch lists and clauses free of heap counter writes while bounding long-scan stop latency.
internal const val NATIVE_WATCH_POLL_STRIDE: Int = 256

// The same gate over the terms of the native lane's objective cutoff.
internal const val NATIVE_CUTOFF_CANCEL_POLL_MASK: Int = 0xFFF

// Sample non-root fixpoint wall time every 64 calls (power of two minus one) to avoid two monotonic clock
// reads per propagation on the CDCL hot path while keeping aggregate propagation timing unbiased.
internal const val PROPAGATION_TIMING_SAMPLE_SHIFT: Int = 6
internal const val PROPAGATION_TIMING_SAMPLE_MASK: Int = (1 shl PROPAGATION_TIMING_SAMPLE_SHIFT) - 1

// Steps between two token reads of a learned-row cleanup, once it has run that many steps.
internal const val CLEANUP_CANCEL_POLL_INTERVAL: Int = 64

// Visits between two yields while the propagation indexes are prepared.
internal const val PROPAGATION_PREPARATION_BATCH_SIZE: Int = 256

// Propagation schedule: scans at most this prefix (stopping early when head work is at or below the threshold),
// and forces head selection after this many bypasses.
internal const val PROPAGATION_SCHEDULE_LOOKAHEAD: Int = 8
internal const val PROPAGATION_SCHEDULE_MAX_SELECTION_WORK: Int = 2 * PROPAGATION_SCHEDULE_LOOKAHEAD - 1
internal const val PROPAGATION_SCHEDULE_MAX_BYPASSES: Int = 8

// Atom keys staged before a merge into the main run. Below this the array shift is cheaper than the bookkeeping.
internal const val ATOM_MIN_PENDING: Int = 8

// Native watch lists: postings below the tail floor or byte budgets above the cap stay paged instead of promoting
// or shrinking. Admission charges extra retained capacity; shrink can withdraw credit without funding a new copy.
// Contiguous flat arrays double on growth up to NATIVE_POSTING_SIZE and halve on trim only when live postings drop
// to at most 1 / NATIVE_CONTIGUOUS_TRIM_DIVISOR of capacity while staying at least NATIVE_CONTIGUOUS_MIN_CAPACITY,
// avoiding trim/grow thrashing across transient false sweeps. Paged tails start their first overflow page at
// NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE before growing to full page size, while later pages allocate full size.
// Up to NATIVE_WATCH_SPARE_TAIL_LIMIT released initial-sized overflow arrays are pooled LIFO to keep reused tails
// L1-hot without retaining empty arrays per literal across GCs; excess released tails are left for GC.
internal const val NATIVE_MIN_TAIL_POSTINGS: Int = 16
internal const val NATIVE_CONTIGUOUS_MIN_CAPACITY: Int = NATIVE_MIN_TAIL_POSTINGS * 4
internal const val NATIVE_CONTIGUOUS_TRIM_DIVISOR: Int = 4
internal const val NATIVE_WATCH_FIRST_PAGE_INITIAL_SIZE: Int = 4
internal const val NATIVE_WATCH_SPARE_TAIL_LIMIT: Int = 32
internal const val NATIVE_CONTIGUOUS_BYTE_BUDGET: Long = 16L * NATIVE_POSTING_SIZE * Long.SIZE_BYTES
internal const val NATIVE_CONTIGUOUS_COPY_LIMIT: Long = NATIVE_CONTIGUOUS_BYTE_BUDGET * 4L

// Native base watch positions: promote up to 256K base clauses into a flat byte array; wider models stay paged.
internal const val NATIVE_BASE_WATCH_MAX_CONTIGUOUS_BYTES: Int = 262_144

// Flat general-lane learned clause watch lists: the literal-indexed directory starts at
// FLAT_WATCH_DIRECTORY_INITIAL_CAPACITY (doubling as atoms materialize), each per-literal backing array starts at
// FLAT_WATCH_INITIAL_CAPACITY to keep unwatched atom/Boolean footprints low, and shrinks after retirement cleanup
// when live entries drop below 1 / FLAT_WATCH_TRIM_DIVISOR.
internal const val FLAT_WATCH_DIRECTORY_INITIAL_CAPACITY: Int = 32
internal const val FLAT_WATCH_INITIAL_CAPACITY: Int = 4
internal const val FLAT_WATCH_TRIM_DIVISOR: Int = 2

// Binary and ternary flat learned clauses forcing an integer atom pass a 1- or 2-literal array directly, which is
// smaller than a 6-int lazy marker; longer clauses record a constant-size lazy reason and materialize only on conflict.
internal const val FLAT_CLAUSE_EAGER_ATOM_REASON_MAX_LEN: Int = 3

// Learned clauses at or below this LBD already belong to the permanent glue tier, so conflict-use LBD
// recomputation skips them to avoid redundant level scans.
internal const val LEARNED_LBD_RECOMPUTE_FLOOR: Int = 2

// Learned PB watch-posting budget: clauses take two watch postings per row, so PB rows are capped at twice the
// learned-clause cap in total postings and reduced to half that ceiling on trigger to amortize retirement passes.
internal const val PB_POSTING_CAP_PER_CLAUSE: Long = 2L
internal const val PB_POSTING_REDUCE_DIVISOR: Long = 2L

// When at most 1/PB_HEAVY_SORT_RATIO of a learned PB row's terms exceed its minimum weight (typical of unweighted
// MaxSAT rows), partition heavy terms ahead of the uniform tail instead of sorting the full array.
internal const val PB_HEAVY_SORT_RATIO: Int = 4

// Learned row reclamation: the work charged per row; remaining work defers to the next cleanup pass.
internal const val CAP_ROW_INSPECTION_WORK: Long = 4L
internal const val CAP_ROW_POLICY_WORK: Long = 32L - CAP_ROW_INSPECTION_WORK

// Reasons and explanations: wider hole blocks fall back to the decision-cut reason; wider sparse historical domains
// decline raw endpoint support; replay visits past the limit return SearchAtomPremise.Unavailable.
internal const val MAX_HOLE_CITATIONS: Int = 4096
internal const val INTEGER_ENDPOINT_WALK: Int = 64
internal const val SHARED_PREMISE_VISIT_LIMIT: Int = 4096

// Assumption core projection: exceeding visits, literal width, or resolution steps returns null and keeps the
// unprojected assumption core.
internal const val CORE_PROJECTION_WORK_LIMIT: Int = 8_192
internal const val CORE_PROJECTION_MAX_LITERALS: Int = 128
internal const val CORE_PROJECTION_MAX_STEPS: Int = 128

// Bound each retained explanation workspace by its number of source terms; larger workspaces are transient.
internal const val RETAINED_REASON_TERMS: Int = 4096

// Largest active-index scratch retained on a propagation state (at most 64 KiB); larger scans allocate transiently.
internal const val RETAINED_ACTIVE_INDEX_SCRATCH: Int = 16_384

// Arithmetic learning trace: attachments exceeding these caps are omitted from the diagnostic trace.
internal const val TRACE_ATTACHMENT_COORDINATE_LIMIT: Int = 1024
internal const val TRACE_ATTACHMENT_JOURNAL_LIMIT: Int = 4096

// Cap on admitted row lineages retained in one capture; later windows record only uses of earlier rows.
internal const val TRACE_STORED_IDENTITY_LIMIT: Int = 64

// Adaptive backoff for integer-row conflict learning when admission stalls. Skipped conflicts fall back to the
// clausal 1UIP resolvent without invoking the integer learner, while any row admission resets the stride to 1.
// Sixteen consecutive non-admitting attempts keep worst-case warmup overhead near 4M work (16 * the per-conflict
// work allowance) before throttling, leaving productive runs unthrottled across brief dry spells. Capping the
// doubling stride at 256 bounds steady-state probe overhead below 0.5% of arithmetic-seeded conflicts while
// ensuring a stalled session re-probes within 256 conflicts if search enters a productive region.
internal const val INTEGER_LEARNING_BACKOFF_WARMUP: Int = 16
internal const val INTEGER_LEARNING_BACKOFF_MAX_STRIDE: Int = 256

// Variable-to-parity-system CSR routing uses a dense offset array while `maxVar <= postings * factor + slack`,
// matching `AffineXorSeed`'s dense/sparse cutoff: 4 bytes per dense slot stays smaller than a 2x-loaded primitive
// open-addressed map (~16 bytes per entry) within this ratio, and sparse high-id blocks switch to the map.
internal const val PARITY_ROUTING_DENSE_FACTOR: Long = 4L
internal const val PARITY_ROUTING_DENSE_SLACK: Long = 64L
