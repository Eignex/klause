package com.eignex.klause.localsearch

// Every tuning constant of local search that is not a float margin, in one place so that each can be read
// against the others. The float margins of its real-variable moves are in `RealSearchMargins.kt`.

// Elements one step of a resumable operation covers before it yields or polls for cancellation.
internal const val INITIALIZATION_BATCH: Int = 256
internal const val INITIAL_FACTOR_BATCH: Int = 256
internal const val LOCAL_SEARCH_OPERATION_BATCH: Int = 256
internal const val LOCAL_SEARCH_PROJECTION_BATCH: Int = 256
internal const val PARTITION_SEQUENCE_BATCH: Int = 256
internal const val BOOLEAN_REPAIR_CANCEL_BATCH: Int = 256

// Cancellation polls of the walks.
internal const val LS_CANCEL_CHECK_INTERVAL: Int = 1024

// The optimize loop shrinks its poll window toward this, so the deadline holds within about this margin.
internal const val LS_CANCEL_CHECK_TARGET_MS: Long = 50

// A power of two: it masks the countdown.
internal const val LS_CANCEL_CLOCK_STRIDE: Int = 16

// Loose enough that a normally tuned window never trips it.
internal const val LS_CANCEL_OVERRUN_FACTOR: Long = 4

// Large enough for a stable acceptance-ratio estimate, small enough that schedules react often.
internal const val ROUND_FEEDBACK_STEPS: Int = 1024

// Graph visits of the Boolean repair closure that cost one unit of work.
internal const val BOOLEAN_REPAIR_VISITS_PER_WORK: Long = 128_000L

// Hundreds of implied rows then weigh about as much as a handful of structural ones, so early descent follows
// the real feasible region.
internal const val IMPLIED_FACTOR_INITIAL_WEIGHT: Double = 0.1

// Each candidate costs up to two propagations, and an uncapped build materializes an O(numBoolVars²) adjacency.
internal const val IMPLICATION_SEED_MAX_CANDIDATES: Int = 2_048

// Short windows favour early schedules and can keep the resource profile dense.
internal const val SCHEDULE_WINDOW: Long = 1L shl 20

// Values drawn from a domain too wide to walk.
internal const val WIDE_DOMAIN_DRAWS: Int = 16

// Bits of the widest anchored draw: values within about a million of the anchor.
internal const val ANCHORED_DRAW_BITS: Int = 20

// Captured candidates hold one assignment copy each, so a batch stays small whatever the objective would accept.
internal const val SCORED_OBJECTIVE_MAX_BATCH: Int = 64

// Repairs of a defined variable through its definition: the nesting they follow, the moves one of them offers
// and the widest domain whose values they walk.
internal const val REPAIR_MAX_DEPTH: Int = 16
internal const val REPAIR_MAX_ALTERNATIVES: Int = 4
internal const val REPAIR_MAX_CHOICE_VALUES: Long = 32L
internal const val POWER_REPAIR_MAX_DEPTH: Int = 16
internal const val ELEMENT_REPAIR_MAX_POSITIONS: Int = 32
internal const val LITERAL_CHANNEL_MAX_VISITS: Int = 64
internal const val PRODUCT_REPAIR_MAX_PER_PREDICATE: Int = 4
internal const val AFFINE_INDEX_MAX_COORDINATE_VALUES: Long = 64L
internal const val AFFINE_INDEX_MAX_ALIAS_DEPTH: Int = 16

// Repairs of a defined Boolean, and the implied rows such a repair aligns.
internal const val BOOLEAN_DEFINITION_MAX_FOLD_PARTS: Int = 64
internal const val BOOLEAN_DEFINITION_MAX_VISITS: Int = 128
internal const val BOOLEAN_DEFINITION_MAX_MEMBERSHIP_SCAN: Long = 32L
internal const val BOOLEAN_DEFINITION_MAX_IMPLIED_SCAN: Int = 64
internal const val BOOLEAN_DEFINITION_MAX_IMPLIED_ROWS: Int = 4

// Move variants that keep the value an element constraint selects.
internal const val MAX_ELEMENT_PRESERVING_PROBES: Int = 4
internal const val MAX_PRESERVED_ELEMENT_SELECTIONS: Int = 32

// Real-set moves between scheduled re-summations of the rows over continuous columns.
internal const val REAL_REFRESH_INTERVAL: Int = 4096

// Newton steps on the reals that equations compute.
internal const val REAL_EQUATION_NEWTON_ROUNDS: Int = 12

// Ordinary steps an open side reaches in one move.
internal const val REAL_MOVE_OPEN_REACH: Double = 8.0

// Ratio between the successive step lengths tried along a line.
internal const val REAL_MOVE_STEP_RATIO: Double = 4.0

// Initial sizes of growing buffers.
internal const val MOVE_SINK_INITIAL_CAPACITY: Int = 16
internal const val MOVE_DELTAS_INITIAL_ENTRIES: Int = 16
internal const val CHANNELING_SINK_INITIAL_PARTS: Int = 4
internal const val REAL_MOVE_INITIAL_PARTNERS: Int = 4

// Size of a recorded residual: the factors, the coordinates and terms of each, and the bits of a printed value.
internal const val RESIDUAL_MAX_FACTORS: Int = 8
internal const val RESIDUAL_MAX_COORDINATES: Int = 16
internal const val RESIDUAL_MAX_SCALAR_BITS: Int = 256
