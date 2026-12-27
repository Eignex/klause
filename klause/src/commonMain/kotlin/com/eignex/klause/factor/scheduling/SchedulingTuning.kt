package com.eignex.klause.factor.scheduling

// Every tuning constant of the scheduling factors, in one place so that each can be read against the others.

// Structured swaps offered per proposal, and the attempts allowed for each swap; emission stops once reached.
internal const val SCHEDULING_STRUCTURED_SWAP_CAP: Int = 4
internal const val SCHEDULING_SWAP_ATTEMPT_STRIDE: Int = 8

// Widest horizon whose usage profile is stored slot by slot; wider horizons fall back to the event-list profile.
internal const val CUMULATIVE_MAX_DENSE_SLOTS: Int = 1 shl 20

// Repairs of an overloaded peak; emission stops once reached, and wider start domains draw this many random targets.
internal const val CUMULATIVE_MAX_SWAPS: Int = 4
internal const val CUMULATIVE_MAX_EVENT_SWAP_TRIALS: Int = 16
internal const val CUMULATIVE_MAX_DURATION_REPAIRS: Int = 16
internal const val CUMULATIVE_START_REPAIR_TARGETS: Int = 4

// Maximum overloaded tasks emitting start repair targets per pick; follows CUMULATIVE_MAX_DURATION_REPAIRS so start
// and duration repair budgets scale together. Remaining overloaded tasks are visited via a rotating cursor on
// subsequent picks.
internal const val CUMULATIVE_MAX_START_REPAIR_TASKS: Int = CUMULATIVE_MAX_DURATION_REPAIRS

// Relocations offered per proposal; emission stops once reached.
internal const val RELOCATION_MOVE_CAP: Int = 4

// Rectangle relocations: the rectangles tried, the candidates checked, and the rectangles one candidate may
// affect; exceeding any cap skips the candidate or stops proposing for that call.
internal const val DIFFN_RELOCATION_RECTANGLE_CAP: Int = 8
internal const val DIFFN_RELOCATION_PROBE_CAP: Int = 24
internal const val DIFFN_RELOCATION_AFFECTED_CAP: Int = 8

// Overlapping pairs and compound repairs processed per Diffn repair pick; follow DIFFN_RELOCATION_RECTANGLE_CAP and
// RELOCATION_MOVE_CAP so repair and relocation visits share the same per-pick budget. Remaining overlapping pairs are
// sampled on subsequent picks from a random start offset.
internal const val DIFFN_REPAIR_PAIR_CAP: Int = DIFFN_RELOCATION_RECTANGLE_CAP
internal const val DIFFN_REPAIR_COMPOUND_CAP: Int = RELOCATION_MOVE_CAP

// Task relocations: the timeline reads, the choices tried and the widest choice domain enumerated for them, and
// the tasks of one compaction window; exceeding any cap stops exploring relocations for that call.
internal const val SCHEDULE_RELOCATION_READ_CAP: Int = 32_768
internal const val SCHEDULE_RELOCATION_CHOICE_CAP: Int = 3
internal const val SCHEDULE_RELOCATION_CHOICE_SPAN: Long = 16L
internal const val SCHEDULE_RELOCATION_BLOCK_CAP: Int = 32

// Lowering of the envelope variables above a relocation: the variables lowered, the factors visited to find
// them, and the row terms and factor visits of one completion object; exceeding any cap stops envelope lowering for
// that call.
internal const val ENVELOPE_TARGET_CAP: Int = 2
internal const val ENVELOPE_DISCOVERY_CAP: Int = 128
internal const val ENVELOPE_TERM_CAP: Int = 16_384
internal const val ENVELOPE_VISIT_CAP: Int = 16_384

// High-demand unary subset: admission range for total tasks, constant capacity, and high-demand subset size, plus the
// widest window and largest start magnitude propagated. Outside these bounds the helper is skipped and the standard
// cumulative propagator handles the factor.
internal const val HIGH_DEMAND_MIN_TOTAL_TASKS: Int = 4
internal const val HIGH_DEMAND_MAX_TOTAL_TASKS: Int = 128
internal const val HIGH_DEMAND_MAX_CAPACITY: Long = 1L shl 20
internal const val HIGH_DEMAND_MIN_SUBSET_TASKS: Int = 3
internal const val HIGH_DEMAND_MAX_SUBSET_TASKS: Int = 32
internal const val HIGH_DEMAND_WINDOW_LIMIT: Long = 4096L
internal const val HIGH_DEMAND_TIME_LIMIT: Long = 1L shl 40
