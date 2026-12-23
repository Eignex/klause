package com.eignex.klause.factor.scheduling

// Every tuning constant of the scheduling factors, in one place so that each can be read against the others.

// Structured swaps offered per proposal, and the attempts allowed for each swap.
internal const val SCHEDULING_STRUCTURED_SWAP_CAP: Int = 4
internal const val SCHEDULING_SWAP_ATTEMPT_STRIDE: Int = 8

// Widest horizon whose usage profile is stored slot by slot.
internal const val CUMULATIVE_MAX_DENSE_SLOTS: Int = 1 shl 20

// Repairs of an overloaded peak.
internal const val CUMULATIVE_MAX_SWAPS: Int = 4
internal const val CUMULATIVE_MAX_EVENT_SWAP_TRIALS: Int = 16
internal const val CUMULATIVE_MAX_DURATION_REPAIRS: Int = 16

// Relocations offered per proposal.
internal const val RELOCATION_MOVE_CAP: Int = 4

// Rectangle relocations: the rectangles tried, the candidates checked, and the rectangles one candidate may
// affect.
internal const val DIFFN_RELOCATION_RECTANGLE_CAP: Int = 8
internal const val DIFFN_RELOCATION_PROBE_CAP: Int = 24
internal const val DIFFN_RELOCATION_AFFECTED_CAP: Int = 8

// Task relocations: the timeline reads, the choices tried and the widest choice domain enumerated for them, and
// the tasks of one compaction window.
internal const val SCHEDULE_RELOCATION_READ_CAP: Int = 32_768
internal const val SCHEDULE_RELOCATION_CHOICE_CAP: Int = 3
internal const val SCHEDULE_RELOCATION_CHOICE_SPAN: Long = 16L
internal const val SCHEDULE_RELOCATION_BLOCK_CAP: Int = 32

// Lowering of the envelope variables above a relocation: the variables lowered, the factors visited to find
// them, and the row terms and factor visits of one completion object.
internal const val ENVELOPE_TARGET_CAP: Int = 2
internal const val ENVELOPE_DISCOVERY_CAP: Int = 128
internal const val ENVELOPE_TERM_CAP: Int = 16_384
internal const val ENVELOPE_VISIT_CAP: Int = 16_384

// High-demand unary subset: the widest window it propagates, and the largest start magnitude it admits.
internal const val HIGH_DEMAND_WINDOW_LIMIT: Long = 4096L
internal const val HIGH_DEMAND_TIME_LIMIT: Long = 1L shl 40
