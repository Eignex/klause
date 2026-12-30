package com.eignex.klause.formats.smtlib

// Every tuning constant of the SMT-LIB front end, in one place so that each can be read against the others.

// Conditional equality lowering: images past the limit disable constant-image pruning; exceeding the work limit
// declines conditional reification and falls back to standard linear reification.
internal const val CONDITIONAL_IMAGE_LIMIT: Int = 1_024
internal const val CONDITIONAL_EQUALITY_WORK_LIMIT: Int = 65_536

// Collapse of an ite chain to one element constraint: chains failing any threshold fall back to linear/reified
// exclusive selection. The propagator's per-value support walk stops above ITE_CHAIN_MAX_SPAN.
internal const val ITE_CHAIN_MIN_DEPTH: Int = 16
internal const val ITE_CHAIN_MAX_SPAN: Long = 4096L
internal const val ITE_CHAIN_SPAN_PER_ARM: Long = 8L

// Node share of one recursive interpretation: its first size and growth factor. Truncated candidates retry on the
// next pass with the share multiplied by RECURSION_NODE_GROWTH.
internal const val RECURSION_INITIAL_NODES: Long = 256L
internal const val RECURSION_NODE_GROWTH: Long = 4L

// Quoted-symbol pre-scan before rewriting an expression: shallow inline depth before falling back to an
// explicit work stack, and the visited-node batch size for checkpointing cancellation.
internal const val QUOTED_SYMBOL_SHALLOW_SCAN_DEPTH: Int = 8
internal const val QUOTED_SYMBOL_SCAN_POLL_CADENCE: Long = 64L

// Bit-vector gate and complement memoization cap, matching the real-predicate cache limit: incremental lowering
// rotates a two-generation table at half this cap so recent subcircuits keep deduplicating within bounded memory.
internal const val MAX_BV_GATE_CACHE_ENTRIES: Int = 65_536

// Share of a shared node budget that a single-query opening turn may spend before pausing for the portfolio.
// Follows the portfolio's continued session share (0.02) so 98% of a fixed node grant stays available for the
// lowered search when the session stalls. Exceeding this share pauses the session rather than ending the solve,
// and the session resumes inside the portfolio.
internal const val OPENING_NODE_BUDGET_SHARE: Double = 0.02
