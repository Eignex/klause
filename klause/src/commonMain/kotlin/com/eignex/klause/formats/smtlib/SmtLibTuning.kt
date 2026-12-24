package com.eignex.klause.formats.smtlib

// Every tuning constant of the SMT-LIB front end, in one place so that each can be read against the others.

// Ground arrays: the widest bit vector whose index offsets are tracked, and the recursion depth of the
// distinctness check.
internal const val ARRAY_MAX_OFFSET_WIDTH: Int = 4096
internal const val ARRAY_MAX_DISTINCT_DEPTH: Int = 4

// Constant values tracked for the image of one conditional definition.
internal const val CONDITIONAL_IMAGE_LIMIT: Int = 1_024

// Collapse of an ite chain to one element constraint.
internal const val ITE_CHAIN_MIN_DEPTH: Int = 16

// The propagator's per-value support walk stops above this span.
internal const val ITE_CHAIN_MAX_SPAN: Long = 4096L

internal const val ITE_CHAIN_SPAN_PER_ARM: Long = 8L

// Node share of one recursive interpretation: its first size and its growth factor.
internal const val RECURSION_INITIAL_NODES: Long = 256L
internal const val RECURSION_NODE_GROWTH: Long = 4L

// Quoted-symbol pre-scan before rewriting an expression: shallow inline depth before falling back to an
// explicit work stack, and the visited-node batch size for checkpointing cancellation.
internal const val QUOTED_SYMBOL_SHALLOW_SCAN_DEPTH: Int = 8
internal const val QUOTED_SYMBOL_SCAN_POLL_CADENCE: Long = 64L
