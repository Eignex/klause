package com.eignex.klause.formats.smtlib

// Every tuning constant of the SMT-LIB front end, in one place so that each can be read against the others.

// Node share of one recursive interpretation: its first size and growth factor. Truncated candidates retry on the
// next pass with the share multiplied by RECURSION_NODE_GROWTH.
internal const val RECURSION_INITIAL_NODES: Long = 256L
internal const val RECURSION_NODE_GROWTH: Long = 4L

// Bit-vector gate and complement memoization cap: incremental lowering rotates a two-generation table at half this
// cap so recent subcircuits keep deduplicating within bounded memory.
internal const val MAX_BV_GATE_CACHE_ENTRIES: Int = 65_536
