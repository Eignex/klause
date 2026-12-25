package com.eignex.klause.solver.search

// Every tuning constant of the shared search, in one place so that each can be read against the others.

// Adaptive cancellation polling: the gap between polls halves when it took longer than the target and doubles up to
// the maximum otherwise. A fixed cadence uses its own gap.
internal const val CANCELLATION_POLL_MAX_INTERVAL: Int = 256
internal const val CANCELLATION_POLL_FIXED_INTERVAL: Int = 16
internal const val CANCELLATION_POLL_TARGET_MILLIS: Long = 5L

// Clause installation: the mask of the clause count at which cancellation is polled, and the literal at and above
// which the watches stay sparse.
internal const val CLAUSE_INSTALL_POLL_MASK: Int = 4095
internal const val MAX_DENSE_CLAUSE_LITERAL: Int = 1 shl 24

// Initial IntArrayList capacity of a watched-clause list; grows dynamically.
internal const val INITIAL_WATCH_CAPACITY: Int = 2

// Boolean variables below this are stored in dense arrays on the trail; larger variables use sparse hash maps.
internal const val TRAIL_DENSE_BOOL_LIMIT: Int = 4_194_304

// Backjumps one learned conflict may cascade through at a node; exceeding falls back to chronological backtracking
// for that conflict.
internal const val MAX_NODE_BACKJUMPS: Int = 64

// Work charged for each atom or Boolean allocated during search.
internal const val DYNAMIC_ATOM_ALLOCATION_WORK: Long = 16L

// A replay walks native history as an eager publication built its proof, under the same allowance. The reader's
// node allowance counts only the terms the replay yields, so a proof reads at the cost of its eager form.
// Exceeding returns AtomPremiseVisit.Limit and declines the learned explanation, falling back to unlearned conflict
// handling.
internal const val PREMISE_REPLAY_VISITS: Int = 4096

// Default maximum nodes visited while expanding an atom premise DAG; exceeding returns AtomPremiseVisit.Limit and
// declines the explanation.
internal const val DEFAULT_ATOM_EXPLANATION_NODES: Int = 4096

// Deferred leaf-retry queue caps: exceeding either refuses retention and marks the search run indeterminate.
internal const val MAX_RETAINED_LEAF_RETRIES: Int = 4096
internal const val MAX_RETAINED_LEAF_DECISIONS: Int = 65_536
