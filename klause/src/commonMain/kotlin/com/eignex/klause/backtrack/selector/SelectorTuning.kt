package com.eignex.klause.backtrack.selector

// Fixed non-heuristic selector constants; heuristic selector tuning constants live in `BacktrackTuning`.

// Larger domains use the lazy Fisher-Yates so an unconsumed tail, the common case, costs nothing.
internal const val INDOMAIN_EAGER_MAX: Int = 32
