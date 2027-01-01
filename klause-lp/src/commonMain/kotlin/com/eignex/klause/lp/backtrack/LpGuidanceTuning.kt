package com.eignex.klause.lp.backtrack

import com.eignex.klause.InternalKlauseApi

// Fixed work-accounting constants for checked directional history; heuristic LP-guidance tuning constants live in
// `BacktrackTuning`.
@InternalKlauseApi
const val CHECKED_HISTORY_TARGET_WORK: Long = 8L

@InternalKlauseApi
const val CHECKED_HISTORY_BOUND_WORK: Long = 4L
