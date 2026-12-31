package com.eignex.klause.bnb

// Float margins of the core branch-and-bound engine, kept in one place beside `BnbTuning.kt`.

// Pseudocost branching: the least gain a side scores (fixed-node MIP A/B over 1e-8..1e-4, 3 seeds, tied
// verdicts, objectives and nodes); clamps smaller gains so a zero side does not collapse the product.
internal const val PSEUDOCOST_SCORE_FLOOR: Double = 1e-6
