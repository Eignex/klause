package com.eignex.klause.presolve

// Every float margin of presolve, in one place so that each can be read against the others.

// Well within `2⁵³`, where binary64 resolves every integer exactly.
internal const val SAFE_INT_DOUBLE_LIMIT: Double = 4.5e15

// Unit roundoff rounded up, for the `γ(n) ≈ n·u` bound on the rounding of a sum of `n` terms (Higham, 2002).
internal const val HIGHAM_U: Double = 1.2e-16

// A probed real bound is kept only when it moves by more than the larger of these.
internal const val PROBE_REAL_MIN_ABS: Double = 1e-9
internal const val PROBE_REAL_MIN_REL: Double = 1e-6
