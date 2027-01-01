package com.eignex.klause.theory.qfnia

import com.eignex.klause.InternalKlauseApi

// Every tuning constant of the nonlinear integer theory, in one place so that each can be read against the others.

// Core small prime and prime-power moduli always tested in modular refutation; fit in a 64-bit residue bitmask.
internal val CONGRUENCE_CORE_MODULI: IntArray = intArrayOf(2, 3, 4, 5, 7, 8, 9, 16)

// Additional prime and prime-power moduli (<= 61, fitting a 64-bit residue mask) tested only when dividing a term
// coefficient in the system; exceeding 61 leaves larger prime factors to exact GCD and branch-and-bound.
internal val CONGRUENCE_EXTRA_MODULI: IntArray = intArrayOf(
    11, 13, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61,
)

// Maximum variable-tuple evaluations for exact single-constraint modular domain filtering; constraints with larger
// product domains fall through to compositional image propagation and coupled backtracking without losing deductions.
internal const val CONGRUENCE_EQUATION_TUPLES: Long = 256L

// Cooperative yield cadence during coupled modular component backtracking so callers can pause and interleave CAD;
// exceeding yields null and resumes from the retained DFS stack without losing any search state.
internal const val CONGRUENCE_BACKTRACK_YIELD_STEPS: Int = 64

// Initial work quantum for modular refutation before interleaving its retained continuation with real CAD funded from
// the solve's work; exceeding pauses the refuter rather than abandoning unfinished modular deductions.
@InternalKlauseApi
const val CONGRUENCE_INITIAL_QUANTUM: Long = 4_096L

// Share of node CAD work (`cadWork / CONGRUENCE_WORK_SHARE_DIVISOR`) granted to resume an unfinished modular refuter
// alongside CAD, bounding modular overhead while ensuring every finite modular search completes given enough budget.
@InternalKlauseApi
const val CONGRUENCE_WORK_SHARE_DIVISOR: Long = 4L

// Initial work quantum for cheap nonlinear-integer interval and divisibility refutation before interleaving its
// retained worklist alongside CAD funded from solve work; exceeding pauses without dropping pending deductions.
@InternalKlauseApi
const val INTEGER_INTERVAL_INITIAL_QUANTUM: Long = 4_096L

// Share of node CAD work (`cadWork / INTEGER_INTERVAL_WORK_SHARE_DIVISOR`) granted to resume an unfinished interval
// refuter alongside CAD, bounding overhead while letting every pending propagation finish given enough budget.
@InternalKlauseApi
const val INTEGER_INTERVAL_WORK_SHARE_DIVISOR: Long = 4L

// Finite domain width at or below which every unit bound tightening enters the priority worklist immediately;
// smaller moves on wider or open domains move to a deferred worklist drained after priority propagation under
// solve-funded work quanta so slow-drift chains do not starve large moves and no deduction is dropped.
internal const val INTEGER_INTERVAL_EXACT_SPAN: Long = 64L
internal const val INTEGER_INTERVAL_REENQUEUE_SHIFT: Int = 3

// Widest integer bound bit length maintained by cheap nonlinear-integer interval propagation;
// wider bounds widen to unbounded and fall through to exact LP and CAD without losing soundness.
internal const val INTEGER_INTERVAL_MAX_BITS: Int = 512

// Widest finite integer domain width scanned exhaustively for exact divisors of a nonzero constant in factorable
// integer equations; wider domains retain the exact `|v|^e <= |c|` bound without losing deductions.
internal const val INTEGER_DIVISOR_SCAN_SPAN: Long = 64L

// Highest monomial power inverted by exact integer root extraction in cheap nonlinear-integer interval propagation;
// higher powers skip root inversion and fall through to exact CAD.
internal const val INTEGER_ROOT_MAX_DEGREE: Int = 64
