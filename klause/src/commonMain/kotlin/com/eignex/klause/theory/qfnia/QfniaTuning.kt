package com.eignex.klause.theory.qfnia

// Every tuning constant of the nonlinear integer theory, in one place so that each can be read against the others.

// Work budget for one exact modular/congruence refutation pass; exceeding stops the pass inconclusively and exact
// branch-and-bound proceeds without a modular refutation.
internal const val CONGRUENCE_MAX_WORK: Long = 32_768L

// Widest integer coefficient admitted when clearing rational denominators for modular refutation; wider equations are
// skipped inconclusively without affecting soundness.
internal const val CONGRUENCE_MAX_BITS: Int = 4_096

// Maximum equations and total terms admitted into one modular refutation pass; larger systems skip modular checks
// inconclusively and proceed to spatial envelopes and CAD.
internal const val CONGRUENCE_MAX_EQUATIONS: Int = 256
internal const val CONGRUENCE_MAX_TERMS: Int = 4_096

// Maximum variable-tuple evaluations for exact per-equation modular domain filtering; equations with larger product
// domains fall back to compositional image propagation.
internal const val CONGRUENCE_EQUATION_TUPLES: Long = 256L

// Maximum backtracking nodes per connected component and modulus for coupled modular refutation; exceeding ends the
// component search inconclusively without claiming UNSAT.
internal const val CONGRUENCE_SEARCH_NODES: Long = 1_024L
