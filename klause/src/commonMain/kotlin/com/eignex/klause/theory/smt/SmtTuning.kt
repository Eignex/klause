package com.eignex.klause.theory.smt

internal object SmtTuning {
    /**
     * Maximum number of cross-terms (`leftTerms * rightTerms`) expanded directly into shared
     * binary products when lowering affine multiplications. Covers up to a binary sum times a
     * binary sum (`2 * 2`) so shifted products such as `(x + 1) * (y + 2)` reuse `x * y` without
     * causing quadratic product blowup on wide sums.
     */
    const val MAX_AFFINE_PRODUCT_EXPANSION_TERMS: Int = 4

    /**
     * Bit-length threshold on exact rational coordinates for emitting an unbranched unconditional
     * lower tangent on a `Real` square `p = x * x`. Beyond 64 bits (for example rational
     * approximations converging toward an irrational root), the component also requests a binary
     * coordinate split so decision budgets advance cleanly rather than expanding rational bit
     * lengths without branching.
     */
    const val MAX_UNCONDITIONAL_REAL_SQUARE_BIT_LENGTH: Int = 64

    /**
     * Maximum nonlinear linear-abstraction refinement rounds emitted during one incremental SMT
     * query before handing off to the snapshot solver (`open-theory` / `nonlinear-integer-theory`
     * / `polynomial-theory`). Measured on combined `QF_UFNIA` / `QF_UFNIRA` / `QF_UFNRA`
     * benchmarks where incremental linearization solves within ~100 refinement rounds while
     * stalling integer nonlinear instances spin past 160 refinements. Exceeding this limit
     * delegates the query to the snapshot pipeline on the remaining solve budget rather than
     * ending the solve.
     */
    const val NONLINEAR_FALLBACK_REFINEMENT_LIMIT: Int = 160

    /**
     * Maximum search decisions spent in an incremental SMT probe for nonlinear-logic queries
     * before handing off to the snapshot solver. Incremental nonlinear wins complete within ~6,000
     * decisions, while stalling `QF_UFNIA` instances churn 25,000+ decisions without refuting.
     * Exceeding this limit hands off to the snapshot solver rather than terminating the solve.
     */
    const val NONLINEAR_FALLBACK_DECISION_LIMIT: Long = 10_000L

    /**
     * Maximum logical work units (LP solves, array checks, congruence closure, and search work)
     * spent in an incremental SMT probe for nonlinear-logic queries before handing off to the
     * snapshot solver. Catches low-decision-rate LP/array stalls (~400-1,500 decisions in 10 s on
     * `QF_ANIA` and `QF_AUFNIA`) while letting sub-second incremental wins finish without fallback.
     * Exceeding this limit hands off to the snapshot solver rather than terminating the solve.
     */
    const val NONLINEAR_FALLBACK_WORK_LIMIT: Long = 50_000_000L
}

internal data class SmtProbeLimits(
    val maxDecisions: Long = Long.MAX_VALUE,
    val workLimit: Long = 0L,
    val maxRefinements: Int = Int.MAX_VALUE,
) {
    companion object {
        val None = SmtProbeLimits()
    }
}
