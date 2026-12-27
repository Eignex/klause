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
}
