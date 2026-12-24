package com.eignex.klause.solver.source

/** What a polynomial route decides, which fixes the arithmetic and the preparation its source admits. */
enum class PolynomialRouteForm {
    /** A factor model without an objective, with a lowered numerical quadratic objective, or with an affine one. */
    FACTOR_MODEL,

    /**
     * A factor model whose objective needs exact completion: an exact quadratic one, or a maximized affine one with a
     * coefficient or constant equal to [Long.MIN_VALUE]. A positive feasibility tolerance leaves it undecided.
     */
    EXACT_OBJECTIVE,

    /**
     * A [com.eignex.klause.ir.PolynomialRealProblem] attached without a factor model. A positive feasibility
     * tolerance leaves it undecided, and the factor reductions of presolve do not apply.
     */
    ATTACHED_FORMULA;

    // Source preparation rewrites factors, so it needs a factor model whatever the objective is.
    internal val isCanonical: Boolean
        get() = when (this) {
            FACTOR_MODEL, EXACT_OBJECTIVE -> true
            ATTACHED_FORMULA -> false
        }
}
