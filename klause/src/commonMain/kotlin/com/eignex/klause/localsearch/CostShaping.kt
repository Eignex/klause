package com.eignex.klause.localsearch

/**
 * How greedy descent combines the violation count and the objective. [FeasibilityFirst] considers the objective
 * only at zero violation; [Linear] mixes it in from the start so descent can cross slightly infeasible
 * neighbours. Shaping steers descent only; it does not decide which assignments count as solutions.
 */
sealed interface CostShaping {

    /** True iff descent rejects moves with `violationCount > 0`. */
    val feasibilityGated: Boolean

    /** Two-phase: only optimise the objective once feasibility is reached. */
    data object FeasibilityFirst : CostShaping {
        override val feasibilityGated: Boolean = true
    }

    /** `violationCount + lambda * objective`. */
    data class Linear(
        /** Weight on the objective term. */
        val lambda: Double = 1.0,
    ) : CostShaping {
        init {
            require(lambda >= 0) { "lambda must be non-negative, got $lambda" }
        }
        override val feasibilityGated: Boolean = false
    }
}
