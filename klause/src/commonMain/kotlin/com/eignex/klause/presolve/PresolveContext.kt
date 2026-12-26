package com.eignex.klause.presolve

import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl

/**
 * Information a presolve pass needs to stay sound and to reuse round-engine state.
 */
data class PresolveContext(
    /** Whether the caller needs every solution. */
    val solutionSetSensitive: Boolean = false,
    /** Minimize-sense integer objective coefficients. */
    val objectiveIntCoeffs: Map<Int, Long> = emptyMap(),
    /** Minimize-sense Boolean objective weights. */
    val objectiveBoolCoeffs: Map<Int, Long> = emptyMap(),
    /** Whether the source model already supplies symmetry breaking. */
    val modelBreaksSymmetry: Boolean = false,
    /** Cooperative cancellation polled by expensive passes. */
    val cancellation: ExecutionControl = ExecutionControl.Never,
    /** Root-bake probing policy for transformed problems. */
    val bakeConfig: BakeConfig = BakeConfig.NONE,
    /** Whether affine elimination should cap wide folds. */
    val affineUnderdetermined: Boolean = false,
    /** The presolve phase's shared work allowance. */
    val presolveBudget: PresolveBudget? = null,
    /** Whether comparison-clause folding leaves a clause reified when binary-column substitution would turn
     *  one of its comparisons into a literal. */
    val keepBinaryComparisons: Boolean = false,
    /** Exact objective available for substitution, or null for protection-only contexts. */
    val linearObjective: LinearObjective? = null,
    /** Whether reconstruction must reach every source solution, as a score presolve cannot read requires. */
    val solutionCoverage: Boolean = false,
) {
    // Kept outside the data-class primary constructor so the public ABI stays unchanged.
    private var protectedRealVars: Set<Int> = emptySet()

    internal fun withObjective(objective: LinearObjective?): PresolveContext {
        if (objective == null || linearObjective == null || objective === linearObjective) return this
        return copy(
            objectiveIntCoeffs = objective.presolveIntegerCoefficients(),
            objectiveBoolCoeffs = booleanObjectiveWeights(objective),
            linearObjective = objective,
        ).also { it.protectedRealVars = objective.presolveRealVars() }
    }

    /** Integer variables read by the objective. */
    val objectiveIntVars: Set<Int> get() = objectiveIntCoeffs.keys

    /** Boolean variables read by the objective. */
    val objectiveBoolVars: Set<Int> get() = objectiveBoolCoeffs.keys

    internal val objectiveRealVars: Set<Int>
        get() = if (protectedRealVars.isNotEmpty()) protectedRealVars
        else linearObjective?.presolveRealVars() ?: emptySet()

    /** This context with [cancellation] set. */
    fun withCancellation(cancellation: ExecutionControl): PresolveContext =
        copy(cancellation = cancellation).also { it.protectedRealVars = protectedRealVars }

    /** This context with [bakeConfig] set. */
    fun withBakeConfig(bakeConfig: BakeConfig): PresolveContext =
        copy(bakeConfig = bakeConfig).also { it.protectedRealVars = protectedRealVars }

    /** This context with the affine wide-fold cap configured. */
    fun withAffineUnderdetermined(underdetermined: Boolean): PresolveContext =
        copy(affineUnderdetermined = underdetermined).also { it.protectedRealVars = protectedRealVars }

    /** This context with [budget] set. */
    fun withPresolveBudget(budget: PresolveBudget?): PresolveContext =
        copy(presolveBudget = budget).also { it.protectedRealVars = protectedRealVars }

    /** This context with [keepBinaryComparisons] set. */
    fun withKeepBinaryComparisons(keepBinaryComparisons: Boolean): PresolveContext =
        copy(keepBinaryComparisons = keepBinaryComparisons).also { it.protectedRealVars = protectedRealVars }

    /** Common presolve contexts. */
    companion object {
        /** Context for pure feasibility. */
        val EMPTY = PresolveContext()

        /** Capture nonzero coefficients, optionally admitting exact objective substitution. */
        fun of(
            objective: LinearObjective?,
            solutionSetSensitive: Boolean = false,
            modelBreaksSymmetry: Boolean = false,
            transformObjective: Boolean = false,
            solutionCoverage: Boolean = false,
        ): PresolveContext {
            if (objective == null) {
                return PresolveContext(
                    solutionSetSensitive = solutionSetSensitive,
                    modelBreaksSymmetry = modelBreaksSymmetry,
                    solutionCoverage = solutionCoverage,
                )
            }
            return PresolveContext(
                solutionSetSensitive,
                objective.presolveIntegerCoefficients(),
                booleanObjectiveWeights(objective),
                modelBreaksSymmetry,
                linearObjective = objective.takeIf { transformObjective },
                solutionCoverage = solutionCoverage,
            ).also { it.protectedRealVars = objective.presolveRealVars() }
        }
    }
}

private fun LinearObjective.presolveIntegerCoefficients(): Map<Int, Long> {
    val coefficients = HashMap<Int, Long>()
    for (variable in intCoefficientValues.indices) {
        val coefficient = intCoefficientValues[variable]
        if (coefficient != 0L) coefficients[variable] = coefficient
    }
    return coefficients
}

private fun LinearObjective.presolveRealVars(): Set<Int> {
    val vars = HashSet<Int>()
    for (variable in realCoefficientValues.indices) {
        if (realCoefficientValues[variable] != 0.0) vars.add(variable)
    }
    return vars
}
