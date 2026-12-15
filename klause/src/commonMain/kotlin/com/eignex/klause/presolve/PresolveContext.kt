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
    /** Incremental integer-variable occurrence index. */
    val sharedIntOcc: SharedIntOccurrence? = null,
    /** Whether affine elimination should cap wide folds. */
    val affineUnderdetermined: Boolean = false,
    /** Configured affine pivot order. */
    val affinePivotOrder: AffinePivotOrder = AffinePivotOrder.MARKOWITZ,
    /** The presolve phase's shared work allowance. */
    val presolveBudget: PresolveBudget? = null,
    /** Incremental subsumption state. */
    val subsumeIncremental: SubsumeState? = null,
    /** Integer variables changed since affine elimination last ran. */
    val affineTouchedVars: IntArray? = null,
    /** Integer variables changed since duplicate-column merging last ran. */
    val dupColumnsTouchedVars: IntArray? = null,
    /** Whether comparison-clause folding leaves a clause reified when binary-column substitution would turn
     *  one of its comparisons into a literal. */
    val keepBinaryComparisons: Boolean = false,
    /** Exact objective available for substitution, or null for protection-only contexts. */
    val linearObjective: LinearObjective? = null,
    /** Keep structured readers and binary partitions in affine and structural passes. */
    val preserveStructure: Boolean = false,
) {
    internal fun withObjective(objective: LinearObjective?): PresolveContext {
        if (objective == null || linearObjective == null || objective === linearObjective) return this
        return copy(
            objectiveIntCoeffs = objective.presolveIntegerCoefficients(),
            objectiveBoolCoeffs = booleanObjectiveWeights(objective),
            linearObjective = objective,
        )
    }

    /** Integer variables read by the objective. */
    val objectiveIntVars: Set<Int> get() = objectiveIntCoeffs.keys

    /** Boolean variables read by the objective. */
    val objectiveBoolVars: Set<Int> get() = objectiveBoolCoeffs.keys

    /** This context with [cancellation] set. */
    fun withCancellation(cancellation: ExecutionControl): PresolveContext = copy(cancellation = cancellation)

    /** This context with [bakeConfig] set. */
    fun withBakeConfig(bakeConfig: BakeConfig): PresolveContext = copy(bakeConfig = bakeConfig)

    /** This context with the affine wide-fold cap configured. */
    fun withAffineUnderdetermined(underdetermined: Boolean): PresolveContext =
        copy(affineUnderdetermined = underdetermined)

    /** This context with [pivotOrder] set. */
    fun withAffinePivotOrder(pivotOrder: AffinePivotOrder): PresolveContext = copy(affinePivotOrder = pivotOrder)

    /** This context with [budget] set. */
    fun withPresolveBudget(budget: PresolveBudget?): PresolveContext = copy(presolveBudget = budget)

    /** This context with [sharedIntOcc] set. */
    fun withSharedIntOcc(sharedIntOcc: SharedIntOccurrence?): PresolveContext = copy(sharedIntOcc = sharedIntOcc)

    /** This context with [subsumeIncremental] set. */
    fun withSubsumeIncremental(subsumeIncremental: SubsumeState?): PresolveContext =
        copy(subsumeIncremental = subsumeIncremental)

    /** This context with [affineTouchedVars] set. */
    fun withAffineTouchedVars(affineTouchedVars: IntArray?): PresolveContext =
        copy(affineTouchedVars = affineTouchedVars)

    /** This context with [dupColumnsTouchedVars] set. */
    fun withDupColumnsTouchedVars(dupColumnsTouchedVars: IntArray?): PresolveContext =
        copy(dupColumnsTouchedVars = dupColumnsTouchedVars)

    /** This context with [keepBinaryComparisons] set. */
    fun withKeepBinaryComparisons(keepBinaryComparisons: Boolean): PresolveContext =
        copy(keepBinaryComparisons = keepBinaryComparisons)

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
        ): PresolveContext {
            if (objective == null) {
                return PresolveContext(
                    solutionSetSensitive = solutionSetSensitive,
                    modelBreaksSymmetry = modelBreaksSymmetry,
                )
            }
            return PresolveContext(
                solutionSetSensitive,
                objective.presolveIntegerCoefficients(),
                booleanObjectiveWeights(objective),
                modelBreaksSymmetry,
                linearObjective = objective.takeIf { transformObjective },
            )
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
