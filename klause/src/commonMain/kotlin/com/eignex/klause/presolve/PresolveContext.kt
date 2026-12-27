package com.eignex.klause.presolve

import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl

/**
 * Information a presolve pass needs to stay sound and to reuse round-engine state.
 */
@Suppress("LongParameterList")
class PresolveContext(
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
    // Carried internally so real objective variables stay protected across copy() without altering the public ABI.
    private var protectedRealVars: Set<Int> = emptySet()

    internal var objectiveRealCoeffs: DoubleArray? = null
        private set

    internal var allowRealColumnReductions: Boolean = false
        private set

    internal fun withObjective(objective: LinearObjective?): PresolveContext {
        if (objective == null || linearObjective == null || objective === linearObjective) return this
        return copy(
            objectiveIntCoeffs = objective.presolveIntegerCoefficients(),
            objectiveBoolCoeffs = booleanObjectiveWeights(objective),
            linearObjective = objective,
        ).also {
            it.protectedRealVars = objective.presolveRealVars()
            it.objectiveRealCoeffs = objective.realCoefficientValues.takeIf { arr -> arr.isNotEmpty() }
        }
    }

    internal fun withRealColumnReductions(
        allow: Boolean,
        realCoeffs: DoubleArray? = objectiveRealCoeffs,
    ): PresolveContext = copy().apply {
        allowRealColumnReductions = allow
        objectiveRealCoeffs = realCoeffs
    }

    /** Integer variables read by the objective. */
    val objectiveIntVars: Set<Int> get() = objectiveIntCoeffs.keys

    /** Boolean variables read by the objective. */
    val objectiveBoolVars: Set<Int> get() = objectiveBoolCoeffs.keys

    internal val objectiveRealVars: Set<Int>
        get() = if (protectedRealVars.isNotEmpty()) protectedRealVars
        else linearObjective?.presolveRealVars() ?: emptySet()

    /** This context with [cancellation] set. */
    fun withCancellation(cancellation: ExecutionControl): PresolveContext = copy(cancellation = cancellation)

    /** This context with [bakeConfig] set. */
    fun withBakeConfig(bakeConfig: BakeConfig): PresolveContext = copy(bakeConfig = bakeConfig)

    /** This context with the affine wide-fold cap configured. */
    fun withAffineUnderdetermined(underdetermined: Boolean): PresolveContext =
        copy(affineUnderdetermined = underdetermined)

    /** This context with [budget] set. */
    fun withPresolveBudget(budget: PresolveBudget?): PresolveContext = copy(presolveBudget = budget)

    /** This context with [keepBinaryComparisons] set. */
    fun withKeepBinaryComparisons(keepBinaryComparisons: Boolean): PresolveContext =
        copy(keepBinaryComparisons = keepBinaryComparisons)

    /** Component accessor for [solutionSetSensitive]. */
    operator fun component1(): Boolean = solutionSetSensitive

    /** Component accessor for [objectiveIntCoeffs]. */
    operator fun component2(): Map<Int, Long> = objectiveIntCoeffs

    /** Component accessor for [objectiveBoolCoeffs]. */
    operator fun component3(): Map<Int, Long> = objectiveBoolCoeffs

    /** Component accessor for [modelBreaksSymmetry]. */
    operator fun component4(): Boolean = modelBreaksSymmetry

    /** Component accessor for [cancellation]. */
    operator fun component5(): ExecutionControl = cancellation

    /** Component accessor for [bakeConfig]. */
    operator fun component6(): BakeConfig = bakeConfig

    /** Component accessor for [affineUnderdetermined]. */
    operator fun component7(): Boolean = affineUnderdetermined

    /** Component accessor for [presolveBudget]. */
    operator fun component8(): PresolveBudget? = presolveBudget

    /** Component accessor for [keepBinaryComparisons]. */
    operator fun component9(): Boolean = keepBinaryComparisons

    /** Component accessor for [linearObjective]. */
    operator fun component10(): LinearObjective? = linearObjective

    /** Component accessor for [solutionCoverage]. */
    operator fun component11(): Boolean = solutionCoverage

    /** Copy this context while preserving protected real objective columns. */
    fun copy(
        solutionSetSensitive: Boolean = this.solutionSetSensitive,
        objectiveIntCoeffs: Map<Int, Long> = this.objectiveIntCoeffs,
        objectiveBoolCoeffs: Map<Int, Long> = this.objectiveBoolCoeffs,
        modelBreaksSymmetry: Boolean = this.modelBreaksSymmetry,
        cancellation: ExecutionControl = this.cancellation,
        bakeConfig: BakeConfig = this.bakeConfig,
        affineUnderdetermined: Boolean = this.affineUnderdetermined,
        presolveBudget: PresolveBudget? = this.presolveBudget,
        keepBinaryComparisons: Boolean = this.keepBinaryComparisons,
        linearObjective: LinearObjective? = this.linearObjective,
        solutionCoverage: Boolean = this.solutionCoverage,
    ): PresolveContext = PresolveContext(
        solutionSetSensitive = solutionSetSensitive,
        objectiveIntCoeffs = objectiveIntCoeffs,
        objectiveBoolCoeffs = objectiveBoolCoeffs,
        modelBreaksSymmetry = modelBreaksSymmetry,
        cancellation = cancellation,
        bakeConfig = bakeConfig,
        affineUnderdetermined = affineUnderdetermined,
        presolveBudget = presolveBudget,
        keepBinaryComparisons = keepBinaryComparisons,
        linearObjective = linearObjective,
        solutionCoverage = solutionCoverage,
    ).also {
        it.protectedRealVars = if (linearObjective !== this.linearObjective && linearObjective != null) {
            linearObjective.presolveRealVars()
        } else {
            this.protectedRealVars
        }
        it.objectiveRealCoeffs = if (linearObjective !== this.linearObjective && linearObjective != null) {
            linearObjective.realCoefficientValues.takeIf { arr -> arr.isNotEmpty() }
        } else {
            this.objectiveRealCoeffs
        }
        it.allowRealColumnReductions = this.allowRealColumnReductions
    }

    override fun equals(other: Any?): Boolean = this === other || (
        other is PresolveContext &&
            solutionSetSensitive == other.solutionSetSensitive &&
            objectiveIntCoeffs == other.objectiveIntCoeffs &&
            objectiveBoolCoeffs == other.objectiveBoolCoeffs &&
            modelBreaksSymmetry == other.modelBreaksSymmetry &&
            cancellation == other.cancellation &&
            bakeConfig == other.bakeConfig &&
            affineUnderdetermined == other.affineUnderdetermined &&
            presolveBudget == other.presolveBudget &&
            keepBinaryComparisons == other.keepBinaryComparisons &&
            linearObjective == other.linearObjective &&
            solutionCoverage == other.solutionCoverage &&
            protectedRealVars == other.protectedRealVars
        )

    override fun hashCode(): Int {
        var result = solutionSetSensitive.hashCode()
        result = 31 * result + objectiveIntCoeffs.hashCode()
        result = 31 * result + objectiveBoolCoeffs.hashCode()
        result = 31 * result + modelBreaksSymmetry.hashCode()
        result = 31 * result + cancellation.hashCode()
        result = 31 * result + bakeConfig.hashCode()
        result = 31 * result + affineUnderdetermined.hashCode()
        result = 31 * result + (presolveBudget?.hashCode() ?: 0)
        result = 31 * result + keepBinaryComparisons.hashCode()
        result = 31 * result + (linearObjective?.hashCode() ?: 0)
        result = 31 * result + solutionCoverage.hashCode()
        result = 31 * result + protectedRealVars.hashCode()
        return result
    }

    override fun toString(): String =
        "PresolveContext(solutionSetSensitive=$solutionSetSensitive, " +
            "objectiveIntCoeffs=$objectiveIntCoeffs, objectiveBoolCoeffs=$objectiveBoolCoeffs, " +
            "modelBreaksSymmetry=$modelBreaksSymmetry, cancellation=$cancellation, bakeConfig=$bakeConfig, " +
            "affineUnderdetermined=$affineUnderdetermined, presolveBudget=$presolveBudget, " +
            "keepBinaryComparisons=$keepBinaryComparisons, linearObjective=$linearObjective, " +
            "solutionCoverage=$solutionCoverage)"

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
                ).apply {
                    allowRealColumnReductions = transformObjective && !solutionSetSensitive && !solutionCoverage
                }
            }
            return PresolveContext(
                solutionSetSensitive,
                objective.presolveIntegerCoefficients(),
                booleanObjectiveWeights(objective),
                modelBreaksSymmetry,
                linearObjective = objective.takeIf { transformObjective },
                solutionCoverage = solutionCoverage,
            ).apply {
                protectedRealVars = objective.presolveRealVars()
                objectiveRealCoeffs = objective.realCoefficientValues.takeIf { it.isNotEmpty() }
                allowRealColumnReductions = transformObjective && !solutionSetSensitive && !solutionCoverage
            }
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
