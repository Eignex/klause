package com.eignex.klause.solver.plan

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solver.objective.LinearObjective

internal sealed interface PreparedExecution {
    sealed interface Factor : PreparedExecution {
        val model: Problem
    }

    class FiniteLinear(override val model: Problem, val ownership: ComponentPlan) : Factor {
        init {
            ownership.requireSource(model)
        }
    }

    class Polynomial(val completion: SharedPolynomialModel) : Factor {
        override val model: Problem get() = completion.source
    }
    class NonlinearInteger(val source: NonlinearIntegerProblem, val projection: FactorPolynomialProjection? = null) :
        PreparedExecution
    class Transcendental(val source: TranscendentalProblem, val completion: SharedTranscendentalModel? = null) :
        PreparedExecution
    class Declined(val model: Problem, val reason: PreparedPlanDecline, val retained: Factor? = null) :
        PreparedExecution {
        init {
            require(retained == null || retained.model === model)
        }
    }
}

internal val PreparedExecution.model: Problem? get() = when (this) {
    is PreparedExecution.FiniteLinear -> model
    is PreparedExecution.Polynomial -> completion.source
    is PreparedExecution.Declined -> model
    is PreparedExecution.NonlinearInteger -> projection?.model
    is PreparedExecution.Transcendental -> completion?.source
}

internal val PreparedExecution.componentPlan: ComponentPlan? get() = finiteLinear?.ownership

internal val PreparedExecution.finiteLinear: PreparedExecution.FiniteLinear? get() = when (this) {
    is PreparedExecution.FiniteLinear -> this
    is PreparedExecution.Declined -> retained as? PreparedExecution.FiniteLinear
    is PreparedExecution.Polynomial, is PreparedExecution.NonlinearInteger, is PreparedExecution.Transcendental -> null
}

internal val PreparedExecution.polynomial: PreparedExecution.Polynomial? get() = when (this) {
    is PreparedExecution.Polynomial -> this

    is PreparedExecution.Declined -> retained as? PreparedExecution.Polynomial

    is PreparedExecution.FiniteLinear, is PreparedExecution.NonlinearInteger,
    is PreparedExecution.Transcendental,
    -> null
}

internal val PreparedExecution.kind: PreparedExecutionKind get() = when (this) {
    is PreparedExecution.FiniteLinear -> PreparedExecutionKind.FINITE_LINEAR
    is PreparedExecution.Polynomial -> PreparedExecutionKind.POLYNOMIAL
    is PreparedExecution.NonlinearInteger -> PreparedExecutionKind.NONLINEAR_INTEGER
    is PreparedExecution.Transcendental -> PreparedExecutionKind.TRANSCENDENTAL
    is PreparedExecution.Declined -> PreparedExecutionKind.DECLINED
}

internal val PreparedExecution.decline: PreparedPlanDecline? get() = when (this) {
    is PreparedExecution.FiniteLinear -> PreparedPlanDecline.UNOWNED_SOURCE_COMPONENT.takeIf {
        ownership.theoryPipeline == ProblemPipeline.UNSUPPORTED_OPEN
    }

    is PreparedExecution.Declined -> reason

    is PreparedExecution.Polynomial, is PreparedExecution.NonlinearInteger, is PreparedExecution.Transcendental -> null
}

internal class PreparedSourceStructure(
    val originalSource: Any,
    val execution: PreparedExecution,
    components: List<ExecutionComponentDescriptor>,
    val sourceBoolCount: Int,
    val sourceIntCount: Int,
    val sourceRealCount: Int,
    integerCoordinates: List<Int>,
    realCoordinates: List<Int>,
    operations: Set<ExecutionOperation>,
    val factorProjections: PreparedFactorProjections?,
    val sourceModel: Problem? = originalSource as? Problem ?: execution.model,
) {
    val components = components.toList()
    val integerCoordinates = ComponentIndices.snapshot(integerCoordinates)
    val realCoordinates = ComponentIndices.snapshot(realCoordinates)
    val operations = operations.toSet()
    private val factorOwners = IntArray(execution.model?.numFactors ?: 0) { -1 }
    val finiteFactorProjections: PreparedFactorProjections? = execution.polynomial?.let { polynomial ->
        factorProjections?.projected(
            polynomial.completion.finite,
            polynomial.completion.finiteFactorIndices.toIntArray(),
        )
    } ?: (execution as? PreparedExecution.Transcendental)?.completion?.finiteProjections ?: factorProjections

    init {
        require(this.integerCoordinates.size == sourceIntCount && this.realCoordinates.size == sourceRealCount)
        execution.model?.let { factorProjections?.requireSource(it) }
        this.components.forEachIndexed { owner, component ->
            component.ownedFactors.forEachValue { factor ->
                require(factor in factorOwners.indices) { "factor ownership is outside the canonical model" }
                require(factorOwners[factor] == -1) { "factor $factor has multiple primary owners" }
                factorOwners[factor] = owner
            }
            if (component.participatingFactors !== component.ownedFactors) {
                component.participatingFactors.forEachValue { factor ->
                    require(factor in factorOwners.indices) { "factor participation is outside the canonical model" }
                }
            }
        }
        require(factorOwners.all { it >= 0 }) { "every canonical factor requires a primary owner" }
        when (execution) {
            is PreparedExecution.NonlinearInteger -> {
                val projection = execution.projection
                if (projection == null) {
                    require(originalSource === execution.source)
                } else {
                    require(originalSource === projection.original && execution.source === projection.formula)
                    require(factorProjections === projection.projections)
                    require(
                        sourceBoolCount == projection.original.numBoolVars &&
                            sourceIntCount == projection.original.numIntVars &&
                            sourceRealCount == projection.original.numRealVars,
                    )
                    require(
                        this.integerCoordinates == execution.source.integerCoordinates &&
                            this.realCoordinates == execution.source.realCoordinates.take(sourceRealCount),
                    )
                }
            }

            is PreparedExecution.Transcendental -> require(originalSource === execution.source)

            else -> Unit
        }
    }

    fun factorOwner(index: Int): ExecutionComponentDescriptor {
        require(index in factorOwners.indices) { "factor index is outside the canonical model" }
        return components[factorOwners[index]]
    }
}

internal class PreparedOperationBinding(
    val objective: LinearObjective? = null,
    val maximize: Boolean = false,
    val quadraticObjective: QuadraticObjectiveSpec? = null,
    val quadraticSense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    val workingLinearObjective: LinearObjective? = null,
    val weightedClauses: WeightedClauseSource? = null,
    // A caller's score replaces every other objective here. Only a finite search can ask it for values.
    val callerScored: Boolean = false,
) {
    fun supportedBy(source: PreparedSourceStructure): Boolean {
        val execution = source.execution
        if (callerScored) {
            return execution is PreparedExecution.FiniteLinear &&
                execution.ownership.theoryPipeline == ProblemPipeline.FINITE_CP
        }
        if (weightedClauses != null) {
            if (execution !is PreparedExecution.FiniteLinear || source.sourceModel !== weightedClauses.problem ||
                execution.model.numIntVars != 0 || execution.model.numRealVars != 0
            ) return false
            val width = execution.model.numBoolVars
            val working = workingLinearObjective ?: return width == source.sourceBoolCount
            return objective != null && objective.boolWeightValues.size <= source.sourceBoolCount &&
                objective.intCoefficientValues.isEmpty() && objective.realCoefficientValues.isEmpty() &&
                width >= source.sourceBoolCount && working.boolWeightValues.size <= width &&
                working.intCoefficientValues.isEmpty() && working.realCoefficientValues.isEmpty()
        }
        if (execution is PreparedExecution.Transcendental && execution.source.hasObjective) {
            return objective == null && quadraticObjective == null &&
                requireNotNull(execution.source.objective).supportsTranscendentalObjective()
        }
        val liftedObjective = when (val original = source.originalSource) {
            is LinearSourceProblem -> original.objective
            is QuadraticSourceProblem -> original.linearized.objective
            else -> null
        }
        if (liftedObjective != null) {
            val working = workingLinearObjective ?: return false
            val model = execution.model ?: return false
            return working.boolWeightValues.size <= model.numBoolVars &&
                working.intCoefficientValues.size <= model.numIntVars &&
                working.realCoefficientValues.size <= model.numRealVars &&
                working.realCoefficientValues.all { it.isFinite() }
        }
        if (quadraticObjective != null) {
            return (execution.polynomial != null || execution is PreparedExecution.NonlinearInteger ||
                execution is PreparedExecution.Transcendental) &&
                quadraticObjective.terms.all { term ->
                    listOfNotNull(term.first, term.second).all { variable ->
                        when (variable) {
                            is QuadraticVariable.Bool -> variable.id.index in 0 until source.sourceBoolCount
                            is QuadraticVariable.Int -> variable.id.index in 0 until source.sourceIntCount
                            is QuadraticVariable.Real -> variable.id.index in 0 until source.sourceRealCount
                        }
                    }
                }
        }
        val linear = objective ?: return false
        if (linear.realCoefficientValues.any { !it.isFinite() } ||
            linear.realCoefficientValues.size > source.sourceRealCount ||
            linear.intCoefficientValues.size > source.sourceIntCount ||
            linear.boolWeightValues.size > source.sourceBoolCount
        ) {
            return false
        }
        return true
    }
}
