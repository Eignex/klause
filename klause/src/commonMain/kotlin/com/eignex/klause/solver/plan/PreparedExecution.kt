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
import com.eignex.util.collections.CompactIntList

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
    val integerCoordinates = CompactIntList.snapshot(integerCoordinates)
    val realCoordinates = CompactIntList.snapshot(realCoordinates)
    val operations = operations.toSet()
    private val factorCount = execution.model?.numFactors ?: 0
    private val soleFactorOwner: Int
    val finiteFactorProjections: PreparedFactorProjections? = execution.polynomial?.let { polynomial ->
        factorProjections?.projected(
            polynomial.completion.finite,
            polynomial.completion.finiteFactorIndices.toIntArray(),
        )
    } ?: (execution as? PreparedExecution.Transcendental)?.completion?.finiteProjections ?: factorProjections

    init {
        require(this.integerCoordinates.size == sourceIntCount && this.realCoordinates.size == sourceRealCount)
        execution.model?.let { factorProjections?.requireSource(it) }
        soleFactorOwner = validateComponentOwnership(this.components, factorCount, "factor", requireComplete = true) {
            it.ownedFactors
        }
        for (component in this.components) {
            if (component.participatingFactors !== component.ownedFactors) {
                require(component.participatingFactors.allInRange(factorCount)) {
                    "factor participation is outside the canonical model"
                }
            }
        }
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
        require(index in 0 until factorCount) { "factor index is outside the canonical model" }
        val single = soleFactorOwner
        if (single >= 0) return components[single]
        for (owner in components.indices) {
            if (components[owner].ownedFactors.containsValue(index)) return components[owner]
        }
        error("every canonical factor requires a primary owner")
    }
}

internal inline fun validateComponentOwnership(
    components: List<ExecutionComponentDescriptor>,
    size: Int,
    kind: String,
    requireComplete: Boolean = false,
    indices: (ExecutionComponentDescriptor) -> CompactIntList,
): Int {
    var nonEmptyCount = 0
    var singleOwner = -1
    var total = 0
    var allContiguous = true
    for (i in components.indices) {
        val owned = indices(components[i])
        if (owned.isEmpty()) continue
        nonEmptyCount++
        singleOwner = i
        total += owned.size
        if (!owned.isContiguous || !owned.allInRange(size)) allContiguous = false
    }
    if (allContiguous) {
        if (nonEmptyCount >= 2) {
            val ranges = LongArray(nonEmptyCount)
            var count = 0
            for (i in components.indices) {
                val owned = indices(components[i])
                if (owned.isEmpty()) continue
                ranges[count++] =
                    (owned.rangeStart.toLong() shl 32) or (owned.rangeEndExclusive.toLong() and 0xFFFF_FFFFL)
            }
            ranges.sort()
            var prevEnd = ranges[0].toInt()
            for (i in 1 until count) {
                val start = (ranges[i] ushr 32).toInt()
                require(start >= prevEnd) { "$kind $start has multiple primary owners" }
                prevEnd = ranges[i].toInt()
            }
        }
        if (requireComplete) require(total == size) { "every canonical $kind requires a primary owner" }
        return if (nonEmptyCount == 1) singleOwner else -1
    }
    // Transient bitset avoids retaining an O(size) owner array on every prepared plan.
    val seen = if (size == 0) LongArray(0) else LongArray(((size - 1) ushr 6) + 1)
    var ownedCount = 0
    for (i in components.indices) {
        indices(components[i]).forEachValue { index ->
            require(index in 0 until size) { "$kind ownership is outside the model" }
            val word = index ushr 6
            val bit = 1L shl (index and 63)
            require((seen[word] and bit) == 0L) { "$kind $index has multiple primary owners" }
            seen[word] = seen[word] or bit
            ownedCount++
        }
    }
    if (requireComplete) require(ownedCount == size) { "every canonical $kind requires a primary owner" }
    return if (nonEmptyCount == 1) singleOwner else -1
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
