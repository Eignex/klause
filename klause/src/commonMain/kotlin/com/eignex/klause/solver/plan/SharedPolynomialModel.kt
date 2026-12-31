@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.solver.plan

import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.validation.finite.FinitePointCheck
import com.eignex.klause.solver.validation.statesStrictMargin
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.EncoderFailure
import com.eignex.klause.theory.EncodingAttribution
import com.eignex.klause.theory.EncodingConditions
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.capturedEncoder
import com.eignex.klause.theory.qfnra.PolynomialTheoryService
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.requestEncoders
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.encodingPreparationScope
import com.eignex.klause.util.pollStop
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi

internal class SharedPolynomialModel private constructor(
    val source: Problem,
    val finite: Problem,
    val service: PolynomialTheoryService,
    val integerColumns: Map<Int, Int>,
    val finiteFactorIndices: List<Int>,
    val encodingAttributions: List<EncodingAttribution>,
) {
    val finiteEnforcingFactors: Set<Int> = run {
        val attributed = BooleanArray(source.numFactors)
        for (attribution in encodingAttributions) attributed[attribution.sourceFactorIndex] = true
        val enforced = HashSet<Int>()
        for (local in finiteFactorIndices.indices) {
            if (attributed[finiteFactorIndices[local]]) enforced.add(local)
        }
        enforced
    }

    // The finite view and its selected projections are immutable, so one bake serves every witness check. A bake
    // cut short by cancellation keeps sound but weaker root deductions and is rebuilt by the next check.
    private val finitePoints = AtomicReference<Pair<PreparedFactorProjections?, FinitePointCheck>?>(null)

    fun finitePointCheck(projections: PreparedFactorProjections?, cancellation: ExecutionControl): FinitePointCheck {
        finitePoints.load()?.let { (selected, check) -> if (selected === projections) return check }
        val baked = projections?.let { finite.bake(it, cancellation) } ?: finite.bake(cancellation)
        val check = FinitePointCheck(baked, finiteEnforcingFactors)
        if (!cancellation()) finitePoints.store(projections to check)
        return check
    }

    fun capture(assignment: QfNraAssignment, bools: BooleanArray, ints: LongArray): Sample {
        val reals = List(source.numRealVars) { assignment.realValue(it) }
        return Sample(bools, ints, DoubleArray(reals.size) { reals[it].guideDouble }, algebraicReals = reals)
    }

    companion object {
        fun assemble(
            source: Problem,
            sourceFormula: PolynomialRealFormula? = null,
        ): SharedPolynomialModel? =
            source.preparePolynomialExecutionPlan(sourceFormula).execution.polynomial?.completion

        internal fun lower(
            source: Problem,
            sourceFormula: PolynomialRealFormula?,
            projections: PreparedFactorProjections,
            cancellation: ExecutionControl,
            onFailure: (EncoderFailure) -> Unit = {},
            onDecline: (EncoderDecline) -> Unit,
        ): SharedPolynomialModel? {
            projections.requireSource(source)
            val stop = cancellation.encodingPreparationScope()
            fun stopped(units: Long = 0L, immediate: Boolean = false): Boolean {
                if (units > 0L) stop.charge(units)
                val cancelled = if (immediate) stop() else stop.admission?.exhausted == true || stop.pollStop()
                if (!cancelled) return false
                onDecline(EncoderDecline.RESOURCE)
                return true
            }
            if (stopped(immediate = true)) return null
            for (id in 0 until source.numIntVars) {
                if (stopped()) return null
                if (!source.intBounds.hasLower(id) || !source.intBounds.hasUpper(id)) return null
            }
            val participating = propagateParticipating(source, projections) { stopped() } ?: return null
            val numericalTolerance = source.semantics.effective.feasibilityTolerance?.isExact == false
            val selectedFactors = participating.indices.filter {
                participating[it] && !(numericalTolerance && source.factors[it] is RealFunction)
            }
            val request = projections.requestEncoders(EncodingTarget.POLYNOMIAL,
                selectedFactors, cancellation = stop,
                onFailure = onFailure, onDecline = onDecline)
                ?: return null
            val lowering = PolynomialRealLowering(source.numRealVars)
            val integerIds = LinkedHashMap<Int, Int>()
            fun real(id: Int): PolynomialExpression = PolynomialExpression.Variable(SourceRealId(id))
            val formulas = ArrayList<PolynomialRealFormula>()
            sourceFormula?.let(formulas::add)
            val kept = ArrayList<Int>()
            val attributions = ArrayList<EncodingAttribution>()
            val conditions = EncodingConditions.of(request.fixedIntegers, request.fixedBooleans)
            val installationStop = request.cancellation
            // An unconditional strict real row is stated as its closed margin row, the row acceptance and the finite
            // lane read.
            val margin = if (sourceFormula == null) {
                source.semantics.effective.feasibilityTolerance.strictMargin()
            } else BigFraction.ZERO
            val strictScale by lazy(LazyThreadSafetyMode.NONE) { source.toleranceRowScale(installationStop) }
            var selectedIndex = 0
            for ((index, factor) in source.factors.withIndex()) {
                if (stopped(1)) return null
                if (projections.hasFinitePeer(index)) kept += index
                if (!participating[index]) continue
                if (numericalTolerance && factor is RealFunction) {
                    formulas += PolynomialRealFormula.Constant(true)
                    continue
                }
                val selected = request.encoders[selectedIndex++]
                val encoding = PolynomialEncodingContext(index, factor, lowering, installationStop,
                    integerCoordinate = { integerIds.getOrPut(it) { lowering.opaqueReal().id.index } },
                    realCoordinate = { it },
                    fixedIntegers = request.fixedIntegers, fixedBooleans = request.fixedBooleans,
                    conditions = conditions)
                val decline = try {
                    if (factor.statesStrictMargin(margin)) encoding.strictRow(margin, strictScale)
                    else selected.install(factor, encoding)
                } catch (_: PolynomialSourceInterrupted) {
                    EncoderDecline.RESOURCE
                }
                if (decline != null || encoding.formulas.isEmpty()) {
                    request.reportFailure(decline ?: EncoderDecline.UNSUPPORTED, index)
                    onDecline(decline ?: EncoderDecline.UNSUPPORTED)
                    return null
                }
                formulas += encoding.formulas
                attributions += encoding.attribution()
            }
            val fixedReals = LinkedHashMap<Int, BigFraction>()
            for (id in 0 until source.numRealVars) {
                if (stopped(1)) return null
                val lower = source.realLower[id]
                val upper = source.realUpper[id]
                if (lower.isNaN() || upper.isNaN()) return null
                if (lower == Double.POSITIVE_INFINITY || upper == Double.NEGATIVE_INFINITY) {
                    formulas += PolynomialRealFormula.Constant(false)
                }
                val lowerValue = BigFraction.ofDouble(lower)
                val upperValue = BigFraction.ofDouble(upper)
                if (lowerValue != null) {
                    formulas += bound(real(id), PolynomialRelation.GE, lowerValue)
                    if (lower == upper) fixedReals[id] = lowerValue
                }
                if (upperValue != null) {
                    formulas += bound(real(id), PolynomialRelation.LE, upperValue)
                }
            }
            if (stopped(immediate = true)) return null
            val formula = lowering.formula(formulas)
            if (stopped(immediate = true)) return null
            return SharedPolynomialModel(
                source,
                source.finiteFactorPeer(kept),
                PolynomialTheoryService(formula, source.numBoolVars, lowering.realCount, fixedReals),
                integerIds.toMap(),
                kept.toList(),
                attributions.toList(),
            )
        }

        private fun propagateParticipating(
            source: Problem,
            projections: PreparedFactorProjections,
            stopped: () -> Boolean,
        ): BooleanArray? {
            val participating = BooleanArray(source.numFactors)
            val relevantIntegers = BooleanArray(source.numIntVars)
            val relevantBooleans = BooleanArray(source.numBoolVars)
            val intQueue = IntArrayList()
            val boolQueue = IntArrayList()
            fun markParticipating(index: Int): Boolean {
                participating[index] = true
                val factor = source.factors[index]
                return enqueueColumns(factor.intVars, relevantIntegers, intQueue, stopped) &&
                    enqueueColumns(factor.boolVars, relevantBooleans, boolQueue, stopped)
            }
            var candidates = 0
            for ((index, factor) in source.factors.withIndex()) {
                if (stopped()) return null
                val continuous = factor.variables.reals.isNotEmpty() ||
                    factor.linearForm?.rows?.any { it.constants is RealConstants } == true
                val required = continuous ||
                    projections.capabilities(index).propagation == PropagationCapability.UNSUPPORTED
                if (required) {
                    if (!markParticipating(index)) return null
                } else {
                    candidates++
                }
            }
            if (candidates == 0 || (intQueue.isEmpty() && boolQueue.isEmpty())) return participating
            val (intIncident, boolIncident) = indexEnforcingFactors(source, projections, participating, stopped)
                ?: return null
            var intHead = 0
            var boolHead = 0
            while (intHead < intQueue.size || boolHead < boolQueue.size) {
                while (intHead < intQueue.size) {
                    if (stopped()) return null
                    val incident = intIncident[intQueue[intHead++]] ?: continue
                    if (!visitIncident(incident, participating, stopped, ::markParticipating)) return null
                }
                while (boolHead < boolQueue.size) {
                    if (stopped()) return null
                    val incident = boolIncident[boolQueue[boolHead++]] ?: continue
                    if (!visitIncident(incident, participating, stopped, ::markParticipating)) return null
                }
            }
            return participating
        }

        private fun enqueueColumns(
            columns: IntArray,
            seen: BooleanArray,
            queue: IntArrayList,
            stopped: () -> Boolean,
        ): Boolean {
            for (id in columns) {
                if (stopped()) return false
                if (!seen[id]) {
                    seen[id] = true
                    queue.add(id)
                }
            }
            return true
        }

        private fun indexEnforcingFactors(
            source: Problem,
            projections: PreparedFactorProjections,
            participating: BooleanArray,
            stopped: () -> Boolean,
        ): Pair<Array<IntArrayList?>, Array<IntArrayList?>>? {
            val intIncident = arrayOfNulls<IntArrayList>(source.numIntVars)
            val boolIncident = arrayOfNulls<IntArrayList>(source.numBoolVars)
            for ((index, factor) in source.factors.withIndex()) {
                if (stopped()) return null
                if (participating[index]) continue
                if (projections.capturedEncoder(index, EncodingTarget.POLYNOMIAL)?.enforcesSource != true) continue
                for (id in factor.intVars) {
                    if (stopped()) return null
                    (intIncident[id] ?: IntArrayList(2).also { intIncident[id] = it }).add(index)
                }
                for (id in factor.boolVars) {
                    if (stopped()) return null
                    (boolIncident[id] ?: IntArrayList(2).also { boolIncident[id] = it }).add(index)
                }
            }
            return intIncident to boolIncident
        }

        private inline fun visitIncident(
            incident: IntArrayList,
            participating: BooleanArray,
            stopped: () -> Boolean,
            markParticipating: (Int) -> Boolean,
        ): Boolean {
            for (i in 0 until incident.size) {
                if (stopped()) return false
                val index = incident[i]
                if (!participating[index] && !markParticipating(index)) return false
            }
            return true
        }

        private fun constant(value: BigFraction): PolynomialExpression = PolynomialRealLowering.constant(value)

        private fun bound(variable: PolynomialExpression, relation: PolynomialRelation, value: BigFraction) =
            PolynomialRealFormula.Atom(variable, relation, constant(value))
    }
}
