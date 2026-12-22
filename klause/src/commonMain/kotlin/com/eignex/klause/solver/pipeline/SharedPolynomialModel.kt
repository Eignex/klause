@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.ToleranceRowScale
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.polynomialRow
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.PropagationCapability
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.encodingPreparationScope
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.solver.validation.marginRow
import com.eignex.klause.solver.validation.statesStrictMargin
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.solver.validation.strictRowMargin
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.EncoderFailure
import com.eignex.klause.theory.EncodingAttribution
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.qfnra.PolynomialTheoryService
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.util.ExecutionControl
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
    val finiteEnforcingFactors: Set<Int> = finiteFactorIndices.indices.filter { local ->
        encodingAttributions.any { it.sourceFactorIndex == finiteFactorIndices[local] }
    }.toSet()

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
            fun stopped(): Boolean {
                if (!stop()) return false
                onDecline(EncoderDecline.RESOURCE)
                return true
            }
            if (stopped()) return null
            for (id in 0 until source.numIntVars) {
                if (!source.intBounds.hasLower(id) || !source.intBounds.hasUpper(id)) return null
            }
            val participating = BooleanArray(source.numFactors)
            val relevantIntegers = BooleanArray(source.numIntVars)
            val relevantBooleans = BooleanArray(source.numBoolVars)
            for ((index, factor) in source.factors.withIndex()) {
                if (stopped()) return null
                val continuous = factor.variables.reals.isNotEmpty() ||
                    factor.linearForm?.rows?.any { it.constants is RealConstants } == true
                val required = continuous ||
                    projections.capabilities(index).propagation == PropagationCapability.UNSUPPORTED
                if (required) participating[index] = true
            }
            var changed = true
            while (changed) {
                if (stopped()) return null
                changed = false
                for ((index, factor) in source.factors.withIndex()) {
                    if (stopped()) return null
                    if (!participating[index] && projections.encoder(index, EncodingTarget.POLYNOMIAL).enforcesSource) {
                        val sharesColumn = factor.intVars.any { relevantIntegers[it] } ||
                            factor.boolVars.any { relevantBooleans[it] }
                        if (sharesColumn) {
                            participating[index] = true
                            changed = true
                        }
                    }
                    if (participating[index]) {
                        for (id in factor.intVars) {
                            if (!relevantIntegers[id]) {
                                relevantIntegers[id] = true
                                changed = true
                            }
                        }
                        for (id in factor.boolVars) {
                            if (!relevantBooleans[id]) {
                                relevantBooleans[id] = true
                                changed = true
                            }
                        }
                    }
                }
            }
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
            val installationStop = request.cancellation
            // An unconditional strict real row is stated as its closed margin row, the row acceptance and the finite
            // lane read.
            val margin = if (sourceFormula == null) {
                source.semantics.effective.feasibilityTolerance.strictMargin()
            } else BigFraction.ZERO
            var rowScaleLoaded = false
            var rowScale: ToleranceRowScale? = null
            fun strictScale(): ToleranceRowScale? {
                if (!rowScaleLoaded) {
                    rowScale = source.toleranceRowScale(installationStop)
                    rowScaleLoaded = true
                }
                return rowScale
            }
            var selectedIndex = 0
            for ((index, factor) in source.factors.withIndex()) {
                if (stopped()) return null
                stop.charge(1)
                if (projections.hasFinitePeer(index)) kept += index
                if (!participating[index]) continue
                if (numericalTolerance && factor is RealFunction) {
                    formulas += PolynomialRealFormula.Constant(true)
                    continue
                }
                val selected = request.encoders[selectedIndex++]
                val encoding = PolynomialEncodingContext(index, factor, lowering, installationStop,
                    integerCoordinate = { integerIds.getOrPut(it) { lowering.opaqueReal().id.index } },
                    realCoordinate = { it })
                val decline = try {
                    when {
                        factor.statesStrictMargin(margin) -> {
                            val scale = strictScale()
                            if (scale == null) {
                                EncoderDecline.RESOURCE
                            } else {
                                encoding.polynomial(polynomialRow(
                                    (factor as Linear).marginRow(strictRowMargin(margin, scale, index)),
                                    { id -> encoding.integer(SourceIntId(id)) },
                                    { id -> encoding.real(SourceRealId(id)) },
                                    encoding::conditional))
                                null
                            }
                        }
                        else -> selected.install(factor, encoding)
                    }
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
                if (stopped()) return null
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
            if (stopped()) return null
            val formula = lowering.formula(formulas)
            if (stopped()) return null
            return SharedPolynomialModel(
                source,
                source.finiteFactorPeer(kept),
                PolynomialTheoryService(formula, source.numBoolVars, lowering.realCount, fixedReals),
                integerIds.toMap(),
                kept.toList(),
                attributions.toList(),
            )
        }

        private fun constant(value: BigFraction): PolynomialExpression = PolynomialRealLowering.constant(value)

        private fun bound(variable: PolynomialExpression, relation: PolynomialRelation, value: BigFraction) =
            PolynomialRealFormula.Atom(variable, relation, constant(value))
    }
}
