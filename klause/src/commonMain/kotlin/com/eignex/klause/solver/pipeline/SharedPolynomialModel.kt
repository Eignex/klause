@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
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
    // The source slack [service] states, or null when its formula is the exact source.
    val tolerance: PolynomialTolerance?,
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
            widening: PolynomialTolerance? = null,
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
            fun visit(): Boolean {
                if (widening == null) return true
                stop.charge(1)
                return !stopped()
            }
            if (stopped()) return null
            if ((0 until source.numIntVars).any {
                if (!visit()) return null
                !source.intBounds.hasLower(it) || !source.intBounds.hasUpper(it)
            }) {
                return null
            }
            val participating = BooleanArray(source.numFactors)
            val relevantIntegers = BooleanArray(source.numIntVars)
            val relevantBooleans = BooleanArray(source.numBoolVars)
            for ((index, factor) in source.factors.withIndex()) {
                if (stopped() || !visit()) return null
                val continuous = factor.variables.reals.isNotEmpty() ||
                    factor.linearForm?.rows?.any {
                        if (!visit()) return null
                        it.constants is RealConstants
                    } == true
                val required = continuous ||
                    projections.capabilities(index).propagation == PropagationCapability.UNSUPPORTED
                if (required) participating[index] = true
            }
            var changed = true
            while (changed) {
                if (stopped()) return null
                changed = false
                for ((index, factor) in source.factors.withIndex()) {
                    if (stopped() || !visit()) return null
                    if (!participating[index] && projections.encoder(index, EncodingTarget.POLYNOMIAL).enforcesSource) {
                        val sharesColumn = factor.intVars.any {
                            if (!visit()) return null
                            relevantIntegers[it]
                        } || factor.boolVars.any {
                            if (!visit()) return null
                            relevantBooleans[it]
                        }
                        if (sharesColumn) {
                            participating[index] = true
                            changed = true
                        }
                    }
                    if (participating[index]) {
                        for (id in factor.intVars) {
                            if (!visit()) return null
                            if (!relevantIntegers[id]) {
                                relevantIntegers[id] = true
                                changed = true
                            }
                        }
                        for (id in factor.boolVars) {
                            if (!visit()) return null
                            if (!relevantBooleans[id]) {
                                relevantBooleans[id] = true
                                changed = true
                            }
                        }
                    }
                }
            }
            val selectedFactors = participating.indices.filter {
                if (!visit()) return null
                participating[it]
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
            val tolerance = widening?.takeIf { sourceFormula == null }
            // Both the exact and the widened formula state an unconditional strict real row as its closed margin row,
            // the row acceptance and the finite lane read.
            val margin = if (sourceFormula == null) {
                source.semantics.effective.feasibilityTolerance.strictMargin()
            } else BigFraction.ZERO
            var selectedIndex = 0
            for ((index, factor) in source.factors.withIndex()) {
                if (stopped()) return null
                stop.charge(1)
                if (projections.hasFinitePeer(index)) kept += index
                if (!participating[index]) continue
                val selected = request.encoders[selectedIndex++]
                val widened = tolerance?.takeIf { it.widens(factor) }
                val substituted = LinkedHashMap<Int, Int>()
                val encoding = PolynomialEncodingContext(index, factor, lowering, installationStop,
                    integerCoordinate = { integerIds.getOrPut(it) { lowering.opaqueReal().id.index } },
                    realCoordinate = { substituted[it] ?: it })
                val decline = try {
                    when {
                        factor.statesStrictMargin(margin) -> null.also {
                            encoding.polynomial(polynomialRow((factor as Linear).marginRow(margin),
                                { id -> encoding.integer(SourceIntId(id)) }, { id -> encoding.real(SourceRealId(id)) },
                                encoding::conditional))
                        }
                        widened == null -> selected.install(factor, encoding)
                        widened.readsRows(factor) -> null.also { encoding.polynomial(widened.rows(factor, encoding)) }
                        else -> {
                            val isolated = widened.substitutions(factor)
                            if (isolated == null) {
                                val formula = widened.coordinates(factor, encoding)
                                if (formula == null) EncoderDecline.UNSUPPORTED
                                else null.also { encoding.polynomial(formula) }
                            } else {
                                for (id in isolated) substituted[id] = lowering.opaqueReal().id.index
                                selected.install(factor, encoding)
                            }
                        }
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
                for ((id, exact) in substituted) formulas += checkNotNull(widened).band(real(id), real(exact))
                attributions += encoding.attribution()
            }
            val fixedReals = LinkedHashMap<Int, BigFraction>()
            for (id in 0 until source.numRealVars) {
                if (stopped()) return null
                if (tolerance != null) stop.charge(1)
                val lower = source.realLower[id]
                val upper = source.realUpper[id]
                if (lower.isNaN() || upper.isNaN()) return null
                if (lower == Double.POSITIVE_INFINITY || upper == Double.NEGATIVE_INFINITY) {
                    formulas += PolynomialRealFormula.Constant(false)
                }
                val lowerValue = BigFraction.ofDouble(lower)
                val upperValue = BigFraction.ofDouble(upper)
                if (lowerValue != null) {
                    val slack = tolerance?.declaration(id, lowerValue) ?: BigFraction.ZERO
                    formulas += bound(real(id), PolynomialRelation.GE, lowerValue - slack)
                    if (slack.isZero && lower == upper) fixedReals[id] = lowerValue
                }
                if (upperValue != null) {
                    val slack = tolerance?.declaration(id, upperValue) ?: BigFraction.ZERO
                    formulas += bound(real(id), PolynomialRelation.LE, upperValue + slack)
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
                tolerance,
            )
        }

        private fun constant(value: BigFraction): PolynomialExpression = PolynomialRealLowering.constant(value)

        private fun bound(variable: PolynomialExpression, relation: PolynomialRelation, value: BigFraction) =
            PolynomialRealFormula.Atom(variable, relation, constant(value))
    }
}
