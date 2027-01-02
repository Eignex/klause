package com.eignex.klause.theory

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.difference.isDifferenceFactor
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.ExactRealEquality
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.Problem
import com.eignex.klause.lowering.literalFormula
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.attachedFactorProjections
import com.eignex.klause.theory.qflra.exactTheoryOwnable

/** Built-in encoders for every factor kind, with exact, guarded and finite-conditioned semantics. */
object BuiltInEncoderProvider : EncoderProvider {
    private val unsupported = Encoder(EncoderSupport.UNSUPPORTED)
    private val relaxation = Encoder(EncoderSupport.RELAXATION_ONLY)
    private val nativeLinear = Encoder(EncoderSupport.DIRECT, installer = ::installLinear)
    private val equivalentLinear = Encoder(EncoderSupport.EQUIVALENT, installer = ::installLinear)
    private val polynomialClause = Encoder(EncoderSupport.DIRECT) { view, encoding ->
        view as Clause
        val literals = view.literals.map { literal ->
            encoding.cancellation.polynomialSourceCheckpoint(1)
            literalFormula(literal)
        }
        encoding.polynomial(PolynomialRealFormula.Or(literals))
        null
    }
    private val polynomialRows = Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
        val form = checkNotNull(view.linearForm)
        val rows = form.rows.map(encoding::polynomialRow)
        encoding.polynomial(if (form is LinearForm.Disjunction) PolynomialRealFormula.Or(rows)
        else PolynomialRealFormula.And(rows))
        null
    }

    override fun select(factor: Factor, target: EncodingTarget): Encoder = when {
        factor is Clause -> when (target) {
            EncodingTarget.LINEAR, EncodingTarget.DIFFERENCE -> nativeLinear
            EncodingTarget.POLYNOMIAL -> polynomialClause
            else -> unsupported
        }
        target !in EncodingTarget.entries -> unsupported
        factor is AllDifferent -> when (target) {
            EncodingTarget.LINEAR -> AllDifferentEncoder.linear
            EncodingTarget.POLYNOMIAL -> AllDifferentEncoder.polynomial
            else -> unsupported
        }
        factor is Linear && factor.isImplied -> when (target) {
            EncodingTarget.LINEAR -> ImpliedLinearEncoder.linearBoolImplied
            EncodingTarget.POLYNOMIAL -> ImpliedLinearEncoder.polynomialBoolImplied
            else -> unsupported
        }
        factor is ArrayMinMax && (!factor.isReal || target != EncodingTarget.DIFFERENCE) -> selectionEncoder
        factor is Element && (!factor.isReal || target != EncodingTarget.DIFFERENCE) -> selectionEncoder
        factor is Abs && target == EncodingTarget.LINEAR -> AbsEncoding.linear
        factor is Abs && target == EncodingTarget.POLYNOMIAL -> AbsEncoding.polynomial
        factor is ExactRealEquality -> exactRealEqualityEncoder(factor, target)
        factor is Power -> PowerEncoders.select(factor, target)
        factor is DivMod -> divModEncoder(factor, target)
        factor is Product -> productEncoder(factor, target)
        factor is RealFiniteDomain -> realFiniteDomainEncoder(target)
        factor.exactTheoryOwnable && (target != EncodingTarget.DIFFERENCE ||
            (factor.variables.reals.isEmpty() && isDifferenceFactor(factor))) -> when {
            target == EncodingTarget.POLYNOMIAL -> polynomialRows
            factor is LinearRow && (factor !is Linear || factor.isSingleComparison) -> nativeLinear
            else -> equivalentLinear
        }
        factor.linearForm is LinearForm.Relaxation -> relaxation
        else -> unsupported
    }

    private fun installLinear(view: Factor, encoding: TheoryEncoding): EncoderDecline? {
        encoding.linear(checkNotNull(view.linearForm))
        return null
    }
}

internal val defaultEncoderProviders: FactorProjectionProviders =
    FactorProjectionProviders.Empty.withKeyedRole(encoderRoleBinding(BuiltInEncoderProvider, builtIn = true))

@InternalKlauseApi
fun Problem.selectedEncoderProjections(): PreparedFactorProjections =
    attachedFactorProjections() ?: defaultEncoderProviders.prepare(this)
