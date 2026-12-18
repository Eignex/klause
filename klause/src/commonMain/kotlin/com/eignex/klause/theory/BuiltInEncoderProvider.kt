package com.eignex.klause.theory

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.ExactRealEquality
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.arithmetic.indicatedLinearForm
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lowering.polynomialRow
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.solver.hasCompleteDifferenceCoverage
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
            val variable = PolynomialRealFormula.BooleanVariable(SourceBoolId(Lit.variable(literal)))
            if (Lit.isPositive(literal)) variable else PolynomialRealFormula.Not(variable)
        }
        encoding.polynomial(PolynomialRealFormula.Or(literals))
        null
    }
    private val polynomialRows = Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
        val form = checkNotNull(view.linearForm)
        val rows = form.rows.map {
            polynomialRow(it,
                { id -> encoding.integer(SourceIntId(id)) },
                { id -> encoding.real(SourceRealId(id)) }, encoding::conditional)
        }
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
            EncodingTarget.LINEAR -> LinearIndicatorEncoder.linearBoolImplied
            EncodingTarget.POLYNOMIAL -> LinearIndicatorEncoder.polynomialBoolImplied
            else -> unsupported
        }
        factor.indicatedLinearForm != null -> when (target) {
            EncodingTarget.LINEAR -> LinearIndicatorEncoder.linear
            EncodingTarget.POLYNOMIAL -> LinearIndicatorEncoder.polynomial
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
            (factor.variables.reals.isEmpty() && differenceSupported(factor))) -> when {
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

    private fun differenceSupported(factor: Factor): Boolean {
        if (factor.intVars.isEmpty()) return true
        val form = factor.linearForm as? LinearForm.Conjunction ?: return false
        if (form.rows.any { row ->
                row.size > 2 || (row.isIntegerOnly && row.constants is IntegerConstants && row.size == 2 &&
                    row.coeff(0) != Long.MIN_VALUE && row.coeff(0) != -row.coeff(1))
            }) return false
        return hasCompleteDifferenceCoverage(arrayOf(factor))
    }
}
