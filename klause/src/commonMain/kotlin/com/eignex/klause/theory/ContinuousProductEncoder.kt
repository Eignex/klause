package com.eignex.klause.theory

import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal fun productEncoder(factor: Product, target: EncodingTarget): Encoder = when {
    target == EncodingTarget.POLYNOMIAL -> polynomialProduct
    target == EncodingTarget.LINEAR && factor.isMixed -> conditionedMixedProduct(factor)
    target == EncodingTarget.LINEAR && factor.isReal && factor.finiteChoices != null -> finiteLinearProduct
    else -> Encoder(EncoderSupport.UNSUPPORTED)
}

private fun TheoryEncoding.termExpr(ref: Int): PolynomialExpression =
    if (Term.isInt(ref)) integer(SourceIntId(Term.intVar(ref))) else real(SourceRealId(Term.realVar(ref)))

private val polynomialProduct = Encoder(EncoderSupport.DIRECT) { view, encoding ->
    view as Product
    encoding.polynomial(
        PolynomialRealFormula.Atom(
            PolynomialExpression.Product(listOf(encoding.termExpr(view.aRef), encoding.termExpr(view.bRef))),
            PolynomialRelation.EQ,
            encoding.termExpr(view.resultRef),
        ),
    )
    view.finiteChoices?.let { choices ->
        val alternatives = ArrayList<PolynomialRealFormula>()
        for (index in 0 until choices.size) {
            if (encoding.cancellation()) return@Encoder EncoderDecline.RESOURCE
            encoding.cancellation.charge(1)
            val value = requireNotNull(BigFraction.ofDouble(choices.valueAt(index)))
            val member = PolynomialRealFormula.Atom(
                encoding.real(SourceRealId(choices.operand)),
                PolynomialRelation.EQ,
                PolynomialExpression.Constant.of(value.num, value.den),
            )
            alternatives += member
            if (choices.hasGuards) {
                val literal = choices.literalAt(index)
                val variable = PolynomialRealFormula.BooleanVariable(SourceBoolId(Lit.variable(literal)))
                val guard = if (Lit.isPositive(literal)) variable else PolynomialRealFormula.Not(variable)
                encoding.polynomial(
                    PolynomialRealFormula.And(
                        listOf(
                            PolynomialRealFormula.Or(listOf(PolynomialRealFormula.Not(guard), member)),
                            PolynomialRealFormula.Or(listOf(guard, PolynomialRealFormula.Not(member))),
                        ),
                    ),
                )
            }
        }
        encoding.polynomial(PolynomialRealFormula.Or(alternatives))
    }
    null
}

private fun conditionedMixedProduct(factor: Product): Encoder = Encoder(
    EncoderSupport.CONDITIONED,
    listOf(SourceIntId(factor.intOperand)),
) { view, encoding ->
    view as Product
    val value = encoding.fixedInteger(SourceIntId(view.intOperand)) ?: return@Encoder EncoderDecline.CONDITIONS
    encoding.linear(
        ExactSearchRow.of(
            intArrayOf(Term.ofRealVar(view.result), Term.ofRealVar(view.realOperand)),
            listOf(BigFraction.ONE, BigFraction.of(value, BIG_ONE).negated()),
            LinearOp.EQ,
            BigFraction.ZERO,
        ).linearForm,
    )
    null
}

private val finiteLinearProduct = Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
    view as Product
    val choices = checkNotNull(view.finiteChoices)
    val other = if (choices.operand == view.a) view.b else view.a
    val cover = ArrayList<LinearRow>()
    for (index in 0 until choices.size) {
        if (encoding.cancellation()) return@Encoder EncoderDecline.RESOURCE
        encoding.cancellation.charge(2)
        val value = requireNotNull(BigFraction.ofDouble(choices.valueAt(index)))
        val selected = ExactSearchRow.of(
            intArrayOf(Term.ofRealVar(choices.operand)),
            listOf(BigFraction.ONE),
            LinearOp.EQ,
            value,
        )
        val absent = ExactSearchRow.of(
            intArrayOf(Term.ofRealVar(choices.operand)),
            listOf(BigFraction.ONE),
            LinearOp.NE,
            value,
        )
        val product = ExactSearchRow.of(
            intArrayOf(Term.ofRealVar(view.result), Term.ofRealVar(other)),
            listOf(BigFraction.ONE, value.negated()),
            LinearOp.EQ,
            BigFraction.ZERO,
        )
        cover += selected
        encoding.linear(LinearForm.Disjunction(listOf(absent, product)))
        if (choices.hasGuards) {
            fun guard(truth: Boolean): LinearRow = ExactSearchRow.of(
                intArrayOf(Term.ofLit(choices.literalAt(index))),
                listOf(BigFraction.ONE),
                LinearOp.EQ,
                if (truth) BigFraction.ONE else BigFraction.ZERO,
            )
            encoding.linear(LinearForm.Disjunction(listOf(guard(false), selected)))
            encoding.linear(LinearForm.Disjunction(listOf(guard(true), absent)))
        }
    }
    encoding.linear(LinearForm.Disjunction(cover))
    null
}
