package com.eignex.klause.theory

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.indicatedLinearForm
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.polynomialRow
import com.eignex.util.numbers.BigFraction

internal object LinearIndicatorEncoder {
    val linearBoolImplied = Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
        val factor = view as Linear
        val lit = factor.activatorLit
        val inactive = LinearEncodingFormula.Relation(
            LinearForm.Conjunction(listOf(LinearRow.ofBools(intArrayOf(Lit.negate(lit)), LinearOp.GE, 1L))),
        )
        encoding.linearFormula(
            LinearEncodingFormula.Or(
                listOf(inactive, LinearEncodingFormula.Relation(checkNotNull(factor.guardedForm))),
            ),
        )
        null
    }

    val polynomialBoolImplied = Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
        val factor = view as Linear
        val lit = factor.activatorLit
        val variable = PolynomialRealFormula.BooleanVariable(SourceBoolId(Lit.variable(lit)))
        val inactive = if (Lit.isPositive(lit)) PolynomialRealFormula.Not(variable) else variable
        val rows = checkNotNull(factor.guardedForm).rows.map { row ->
            polynomialRow(row, { id -> encoding.integer(SourceIntId(id)) },
                { id -> encoding.real(SourceRealId(id)) }, encoding::conditional)
        }
        val enabled = if (rows.size == 1) rows.single() else PolynomialRealFormula.And(rows)
        encoding.polynomial(PolynomialRealFormula.Or(listOf(inactive, enabled)))
        null
    }

    val linear = Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
        val source = checkNotNull(view.indicatedLinearForm)
        val inactive = LinearEncodingFormula.Comparison(EncodingAffineExpression(listOf(
            EncodingLinearTerm.source(Term.ofIntVar(source.indicator), BigFraction.ONE),
        )), LinearOp.NE, BigFraction.ofLong(source.trigger))
        encoding.linearFormula(LinearEncodingFormula.Or(listOf(inactive,
            LinearEncodingFormula.Relation(source.form))))
        null
    }

    val polynomial = Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
        val source = checkNotNull(view.indicatedLinearForm)
        val inactive = PolynomialRealFormula.Atom(encoding.integer(SourceIntId(source.indicator)),
            PolynomialRelation.NE, PolynomialRealLowering.constant(BigFraction.ofLong(source.trigger)))
        val rows = source.form.rows.map { row ->
            polynomialRow(row, { id -> encoding.integer(SourceIntId(id)) },
                { id -> encoding.real(SourceRealId(id)) }, encoding::conditional)
        }
        val enabled = if (rows.size == 1) rows.single() else PolynomialRealFormula.And(rows)
        encoding.polynomial(PolynomialRealFormula.Or(listOf(inactive, enabled)))
        null
    }
}
