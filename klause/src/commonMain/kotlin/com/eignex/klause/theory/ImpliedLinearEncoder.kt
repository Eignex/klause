package com.eignex.klause.theory

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.lowering.literalFormula

internal object ImpliedLinearEncoder {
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
        val inactive = literalFormula(Lit.negate(lit))
        val rows = checkNotNull(factor.guardedForm).rows.map(encoding::polynomialRow)
        val enabled = if (rows.size == 1) rows.single() else PolynomialRealFormula.And(rows)
        encoding.polynomial(PolynomialRealFormula.Or(listOf(inactive, enabled)))
        null
    }
}
