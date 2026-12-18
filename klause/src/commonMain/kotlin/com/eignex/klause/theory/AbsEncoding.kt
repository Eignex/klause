package com.eignex.klause.theory

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lowering.absoluteValueRows
import com.eignex.klause.lowering.polynomialRow

internal object AbsEncoding {
    val linear = Encoder(EncoderSupport.EQUIVALENT) { factor, encoding ->
        for (form in absoluteValueRows(factor as Abs)) encoding.linear(form)
        null
    }

    val polynomial = Encoder(EncoderSupport.EQUIVALENT) { factor, encoding ->
        installPolynomial(absoluteValueRows(factor as Abs), encoding)
    }

    private fun installPolynomial(forms: List<LinearForm>, encoding: TheoryEncoding): EncoderDecline? {
        val formulas = forms.map { form ->
            val rows = form.rows.map {
                if (encoding.cancellation()) return EncoderDecline.RESOURCE
                encoding.cancellation.charge(it.size.toLong() + 1)
                polynomialRow(
                    it,
                    { id -> encoding.integer(SourceIntId(id)) },
                    { id -> encoding.real(SourceRealId(id)) },
                    encoding::conditional,
                )
            }
            if (form is LinearForm.Disjunction) PolynomialRealFormula.Or(rows) else PolynomialRealFormula.And(rows)
        }
        if (encoding.cancellation()) return EncoderDecline.RESOURCE
        encoding.polynomial(PolynomialRealFormula.And(formulas))
        return null
    }
}
