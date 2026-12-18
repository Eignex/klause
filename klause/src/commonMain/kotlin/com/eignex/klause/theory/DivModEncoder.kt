package com.eignex.klause.theory

import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lowering.divModLinearFormula
import com.eignex.klause.lowering.divModPolynomialFormula
import com.eignex.klause.lowering.polynomialRow
import com.eignex.klause.lowering.wideDivModRows

internal fun divModEncoder(factor: DivMod, target: EncodingTarget): Encoder = when {
    factor.isWide -> when (target) {
        EncodingTarget.LINEAR -> Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
            for (row in wideDivModRows(view as DivMod)) encoding.linear(checkNotNull(row.linearForm))
            null
        }
        EncodingTarget.POLYNOMIAL -> Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
            encoding.polynomial(
                PolynomialRealFormula.And(
                    wideDivModRows(view as DivMod).map { row ->
                        polynomialRow(
                            row,
                            { encoding.integer(SourceIntId(it)) },
                            { encoding.real(SourceRealId(it)) },
                            encoding::conditional,
                        )
                    },
                ),
            )
            null
        }
        else -> Encoder(EncoderSupport.UNSUPPORTED)
    }
    target == EncodingTarget.LINEAR -> Encoder(
        if (factor.constantDivisor != null) EncoderSupport.EQUIVALENT else EncoderSupport.CONDITIONED,
        factor.divisor?.let { listOf(SourceIntId(it)) }.orEmpty(),
    ) { view, encoding ->
        view as DivMod
        val divisor = view.constantDivisor ?: encoding.fixedInteger(SourceIntId(checkNotNull(view.divisor)))
            ?: return@Encoder EncoderDecline.CONDITIONS
        encoding.linearFormula(divModLinearFormula(view, divisor))
        null
    }
    target == EncodingTarget.POLYNOMIAL -> Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
        encoding.polynomial(divModPolynomialFormula(view as DivMod) { encoding.integer(SourceIntId(it)) })
        null
    }
    else -> Encoder(EncoderSupport.UNSUPPORTED)
}
