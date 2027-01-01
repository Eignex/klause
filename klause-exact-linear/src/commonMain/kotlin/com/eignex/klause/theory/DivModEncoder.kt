package com.eignex.klause.theory

import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.DivisionConvention
import com.eignex.klause.factor.arithmetic.wideDivModRows
import com.eignex.klause.ir.SourceIntId

internal fun divModEncoder(factor: DivMod, target: EncodingTarget): Encoder = when {
    factor.isWide -> when (target) {
        EncodingTarget.LINEAR -> Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
            view as DivMod
            if (view.convention == DivisionConvention.EUCLIDEAN) {
                for (row in wideDivModRows(view)) encoding.linear(checkNotNull(row.linearForm))
            } else {
                encoding.linearFormula(wideDivModLinearFormula(view))
            }
            null
        }
        EncodingTarget.POLYNOMIAL -> Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
            encoding.polynomial(wideDivModPolynomialFormula(view as DivMod) { encoding.integer(SourceIntId(it)) })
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
