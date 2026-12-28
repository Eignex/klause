package com.eignex.klause.theory

import com.eignex.klause.factor.arithmetic.ExactRealEquality
import com.eignex.klause.theory.qfnra.algebraicFixing

internal fun exactRealEqualityEncoder(factor: ExactRealEquality, target: EncodingTarget): Encoder {
    if (target != EncodingTarget.POLYNOMIAL || factor.value.algebraic == null) {
        return Encoder(EncoderSupport.UNSUPPORTED)
    }
    return Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
        view as ExactRealEquality
        encoding.polynomial(algebraicFixing(encoding.real(view.id), requireNotNull(view.value.algebraic)))
        null
    }
}
