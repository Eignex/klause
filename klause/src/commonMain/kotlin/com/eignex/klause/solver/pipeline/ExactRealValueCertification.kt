package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl

internal fun certifyExactRealValue(
    value: ExactRealValue,
    stop: ExecutionControl,
): ExactRealValue = if (value.certified) value else ExactRealArithmetic(
    TranscendentalArithmetic(stop),
    AlgebraicArithmetic(PolynomialArithmetic(stop)),
).certify(value)
