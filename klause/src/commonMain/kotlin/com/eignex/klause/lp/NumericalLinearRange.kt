package com.eignex.klause.lp

import com.eignex.util.numbers.BigFraction

internal class NumericalLinearRange(
    val coefficients: List<BigFraction>,
    val lower: BigFraction,
    val upper: BigFraction,
)
