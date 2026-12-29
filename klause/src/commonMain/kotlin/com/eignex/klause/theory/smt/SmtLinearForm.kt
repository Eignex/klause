package com.eignex.klause.theory.smt

import com.eignex.util.numbers.BigFraction

// `Σ coefficients·columns + constant`, over distinct tagged column references.
internal class SmtLinearForm(
    val columns: IntArray,
    val coefficients: List<BigFraction>,
    val constant: BigFraction,
)
