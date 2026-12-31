package com.eignex.klause.factor.global

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Term
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
fun translatedDistinct(vararg offsets: Long): AllDifferent =
    translatedDistinct(offsets.map(BigFraction::ofLong))

@InternalKlauseApi
fun translatedDistinct(offsets: List<BigFraction>): AllDifferent = AllDifferent(
    offsets.mapIndexed { i, offset ->
        AllDifferent.Operand(intArrayOf(Term.ofIntVar(i)), listOf(BigFraction.ONE), offset)
    },
)
