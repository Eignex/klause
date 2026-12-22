package com.eignex.klause.propagation

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.times

// Division rule of Elffers and Nordström ("Divide and Conquer: Towards Faster Pseudo-Boolean Solving", IJCAI 2018,
// https://doi.org/10.24963/ijcai.2018/180) on `Σ weights(j)·z(j) ≥ degree` over integer distances
// 0 ≤ z(j) ≤ span(j) with nonnegative weights. `cut(j, r)` names how much of term j's weight to weaken away when
// the divisor leaves remainder r; zero keeps the term for upward rounding. Rewrites [weights] and returns the
// divided degree. Pseudo-Boolean literals are distances with span one.
internal inline fun divideRoundingUp(
    weights: Array<BigInt>,
    degree: BigInt,
    divisor: BigInt,
    budget: ArithmeticLearningBudget?,
    span: (Int) -> BigInt,
    cut: (Int, BigInt) -> BigInt,
): BigInt {
    if (divisor <= BIG_ONE) return degree
    var weakened = degree
    for (index in weights.indices) {
        val weight = weights[index]
        budget?.scalar(weight, divisor)
        val remainder = weight % divisor
        if (remainder == BIG_ZERO) continue
        val removed = cut(index, remainder)
        if (removed == BIG_ZERO) continue
        val reach = span(index)
        budget?.scalar(removed, reach)
        val paid = removed * reach
        budget?.scalar(weakened, paid)
        // z(j) ≤ span(j) bounds the dropped part by removed·span(j), so paying that from the degree stays implied.
        weakened -= paid
        weights[index] = weight - removed
    }
    for (index in weights.indices) {
        budget?.scalar(weights[index], divisor)
        weights[index] = ceilDiv(weights[index], divisor)
    }
    budget?.scalar(weakened, divisor)
    // z(j) ≥ 0, so ceil(w/d)·z(j) ≥ (w/d)·z(j) and the left side reaches degree/d; it is an integer, so it reaches
    // the degree rounded up.
    return ceilDiv(weakened, divisor)
}
