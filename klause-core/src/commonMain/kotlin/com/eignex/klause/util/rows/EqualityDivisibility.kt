package com.eignex.klause.util.rows

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.remainderOf

// A word GCD encodes the magnitude 2^63 as Long.MIN_VALUE. The remainder's zero test is sign-independent.
@InternalKlauseApi
fun equalityIsIndivisible(bound: Long, coefficientGcd: Long): Boolean = when (coefficientGcd) {
    0L -> bound != 0L
    1L -> false
    else -> bound % coefficientGcd != 0L
}

@InternalKlauseApi
fun equalityIsIndivisible(bound: BigInt, coefficientGcd: BigInt): Boolean = when {
    coefficientGcd.isZero() -> !bound.isZero()
    coefficientGcd == BIG_ONE -> false
    else -> !bound.remainderOf(coefficientGcd).isZero()
}
