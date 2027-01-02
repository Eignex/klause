package com.eignex.klause.util.real

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times

// An outward integer enclosure [lo, hi] of pi * 2^[scaleBits] via Machin's formula, with one [step] per series term.
@InternalKlauseApi
fun machinPi(scaleBits: Int, step: () -> Unit): Pair<BigInt, BigInt> {
    fun atanRecipBounds(m: Long): Pair<BigInt, BigInt> {
        val mBig = bigIntOf(m)
        val mSq = bigIntOf(m * m)
        val scale = BIG_ONE shl scaleBits
        var term = scale / mBig
        var sumLo = BIG_ZERO
        var sumHi = BIG_ZERO
        var k = 0L
        while (term > BIG_ZERO) {
            step()
            val denom = bigIntOf(2L * k + 1L)
            // True term_k lies in [term, term + k + 1] because each integer division drops at most 1.
            val termHi = term + bigIntOf(k + 1L)
            val qLo = term / denom
            val qHi = (termHi + denom - BIG_ONE) / denom
            if (k and 1L == 0L) {
                sumLo += qLo
                sumHi += qHi
            } else {
                sumLo -= qHi
                sumHi -= qLo
            }
            term /= mSq
            k++
        }
        // Remaining alternating tail has magnitude at most the next term <= (k + 1) / (2k + 1) <= 1.
        sumLo -= BIG_ONE
        sumHi += BIG_ONE
        return sumLo to sumHi
    }
    val (a5Lo, a5Hi) = atanRecipBounds(5L)
    val (a239Lo, a239Hi) = atanRecipBounds(239L)
    val piLo = bigIntOf(16L) * a5Lo - bigIntOf(4L) * a239Hi
    val piHi = bigIntOf(16L) * a5Hi - bigIntOf(4L) * a239Lo
    return piLo to piHi
}
