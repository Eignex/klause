package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.DivisionConvention
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact

@InternalKlauseApi
class DivModRelation(val quotient: Int, val remainder: Int, val firstFactor: Int, val endFactor: Int)

@InternalKlauseApi
class DivModRelationIndex(
    private val builder: ProblemBuilder,
    private val freshInt: (IntDomain) -> Int = { builder.newInt(it) },
) {
    private val factors get() = builder.factors

    private data class Key(
        val dividend: Int,
        val divisor: Int?,
        val constantDivisor: Long?,
        val convention: DivisionConvention,
    )

    private val relations = HashMap<Key, DivModRelation>()
    private val remainderOnly = HashMap<Key, DivModRelation>()

    fun retain(
        dividend: Int,
        divisor: Int,
        quotient: Int? = null,
        remainder: Int? = null,
        convention: DivisionConvention = DivisionConvention.TRUNCATING,
        requireQuotient: Boolean = quotient != null || remainder == null,
        openDivisor: Boolean = false,
    ): DivModRelation {
        val dividendDomain = builder.intDomains[dividend]
        val divisorDomain = builder.intDomains[divisor]
        val constant = divisorDomain.takeIf { !openDivisor && it.min == it.max }?.min
        val key = Key(dividend, if (constant == null) divisor else null, constant, convention)
        val start = factors.size
        relations[key]?.let { retained ->
            linkOutput(quotient, retained.quotient)
            linkOutput(remainder, retained.remainder)
            return retained
        }
        if (!requireQuotient && Long.MIN_VALUE in dividendDomain && -1L in divisorDomain) {
            remainderOnly[key]?.let { retained ->
                linkOutput(remainder, retained.remainder)
                return retained
            }
            val r = overflowSafeRemainder(dividend, divisor, constant, remainder, convention)
            return DivModRelation(-1, r, start, factors.size).also { remainderOnly[key] = it }
        }
        val aMagnitude = maxOf(bigIntOf(dividendDomain.min).abs(), bigIntOf(dividendDomain.max).abs())
        val qMagnitude = aMagnitude + BIG_ONE
        val q = quotient ?: freshInt(boundedLongDomain(BIG_ZERO - qMagnitude, qMagnitude))
        val priorRemainder = remainderOnly.remove(key)?.remainder
        val r = priorRemainder ?: remainder ?: freshInt(
            if (openDivisor) {
                // With no bound on |divisor|, the whole dividend can survive as the remainder.
                check(convention == DivisionConvention.TRUNCATING)
                IntDomain(minOf(0L, dividendDomain.min), maxOf(0L, dividendDomain.max))
            } else {
                remainderDomain(dividendDomain, divisorDomain, convention)
            },
        )
        if (priorRemainder != null) linkOutput(remainder, priorRemainder)
        factors += if (constant != null) {
            DivMod(dividend, bigIntOf(constant), q, r, convention)
        } else {
            DivMod(dividend, divisor, q, r, convention)
        }
        return DivModRelation(q, r, start, factors.size).also { relations[key] = it }
    }

    private fun overflowSafeRemainder(
        dividend: Int,
        divisor: Int,
        constant: Long?,
        remainder: Int?,
        convention: DivisionConvention,
    ): Int {
        if (constant == -1L) {
            if (remainder == null) return freshInt(IntDomain(0L, 0L))
            factors += Linear(intArrayOf(1), intArrayOf(remainder), LinearOp.EQ, 0)
            return remainder
        }
        val dividendDomain = builder.intDomains[dividend]
        val divisorDomain = builder.intDomains[divisor]
        val r = remainder ?: freshInt(remainderDomain(dividendDomain, divisorDomain, convention))
        // Redirect only the unique signed-word quotient overflow (Long.MIN_VALUE / -1) to divisor 1,
        // which has the same exact remainder 0 in both conventions while keeping the hidden quotient in Long.
        val bNeg1Lit = builder.reifyLinear(intArrayOf(1), intArrayOf(divisor), LinearOp.EQ, -1)
        val overflowLit = if (dividendDomain.min == Long.MIN_VALUE && dividendDomain.max == Long.MIN_VALUE) {
            bNeg1Lit
        } else {
            val aMinLit = builder.reifyLinear(longArrayOf(1L), intArrayOf(dividend), LinearOp.EQ, Long.MIN_VALUE)
            val overLit = Lit.make(builder.newBool(), true)
            factors += Clause(intArrayOf(Lit.negate(overLit), aMinLit))
            factors += Clause(intArrayOf(Lit.negate(overLit), bNeg1Lit))
            factors += Clause(intArrayOf(overLit, Lit.negate(aMinLit), Lit.negate(bNeg1Lit)))
            overLit
        }
        val bEffDomain = if (1L in divisorDomain) {
            divisorDomain
        } else {
            IntDomain(minOf(divisorDomain.min, 1L), maxOf(divisorDomain.max, 1L))
        }
        val bEff = freshInt(bEffDomain)
        val eqOne = builder.reifyLinear(intArrayOf(1), intArrayOf(bEff), LinearOp.EQ, 1)
        factors += Clause(intArrayOf(Lit.negate(overflowLit), eqOne))
        val eqDivisor = builder.reifyLinear(intArrayOf(1, -1), intArrayOf(bEff, divisor), LinearOp.EQ, 0)
        factors += Clause(intArrayOf(overflowLit, eqDivisor))
        val q = freshInt(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE))
        factors += DivMod(dividend, bEff, q, r, convention)
        return r
    }

    private fun linkOutput(output: Int?, retainedOutput: Int) {
        if (output != null && output != retainedOutput) {
            factors += Linear(intArrayOf(1, -1), intArrayOf(output, retainedOutput), LinearOp.EQ, 0)
        }
    }

    private fun boundedLongDomain(lower: BigInt, upper: BigInt): IntDomain {
        val lo = maxOf(bigIntOf(Long.MIN_VALUE), minOf(bigIntOf(Long.MAX_VALUE), lower))
        val hi = maxOf(bigIntOf(Long.MIN_VALUE), minOf(bigIntOf(Long.MAX_VALUE), upper))
        return IntDomain(lo.toLongExact(), hi.toLongExact())
    }

    private fun remainderDomain(
        dividendDomain: IntDomain,
        divisorDomain: IntDomain,
        convention: DivisionConvention,
    ): IntDomain {
        val bMagnitude = maxOf(bigIntOf(divisorDomain.min).abs(), bigIntOf(divisorDomain.max).abs())
        val rMagnitude = maxOf(BIG_ZERO, bMagnitude - BIG_ONE)
        val lowerR = if (convention == DivisionConvention.EUCLIDEAN || dividendDomain.min >= 0L) {
            BIG_ZERO
        } else {
            BIG_ZERO - rMagnitude
        }
        val upperR = if (convention == DivisionConvention.TRUNCATING && dividendDomain.max <= 0L) {
            BIG_ZERO
        } else {
            rMagnitude
        }
        return boundedLongDomain(lowerR, upperR)
    }
}
