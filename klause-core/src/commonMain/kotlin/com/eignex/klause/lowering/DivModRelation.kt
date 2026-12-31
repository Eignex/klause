package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.DivisionConvention
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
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
class DivModRelation(val quotient: Int, val remainder: Int, val factors: List<Factor>)

@InternalKlauseApi
class DivModRelationIndex {
    private data class Key(
        val dividend: Int,
        val divisor: Int?,
        val constantDivisor: Long?,
        val convention: DivisionConvention,
    )

    private val relations = HashMap<Key, DivMod>()
    private val remainderOnly = HashMap<Key, Int>()

    @Suppress("LongParameterList")
    fun retain(
        dividend: Int,
        divisor: Int,
        dividendDomain: IntDomain,
        divisorDomain: IntDomain,
        quotient: Int?,
        remainder: Int?,
        freshInt: (IntDomain) -> Int,
        convention: DivisionConvention = DivisionConvention.TRUNCATING,
        requireQuotient: Boolean = quotient != null || remainder == null,
        freshBool: (() -> Int)? = null,
        openDivisor: Boolean = false,
    ): DivModRelation {
        val constant = divisorDomain.takeIf { !openDivisor && it.min == it.max }?.min
        val key = Key(dividend, if (constant == null) divisor else null, constant, convention)
        val retained = relations[key]
        if (retained != null) {
            val aliases = ArrayList<Factor>(2)
            linkOutput(aliases, quotient, retained.quotient)
            linkOutput(aliases, remainder, retained.remainder)
            return DivModRelation(retained.quotient, retained.remainder, aliases)
        }
        val quotientCanOverflow = Long.MIN_VALUE in dividendDomain && -1L in divisorDomain
        if (!requireQuotient && quotientCanOverflow) {
            return retainOverflowSafeRemainder(
                key, dividend, divisor, constant, dividendDomain, divisorDomain,
                remainder, freshInt, freshBool, convention,
            )
        }
        val aMagnitude = maxOf(bigIntOf(dividendDomain.min).abs(), bigIntOf(dividendDomain.max).abs())
        val qMagnitude = aMagnitude + BIG_ONE
        val q = quotient ?: freshInt(boundedLongDomain(BIG_ZERO - qMagnitude, qMagnitude))
        val priorRemainder = remainderOnly.remove(key)
        val r = priorRemainder ?: remainder ?: freshInt(
            if (openDivisor) {
                // With no bound on |divisor|, the whole dividend can survive as the remainder.
                check(convention == DivisionConvention.TRUNCATING)
                IntDomain(minOf(0L, dividendDomain.min), maxOf(0L, dividendDomain.max))
            } else {
                remainderDomain(dividendDomain, divisorDomain, convention)
            },
        )
        val factors = ArrayList<Factor>(2)
        if (priorRemainder != null) linkOutput(factors, remainder, priorRemainder)
        val factor = if (constant != null) {
            DivMod(dividend, bigIntOf(constant), q, r, convention)
        } else {
            DivMod(dividend, divisor, q, r, convention)
        }
        factors += factor
        relations[key] = factor
        return DivModRelation(q, r, factors)
    }

    @Suppress("LongParameterList")
    private fun retainOverflowSafeRemainder(
        key: Key,
        dividend: Int,
        divisor: Int,
        constant: Long?,
        dividendDomain: IntDomain,
        divisorDomain: IntDomain,
        remainder: Int?,
        freshInt: (IntDomain) -> Int,
        freshBool: (() -> Int)?,
        convention: DivisionConvention,
    ): DivModRelation {
        val existing = remainderOnly[key]
        if (existing != null) {
            val aliases = ArrayList<Factor>(1)
            linkOutput(aliases, remainder, existing)
            return DivModRelation(-1, existing, aliases)
        }
        if (constant == -1L) {
            val r = remainder ?: freshInt(IntDomain(0L, 0L))
            val factors = if (remainder != null) {
                listOf(Linear(intArrayOf(1), intArrayOf(r), LinearOp.EQ, 0))
            } else {
                emptyList()
            }
            remainderOnly[key] = r
            return DivModRelation(-1, r, factors)
        }
        val allocBool = requireNotNull(freshBool) {
            "remainder-only div/mod with variable overflow divisor requires freshBool"
        }
        val r = remainder ?: freshInt(remainderDomain(dividendDomain, divisorDomain, convention))
        val factors = ArrayList<Factor>(10)
        // Redirect only the unique signed-word quotient overflow (Long.MIN_VALUE / -1) to divisor 1,
        // which has the same exact remainder 0 in both conventions while keeping the hidden quotient in Long.
        val bNeg1 = allocBool()
        factors += Linear.reified(Lit.make(bNeg1, true), intArrayOf(1), intArrayOf(divisor), LinearOp.EQ, -1)
        val overflowLit = if (dividendDomain.min == Long.MIN_VALUE && dividendDomain.max == Long.MIN_VALUE) {
            Lit.make(bNeg1, true)
        } else {
            val aMin = allocBool()
            factors += Linear.reified(
                Lit.make(aMin, true), longArrayOf(1L), intArrayOf(dividend), LinearOp.EQ, Long.MIN_VALUE,
            )
            val overflow = allocBool()
            val aMinLit = Lit.make(aMin, true)
            val bNeg1Lit = Lit.make(bNeg1, true)
            val overLit = Lit.make(overflow, true)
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
        val eqOne = allocBool()
        factors += Linear.reified(Lit.make(eqOne, true), intArrayOf(1), intArrayOf(bEff), LinearOp.EQ, 1)
        factors += Clause(intArrayOf(Lit.negate(overflowLit), Lit.make(eqOne, true)))
        val eqDivisor = allocBool()
        factors += Linear.reified(
            Lit.make(eqDivisor, true), intArrayOf(1, -1), intArrayOf(bEff, divisor), LinearOp.EQ, 0,
        )
        factors += Clause(intArrayOf(overflowLit, Lit.make(eqDivisor, true)))
        val q = freshInt(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE))
        factors += DivMod(dividend, bEff, q, r, convention)
        remainderOnly[key] = r
        return DivModRelation(-1, r, factors)
    }

    private fun linkOutput(out: MutableList<Factor>, output: Int?, retainedOutput: Int) {
        if (output != null && output != retainedOutput) {
            out += Linear(intArrayOf(1, -1), intArrayOf(output, retainedOutput), LinearOp.EQ, 0)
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
