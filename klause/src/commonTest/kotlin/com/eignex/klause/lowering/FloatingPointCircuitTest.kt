package com.eignex.klause.lowering

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class FloatingPointCircuitTest {
    private val boolGates = object : BitVectorGates<Boolean> {
        override val zero: Boolean = false
        override val one: Boolean = true
        override fun not(value: Boolean): Boolean = !value
        override fun and(left: Boolean, right: Boolean): Boolean = left && right
        override fun or(left: Boolean, right: Boolean): Boolean = left || right
        override fun xor(left: Boolean, right: Boolean): Boolean = left != right
        override fun ite(condition: Boolean, yes: Boolean, no: Boolean): Boolean = if (condition) yes else no
    }
    private val bv = BitVectorCircuit(boolGates)
    private val fp = FloatingPointCircuit(bv, boolGates)

    private fun sampleValues(fmt: FloatingPointFormat): List<FloatingPointBits> {
        val list = ArrayList<FloatingPointBits>()
        list.add(FloatingPointMath.zero(fmt, false))
        list.add(FloatingPointMath.zero(fmt, true))
        list.add(FloatingPointMath.inf(fmt, false))
        list.add(FloatingPointMath.inf(fmt, true))
        list.add(FloatingPointMath.nan(fmt))
        list.add(FloatingPointBits(fmt, false, BIG_ZERO, BIG_ONE))
        list.add(FloatingPointBits(fmt, true, BIG_ZERO, BIG_ONE))
        list.add(FloatingPointBits(fmt, false, BIG_ZERO, fmt.maxStoredSig))
        list.add(FloatingPointBits(fmt, false, BIG_ONE, BIG_ZERO))
        list.add(FloatingPointBits(fmt, false, fmt.bias, BIG_ZERO))
        list.add(FloatingPointBits(fmt, true, fmt.bias, BIG_ZERO))
        list.add(FloatingPointBits(fmt, false, fmt.bias, BIG_ONE))
        list.add(FloatingPointBits(fmt, false, fmt.bias + BIG_ONE, fmt.maxStoredSig))
        list.add(FloatingPointMath.maxNormal(fmt, false))
        list.add(FloatingPointMath.maxNormal(fmt, true))
        return list.distinct()
    }

    private fun decode(fmt: FloatingPointFormat, bits: List<Boolean>): FloatingPointBits =
        FloatingPointBits.fromLsbBooleanList(fmt, bits)

    private fun intToLsbBits(value: BigInt, width: Int): List<Boolean> {
        val mod = BIG_ONE shl width
        var v = value % mod
        if (v < BIG_ZERO) v += mod
        return List(width) {
            val bit = (v % BIG_TWO) != BIG_ZERO
            v /= BIG_TWO
            bit
        }
    }

    private fun lsbBitsToUnsigned(bits: List<Boolean>): BigInt =
        bits.asReversed().fold(BIG_ZERO) { acc, b -> (acc shl 1) + if (b) BIG_ONE else BIG_ZERO }

    @Test
    fun `classification predicates abs neg and comparisons match exact math`() {
        val fmt = FloatingPointFormat(3, 4)
        val samples = sampleValues(fmt)
        for (a in samples) {
            val ab = a.toLsbBooleanList()
            val c = fp.classify(fmt.eb, fmt.sb, ab)
            assertEquals(a.isZero, c.isZero, "isZero $a")
            assertEquals(a.isSubnormal, c.isSubnormal, "isSubnormal $a")
            assertEquals(a.isNormal, c.isNormal, "isNormal $a")
            assertEquals(a.isInfinite, c.isInf, "isInf $a")
            assertEquals(a.isNaN, c.isNaN, "isNaN $a")
            assertEquals(a.isNegative, c.isNegative, "isNegative $a")
            assertEquals(a.isPositive, c.isPositive, "isPositive $a")
            assertEquals(FloatingPointMath.abs(a), decode(fmt, fp.abs(fmt.eb, fmt.sb, ab)))
            assertEquals(FloatingPointMath.neg(a), decode(fmt, fp.neg(fmt.eb, fmt.sb, ab)))
            for (b in samples) {
                val bb = b.toLsbBooleanList()
                assertEquals(FloatingPointMath.fpEq(a, b), fp.fpEq(fmt.eb, fmt.sb, ab, bb))
                assertEquals(FloatingPointMath.fpLt(a, b), fp.fpLt(fmt.eb, fmt.sb, ab, bb))
                assertEquals(FloatingPointMath.fpLeq(a, b), fp.fpLeq(fmt.eb, fmt.sb, ab, bb))
                assertEquals(FloatingPointMath.fpGt(a, b), fp.fpGt(fmt.eb, fmt.sb, ab, bb))
                assertEquals(FloatingPointMath.fpGeq(a, b), fp.fpGeq(fmt.eb, fmt.sb, ab, bb))
                assertEquals(
                    FloatingPointMath.fpMin(a, b, minPosNegZeroSign = true, minNegPosZeroSign = false),
                    decode(
                        fmt,
                        fp.fpExtreme(fmt.eb, fmt.sb, ab, bb, min = true, posNegZeroSign = true, negPosZeroSign = false),
                    ),
                )
                assertEquals(
                    FloatingPointMath.fpMax(a, b, maxPosNegZeroSign = false, maxNegPosZeroSign = true),
                    decode(
                        fmt,
                        fp.fpExtreme(
                            fmt.eb, fmt.sb, ab, bb, min = false, posNegZeroSign = false, negPosZeroSign = true,
                        ),
                    ),
                )
            }
        }
    }

    private fun representativeValues(fmt: FloatingPointFormat): List<FloatingPointBits> = listOf(
        FloatingPointMath.zero(fmt, false),
        FloatingPointMath.zero(fmt, true),
        FloatingPointMath.inf(fmt, false),
        FloatingPointMath.inf(fmt, true),
        FloatingPointMath.nan(fmt),
        FloatingPointBits(fmt, false, BIG_ZERO, BIG_ONE),
        FloatingPointBits(fmt, true, BIG_ZERO, fmt.maxStoredSig),
        FloatingPointBits(fmt, false, fmt.bias, BIG_ONE),
        FloatingPointMath.maxNormal(fmt, true),
    )

    @Test
    fun `add sub mul div match exact math across all rounding modes`() {
        val fmt = FloatingPointFormat(3, 4)
        val samples = representativeValues(fmt)
        for (rm in RoundingModeValue.entries) {
            val rmBits = fp.roundingModeConst(rm)
            for (a in samples) {
                val ab = a.toLsbBooleanList()
                for (b in samples) {
                    val bb = b.toLsbBooleanList()
                    assertEquals(
                        FloatingPointMath.fpAdd(rm, a, b),
                        decode(fmt, fp.add(fmt.eb, fmt.sb, rmBits, ab, bb)),
                        "add $rm $a $b",
                    )
                    assertEquals(
                        FloatingPointMath.fpSub(rm, a, b),
                        decode(fmt, fp.sub(fmt.eb, fmt.sb, rmBits, ab, bb)),
                        "sub $rm $a $b",
                    )
                    assertEquals(
                        FloatingPointMath.fpMul(rm, a, b),
                        decode(fmt, fp.mul(fmt.eb, fmt.sb, rmBits, ab, bb)),
                        "mul $rm $a $b",
                    )
                    assertEquals(
                        FloatingPointMath.fpDiv(rm, a, b),
                        decode(fmt, fp.div(fmt.eb, fmt.sb, rmBits, ab, bb)),
                        "div $rm $a $b",
                    )
                }
            }
        }
    }

    @Test
    fun `fma sqrt roundToIntegral and rem match exact math`() {
        val fmt = FloatingPointFormat(3, 4)
        val samples = representativeValues(fmt)
        for (rm in RoundingModeValue.entries) {
            val rmBits = fp.roundingModeConst(rm)
            for (a in samples) {
                val ab = a.toLsbBooleanList()
                assertEquals(
                    FloatingPointMath.fpSqrt(rm, a),
                    decode(fmt, fp.sqrt(fmt.eb, fmt.sb, rmBits, ab)),
                    "sqrt $rm $a",
                )
                assertEquals(
                    FloatingPointMath.fpRoundToIntegral(rm, a),
                    decode(fmt, fp.roundToIntegral(fmt.eb, fmt.sb, rmBits, ab)),
                    "roundToIntegral $rm $a",
                )
            }
        }
        val fmaSubset = listOf(
            FloatingPointMath.zero(fmt, false),
            FloatingPointMath.inf(fmt, false),
            FloatingPointMath.nan(fmt),
            FloatingPointBits(fmt, false, BIG_ZERO, BIG_ONE),
            FloatingPointBits(fmt, true, fmt.bias, BIG_ONE),
        )
        for (rm in listOf(RoundingModeValue.RNE, RoundingModeValue.RTN)) {
            val rmBits = fp.roundingModeConst(rm)
            for (a in fmaSubset) {
                for (b in fmaSubset) {
                    for (c in fmaSubset) {
                        assertEquals(
                            FloatingPointMath.fpFma(rm, a, b, c),
                            decode(
                                fmt,
                                fp.fma(
                                    fmt.eb,
                                    fmt.sb,
                                    rmBits,
                                    a.toLsbBooleanList(),
                                    b.toLsbBooleanList(),
                                    c.toLsbBooleanList(),
                                ),
                            ),
                            "fma $rm $a $b $c",
                        )
                    }
                }
            }
        }
        for (a in samples) {
            for (b in samples) {
                assertEquals(
                    FloatingPointMath.fpRem(a, b),
                    decode(fmt, fp.rem(fmt.eb, fmt.sb, a.toLsbBooleanList(), b.toLsbBooleanList())),
                    "rem $a $b",
                )
            }
        }
    }

    @Test
    fun `format and bitvector conversions match exact math`() {
        val small = FloatingPointFormat(3, 4)
        val half = FloatingPointFormat(5, 11)
        val smallSamples = sampleValues(small)
        val halfSamples = sampleValues(half)
        for (rm in RoundingModeValue.entries) {
            val rmBits = fp.roundingModeConst(rm)
            for (x in smallSamples) {
                assertEquals(
                    FloatingPointMath.fpToFp(half, rm, x),
                    decode(half, fp.fpToFp(small.eb, small.sb, half.eb, half.sb, rmBits, x.toLsbBooleanList())),
                )
                val (ubvBits, uInRange) = fp.fpToBv(small.eb, small.sb, 4, rmBits, x.toLsbBooleanList(), signed = false)
                val expectedU = FloatingPointMath.fpToUbv(rm, x, 4)
                if (expectedU == null) {
                    assertFalse(uInRange, "ubv out of range $rm $x")
                } else {
                    assertTrue(uInRange, "ubv in range $rm $x")
                    assertEquals(expectedU, lsbBitsToUnsigned(ubvBits), "ubv value $rm $x")
                }
                val (sbvBits, sInRange) = fp.fpToBv(small.eb, small.sb, 4, rmBits, x.toLsbBooleanList(), signed = true)
                val expectedS = FloatingPointMath.fpToSbv(rm, x, 4)
                if (expectedS == null) {
                    assertFalse(sInRange, "sbv out of range $rm $x")
                } else {
                    assertTrue(sInRange, "sbv in range $rm $x")
                    assertEquals(expectedS, lsbBitsToUnsigned(sbvBits), "sbv value $rm $x")
                }
            }
            for (x in halfSamples) {
                assertEquals(
                    FloatingPointMath.fpToFp(small, rm, x),
                    decode(small, fp.fpToFp(half.eb, half.sb, small.eb, small.sb, rmBits, x.toLsbBooleanList())),
                )
            }
            for (v in -8..7) {
                val word = intToLsbBits(bigIntOf(v), 4)
                assertEquals(
                    FloatingPointMath.bvToFp(small, rm, bigIntOf(v)),
                    decode(small, fp.bvToFp(small.eb, small.sb, rmBits, word, signed = true)),
                )
                val unsignedVal = bigIntOf(v and 0xF)
                assertEquals(
                    FloatingPointMath.bvToFp(small, rm, unsignedVal),
                    decode(small, fp.bvToFp(small.eb, small.sb, rmBits, word, signed = false)),
                )
            }
        }
    }

    @Test
    fun `wide exponent format avoids 32-bit shift truncation`() {
        val wide = FloatingPointFormat(33, 2)
        val tinySub = FloatingPointBits(wide, false, BIG_ZERO, BIG_ONE)
        assertEquals(BIG_ZERO, FloatingPointMath.fpToUbv(RoundingModeValue.RTZ, tinySub, 4))
        assertEquals(BIG_ONE, FloatingPointMath.fpToUbv(RoundingModeValue.RTP, tinySub, 4))
        assertEquals(
            FloatingPointMath.zero(wide, false),
            FloatingPointMath.fpRoundToIntegral(RoundingModeValue.RTZ, tinySub),
        )
        assertEquals(
            FloatingPointBits(wide, false, wide.bias, BIG_ZERO),
            FloatingPointMath.fpDiv(RoundingModeValue.RNE, tinySub, tinySub),
        )
        val fmt = FloatingPointFormat(3, 4)
        val threeQuarters = FloatingPointBits(fmt, false, fmt.bias - BIG_ONE, bigIntOf(4))
        val oneVal = FloatingPointBits(fmt, false, fmt.bias, BIG_ZERO)
        val negQuarter = FloatingPointBits(fmt, true, fmt.bias - BIG_TWO, BIG_ZERO)
        assertEquals(negQuarter, FloatingPointMath.fpRem(threeQuarters, oneVal))
        assertEquals(
            negQuarter,
            decode(fmt, fp.rem(fmt.eb, fmt.sb, threeQuarters.toLsbBooleanList(), oneVal.toLsbBooleanList())),
        )
    }
}
