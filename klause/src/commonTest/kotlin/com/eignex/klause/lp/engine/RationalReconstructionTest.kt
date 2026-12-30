package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RationalReconstructionTest {

    @Test
    fun `reconstruction should recover a simple rational a float only approximates`() {
        val r = assertNotNullRational(reconstructRational(1.0 / 3.0))

        assertEquals(1L, r.numerator)
        assertEquals(3L, r.denominator)
    }

    @Test
    fun `reconstruction should decline a denominator past the bound`() {
        assertNull(reconstructRational(1.0 / 1_000_003.0, maxDenominator = 1_000L))
    }

    @Test
    fun `vector reconstruction should clear denominators to one integer scale`() {
        // 1/2, 1/3, 1 share denominator 6 -> 3, 2, 6.
        val v = assertNotNullVector(reconstructIntegerVector(doubleArrayOf(0.5, 1.0 / 3.0, 1.0)))

        assertEquals(listOf(3L, 2L, 6L), v.toList())
    }

    @Test
    fun `vector reconstruction should decline the whole vector on an unreconstructable entry`() {
        assertNull(reconstructIntegerVector(doubleArrayOf(0.5, kotlin.math.PI), maxDenominator = 1_000L))
    }

    @Test
    fun `unchanged coprime denominators should still obey the whole vector limit`() {
        val values = listOf(3, 5).map { BigFraction.of(BIG_ONE, bigIntOf(it)) }

        val result = reconstructExactVector(values, bigIntOf(10), ReconstructionMeter())

        assertNull(result)
    }

    @Test
    fun `vector reconstruction should recover a common denominator that leaves Long`() {
        val values = listOf(
            4_294_967_291L,
            4_294_967_279L,
        ).map { BigFraction.of(BIG_ONE, bigIntOf(it)) }

        val result = reconstructExactVector(values, BIG_ONE shl 80, ReconstructionMeter())

        assertEquals(values, result)
    }

    @Test
    fun `signed exact continued fractions should retain the last admissible convergent`() {
        for (sign in listOf(-1L, 1L)) {
            val value = BigFraction.of(bigIntOf(31L * sign), bigIntOf(100))
            val result = reconstructExactVector(listOf(value), bigIntOf(10), ReconstructionMeter())
            assertEquals(listOf(BigFraction.of(bigIntOf(sign), bigIntOf(3))), result)
        }
    }

    @Test
    fun `wide continued fractions should stop at the last admissible negative convergent`() {
        val scale = BIG_ONE shl 100
        val value = BigFraction.of(bigIntOf(-31) * scale, bigIntOf(100) * scale + BIG_ONE)

        val result = reconstructExactVector(listOf(value), bigIntOf(10), ReconstructionMeter())

        assertEquals(listOf(BigFraction.of(-1L, 3L)), result)
    }

    @Test
    fun `common denominator overflow should restart before declining the whole vector`() {
        val denominators = listOf(4_294_967_291L, 4_294_967_279L).map { bigIntOf(it) }
        val values = denominators.map { BigFraction.of(BIG_ONE, it) }
        val meter = ReconstructionMeter()

        val result = reconstructExactVector(values, bigIntOf(Long.MAX_VALUE), meter)

        assertNull(result)
        assertEquals(denominators[0] * denominators[1], assertNotNull(meter.vectorRejection).commonDenominator)
    }

    @Test
    fun `denominator decay should shrink strictly to the floor across large round jumps`() {
        val floor = BIG_ONE shl 24
        val initial = BIG_ONE shl 200
        val meter = ReconstructionMeter(ReconstructionLimits(maxBits = 256))
        var current = initial
        var round = 0

        while (current > floor) {
            val next = nextReconstructionRound(round)
            val decayed = decayReconstructionDenominator(current, next - round, meter, floor)
            assertTrue(decayed < current)
            assertTrue(decayed >= floor)
            current = decayed
            round = next
        }

        assertEquals(floor, current)
        assertEquals(floor, decayReconstructionDenominator(initial, Int.MAX_VALUE, meter, floor))
    }

    private fun assertNotNullRational(r: Rational?): Rational {
        assertTrue(r != null)
        return r
    }

    private fun assertNotNullVector(v: LongArray?): LongArray {
        assertTrue(v != null)
        return v
    }
}
