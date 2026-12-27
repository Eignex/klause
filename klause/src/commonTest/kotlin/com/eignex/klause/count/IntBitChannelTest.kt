package com.eignex.klause.count

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intColumns
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class IntBitChannelTest {

    @Test
    fun `integer channels scopes and hashes should preserve source metadata`() {
        val base = Problem(
            1, 1, arrayOf(IntDomain(0, 1)), arrayOf(Clause(intArrayOf(Lit.make(0, true)))),
            impliedFactorMask = booleanArrayOf(true), hasSymmetryBreaking = true,
            numRealVars = 2, realLower = doubleArrayOf(2.0, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(3.0, Double.POSITIVE_INFINITY),
            settings = ProblemSettings(largeSpanThreshold = 100),
        ).bake()

        val channelled = IntBitChannel.channel(base, intArrayOf(0)).problem
        val hashed = channelled.withHashes(XorHashFamily(intArrayOf(1), 0L).draw(1))

        val conditioned = base.countingScope(Assumptions(ints = mapOf(0 to 1L)))

        for (problem in listOf(channelled, hashed, conditioned)) {
            assertEquals(2, problem.numRealVars)
            assertContentEquals(base.realLower, problem.realLower)
            assertContentEquals(base.realUpper, problem.realUpper)
            assertEquals(base.settings, problem.settings)
            assertTrue(problem.hasSymmetryBreaking)
            assertContentEquals(BooleanArray(problem.numFactors) { it == 0 }, problem.impliedFactorMask)
        }
    }

    private fun ints(domains: List<IntDomain>) = intColumns(*domains.toTypedArray()).bake()

    @Test
    fun `channelling should keep invented base sides open and close the appended bits`() {
        val open = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 7)),
            factors = arrayOf<Factor>(),
            openIntHi = booleanArrayOf(true),
        ).bake()

        val channelled = IntBitChannel.channel(open, intArrayOf(0)).problem

        assertTrue(channelled.intBounds.isOpenUpper(0))
        assertEquals(4, channelled.numIntVars)
        for (v in 1 until channelled.numIntVars) {
            assertTrue(channelled.intBounds.hasUpper(v), "column $v")
            assertTrue(channelled.intBounds.hasLower(v), "column $v")
        }
    }

    @Test
    fun `column spanning more than the Long range should be rejected`() {
        val clamp = 1L shl 62
        val base = ints(listOf(IntDomain(-clamp, clamp)))

        assertFailsWith<IllegalArgumentException> { IntBitChannel.channel(base, intArrayOf(0)) }
    }

    @Test
    fun `non power of two domain should prune out of range bit patterns`() {
        // 6 values over width-3 bits: patterns 6 and 7 land outside [0,5] and must be infeasible.
        val base = ints(listOf(IntDomain(0, 5)))
        val ch = IntBitChannel.channel(base, intArrayOf(0))
        assertEquals(3, ch.bitsPerVar[0].size)

        val values = BacktrackSolver(ch.problem).enumerate(BacktrackParams(randomSeed = 0L)).map { it.ints[0] }.toList()
        assertEquals((0L..5L).toList().sorted(), values.sorted())
        assertEquals(6, values.size)
    }

    @Test
    fun `channel with no requested vars should return the base problem unchanged`() {
        val base = ints(listOf(IntDomain(0, 3)))
        val ch = IntBitChannel.channel(base, intArrayOf())
        assertEquals(base, ch.problem)
        assertTrue(ch.bitsPerVar.isEmpty())
    }

    @Test
    fun `sparse domain separated by more than 31 bits should channel by present values`() {
        val clamp = 1L shl 62
        val cases = listOf(
            longArrayOf(0L, 4_294_967_296L) to 1,
            longArrayOf(-clamp, 0L, clamp) to 2,
        )
        for ((survivors, expectedBits) in cases) {
            val base = ints(listOf(intDomainFromSurvivors(survivors)))

            val ch = IntBitChannel.channel(base, intArrayOf(0))

            assertEquals(expectedBits, ch.bitsPerVar[0].size)
            val values = BacktrackSolver(ch.problem).enumerate(BacktrackParams(randomSeed = 0L))
                .map { it.ints[0] }
                .toList()
                .sorted()
            assertEquals(survivors.toList(), values)
        }
    }
}
