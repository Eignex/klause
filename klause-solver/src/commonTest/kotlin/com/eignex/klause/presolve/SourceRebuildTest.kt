package com.eignex.klause.presolve

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.theory.lift
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SourceRebuildTest {
    @Test
    fun `integer literal reconstruction should read restored literals before truncating their namespace`() {
        for (positive in listOf(false, true)) {
            val rebuild = SourceRebuilds.compose(listOf(
                SourceRebuilds(listOf(RebuildStep.AffineValue(1, 2, intArrayOf(0), longArrayOf(3), 1))),
                SourceRebuilds(listOf(RebuildStep.IntegerFromLiteral(0, Lit.make(2, positive))), sourceBoolVars = 1),
                SourceRebuilds(listOf(RebuildStep.CopyLiteral(2, Lit.make(3, true))), sourceBoolVars = 3),
            ))
            val sample = Sample(booleanArrayOf(true, false, false, true), longArrayOf(0, 0))
            val expected = if (positive) longArrayOf(1, 5) else longArrayOf(0, 2)

            val restored = assertNotNull(rebuild.asSampleLift())(sample)

            assertContentEquals(booleanArrayOf(true), restored.bools)
            assertContentEquals(expected, restored.ints)
            assertContentEquals(booleanArrayOf(true, false, false, true), sample.bools)
            assertContentEquals(longArrayOf(0, 0), sample.ints)
        }
    }

    @Test
    fun `integer literal reconstruction should preserve unrelated arbitrary precision values`() {
        val huge = bigIntOf(Long.MAX_VALUE) + BIG_ONE
        val sample = Sample(booleanArrayOf(true), longArrayOf(), exactInts = listOf(BIG_ZERO, huge))
        val rebuild = SourceRebuilds(
            listOf(RebuildStep.IntegerFromLiteral(0, Lit.make(0, true))), sourceBoolVars = 0,
        )

        val restored = assertNotNull(rebuild.asSampleLift())(sample)

        assertEquals(listOf(BIG_ONE, huge), restored.exactInts)
        assertEquals(0, restored.numBoolVars)
        assertEquals(listOf(BIG_ZERO, huge), sample.exactInts)
    }

    @Test
    fun `comparison reconstruction should read later recovered integers before earlier Boolean aliases`() {
        val passes = listOf(
            SourceRebuilds(listOf(RebuildStep.CopyLiteral(1, Lit.make(0, false)))),
            SourceRebuilds(listOf(RebuildStep.ComparisonValue(0, 0, LinearOp.EQ, 2))),
            SourceRebuilds(listOf(RebuildStep.AffineValue(0, 1, intArrayOf(1), longArrayOf(1), 1))),
        )
        val rebuild = SourceRebuilds.compose(passes)
        val sample = Sample(booleanArrayOf(false, true), longArrayOf(0, 1),
            doubleArrayOf(0.5), listOf(BigFraction.of(bigIntOf(1), bigIntOf(2))))

        val finite = assertNotNull(rebuild.asSampleLift())(sample)
        val open = rebuild.lift(OpenTheoryAssignment.Sampled(sample), 2, 2)

        assertContentEquals(booleanArrayOf(true, false), finite.bools)
        assertContentEquals(longArrayOf(2, 1), finite.ints)
        assertEquals(sample.exactReals, finite.exactReals)
        assertContentEquals(sample.reals, finite.reals)
        assertTrue(open.boolValue(0))
        assertFalse(open.boolValue(1))
        assertEquals("2", open.intValue(0))
        assertEquals("1/2", open.realValue(0))
    }

    @Test
    fun `comparison reconstruction should preserve exact coordinates beyond Long`() {
        val huge = bigIntOf(Long.MAX_VALUE) + BIG_ONE
        val exact = listOf(huge)
        val sample = Sample(booleanArrayOf(false, true, true, false), longArrayOf(), exactInts = exact)
        val rebuild = SourceRebuilds(LinearOp.entries.mapIndexed { index, op ->
            RebuildStep.ComparisonValue(index, 0, op, Long.MAX_VALUE)
        })

        val restored = assertNotNull(rebuild.asSampleLift())(sample)
        val open = rebuild.lift(OpenTheoryAssignment.Sampled(sample), 4, 1)

        assertContentEquals(booleanArrayOf(false, false, true, true), restored.bools)
        assertEquals(exact, restored.exactInts)
        assertEquals(huge.toString(), open.intValue(0))
        for (index in LinearOp.entries.indices) assertEquals(restored.boolValue(index), open.boolValue(index))
        assertTrue(rebuild.touchesInts)
    }

    private fun bools(vararg values: Boolean) = booleanArrayOf(*values)

    private fun quotient(divisor: Long, roundDown: Boolean, clamp: Long? = null): SourceRebuilds {
        val division = if (roundDown) RebuildStep.Division.FLOOR else RebuildStep.Division.CEIL
        val step = RebuildStep.AffineValue(0, 3, intArrayOf(1), longArrayOf(-1), divisor, division, clamp)
        return SourceRebuilds(listOf(step))
    }

    @Test
    fun `a quotient rounded down should take the floor of a negative fraction`() {
        val ints = longArrayOf(0, 6)

        quotient(divisor = 2, roundDown = true).rebuildInto(BooleanArray(0), ints)

        assertEquals(-2L, ints[0], "(3 - 6) / 2 = -1.5, and truncation would give -1")
    }

    @Test
    fun `a quotient rounded up should take the ceiling of a positive fraction`() {
        val ints = longArrayOf(0, 6)

        quotient(divisor = -2, roundDown = false).rebuildInto(BooleanArray(0), ints)

        assertEquals(2L, ints[0], "(3 - 6) / -2 = 1.5")
    }

    @Test
    fun `a quotient should be held inside its clamp`() {
        val ints = longArrayOf(0, 6)

        quotient(divisor = 2, roundDown = true, clamp = -5).rebuildInto(BooleanArray(0), ints)

        assertEquals(-5L, ints[0])
    }

    @Test
    fun `a quotient should clamp a numerator that exceeds Long`() {
        val ints = longArrayOf(0, Long.MIN_VALUE)

        quotient(divisor = 1, roundDown = true, clamp = 5).rebuildInto(BooleanArray(0), ints)

        assertEquals(5L, ints[0])
    }

    @Test
    fun `sample reconstruction should retain a quotient outside Long`() {
        val sample = Sample(booleanArrayOf(), longArrayOf(0, Long.MIN_VALUE))
        val lift = assertNotNull(quotient(divisor = 1, roundDown = true).asSampleLift())

        val restored = lift(sample)

        assertEquals(bigIntOf(Long.MAX_VALUE) + bigIntOf(4), restored.exactIntValue(0))
    }

    @Test
    fun `sample reconstruction should retain an affine value outside Long`() {
        val sample = Sample(booleanArrayOf(), longArrayOf(0, Long.MAX_VALUE))
        val rebuild = SourceRebuilds(listOf(RebuildStep.AffineValue(0, 1, intArrayOf(1), longArrayOf(1), 1)))

        val restored = assertNotNull(rebuild.asSampleLift())(sample)

        assertEquals(bigIntOf(Long.MAX_VALUE) + BIG_ONE, restored.exactIntValue(0))
    }

    @Test
    fun `a quotient should round the same way at arbitrary precision`() {
        val ints = arrayOf(BIG_ZERO, bigIntOf(6))

        quotient(divisor = 2, roundDown = true).rebuildInto(BooleanArray(0), ints)

        assertEquals(bigIntOf(-2), ints[0])
    }

    @Test
    fun `a copy from a negative literal should take the opposite value`() {
        val rebuild = SourceRebuilds(listOf(RebuildStep.CopyLiteral(variable = 0, source = neg(1))))
        val values = bools(true, true)

        rebuild.rebuildInto(values)

        assertFalse(values[0])
    }

    @Test
    fun `an eliminated variable should take the polarity that satisfies an unsatisfied clause`() {
        val rebuild = SourceRebuilds(
            listOf(RebuildStep.SatisfyClauses(variable = 0, clauses = listOf(intArrayOf(pos(0), pos(1))))),
        )
        val values = bools(false, false)

        rebuild.rebuildInto(values)

        assertTrue(values[0])
    }

    @Test
    fun `a blocked clause should be repaired only when it is unsatisfied`() {
        val rebuild = SourceRebuilds(
            listOf(RebuildStep.RepairClause(clause = intArrayOf(pos(0), pos(1)), literal = pos(0))),
        )
        val falsified = bools(false, false)
        val satisfied = bools(false, true)

        rebuild.rebuildInto(falsified)
        rebuild.rebuildInto(satisfied)

        assertTrue(falsified[0])
        assertFalse(satisfied[0])
    }

    @Test
    fun `composition should recover the later elimination first`() {
        // x1 was eliminated by the later pass, so it must be recovered before x0 reads it.
        val first = SourceRebuilds(listOf(RebuildStep.CopyLiteral(variable = 0, source = pos(1))))
        val second = SourceRebuilds(listOf(RebuildStep.CopyLiteral(variable = 1, source = pos(2))))
        val values = bools(false, false, true)

        SourceRebuilds.compose(listOf(first, second)).rebuildInto(values)

        assertTrue(values[1])
        assertTrue(values[0])
    }

    private fun affine(variable: Int, const: Long, vars: IntArray, coeffs: LongArray, divisor: Long = 1) =
        RebuildStep.AffineValue(variable, const, vars, coeffs, divisor)

    @Test
    fun `a residue pivot should divide by its pivot coefficient`() {
        val rebuild = SourceRebuilds(listOf(affine(0, 2L, intArrayOf(1), longArrayOf(3L), divisor = 5L)))
        val ints = longArrayOf(0L, 1L)

        rebuild.rebuildInto(booleanArrayOf(), ints)

        assertEquals(1L, ints[0])
    }

    @Test
    fun `the wide evaluator should carry a value past the Long range`() {
        val huge = BIG_ONE shl 70
        val rebuild = SourceRebuilds(listOf(affine(0, 0L, intArrayOf(1), longArrayOf(3L))))
        val ints = arrayOf(BIG_ZERO, huge)

        rebuild.rebuildInto(booleanArrayOf(), ints)

        assertEquals(huge * bigIntOf(3L), ints[0])
    }

    @Test
    fun `boolean and integer steps should recover in one order`() {
        val rebuild = SourceRebuilds(
            listOf(
                affine(0, 1L, intArrayOf(1), longArrayOf(1L)),
                RebuildStep.CopyLiteral(variable = 0, source = pos(1)),
            ),
        )
        val bools = bools(false, true)
        val ints = longArrayOf(0L, 9L)

        rebuild.rebuildInto(bools, ints)

        assertEquals(10L, ints[0])
        assertTrue(bools[0])
        assertTrue(rebuild.touchesInts)
    }

    @Test
    fun `affine reconstruction should retain exact cancellation beyond Long intermediates`() {
        val rebuild = SourceRebuilds(
            listOf(
                RebuildStep.AffineValue(0, -Long.MAX_VALUE, intArrayOf(1), longArrayOf(2), 1),
            ),
        )
        val ints = longArrayOf(0, Long.MAX_VALUE)

        rebuild.rebuildInto(BooleanArray(0), ints)

        assertEquals(Long.MAX_VALUE, ints[0])
    }

    @Test
    fun `affine reconstruction should reject nonintegral reduced values`() {
        val rebuild = SourceRebuilds(
            listOf(
                RebuildStep.AffineValue(0, 0, intArrayOf(1), longArrayOf(1), 2),
            ),
        )

        assertFailsWith<IllegalArgumentException> { rebuild.rebuildInto(BooleanArray(0), longArrayOf(0, 3)) }
    }

    @Test
    fun `sample lift should recover discrete coordinates on a discrete only leaf after real elimination`() {
        val rebuild = SourceRebuilds(
            listOf(
                RebuildStep.AffineValue(0, 2L, intArrayOf(1), longArrayOf(3L), 1L),
                RebuildStep.RealAffineValue(
                    variable = 0,
                    constTerm = 1.0,
                    termRefs = intArrayOf(Term.ofIntVar(0), Term.ofRealVar(1)),
                    termCoeffs = doubleArrayOf(2.0, -1.0),
                    divisor = 1.0,
                ),
            ),
        )
        val lift = assertNotNull(rebuild.asSampleLift())
        val discreteLeaf = Sample(booleanArrayOf(), longArrayOf(0L, 4L))
        val fullWitness = Sample(booleanArrayOf(), longArrayOf(0L, 4L), doubleArrayOf(0.0, 5.0))

        val liftedLeaf = lift(discreteLeaf)
        val liftedFull = lift(fullWitness)

        assertContentEquals(longArrayOf(14L, 4L), liftedLeaf.ints)
        assertEquals(0, liftedLeaf.numRealVars)
        assertContentEquals(longArrayOf(14L, 4L), liftedFull.ints)
        assertContentEquals(doubleArrayOf(24.0, 5.0), liftedFull.reals)
    }

    @Test
    fun `direction lift should clear integer denominators from quotient elimination`() {
        val rebuild = SourceRebuilds(
            listOf(
                RebuildStep.AffineValue(
                    1, 2L, intArrayOf(0), longArrayOf(-3L), 7L, RebuildStep.Division.CEIL, clamp = 0L,
                ),
            ),
        )

        val (reals, ints) = assertNotNull(
            rebuild.liftDirection(
                realDirection = emptyList(),
                intDirection = listOf(BigFraction.MINUS_ONE, BigFraction.ZERO),
                numSourceReals = 0,
                numSourceInts = 2,
            ),
        )

        assertEquals(emptyList(), reals)
        assertEquals(listOf(BigFraction.ofLong(-7L), BigFraction.ofLong(3L)), ints)
    }

    @Test
    fun `direction lift should scale real and integer steps by the least common integer denominator`() {
        val rebuild = SourceRebuilds(
            listOf(
                RebuildStep.AffineValue(1, 0L, intArrayOf(0), longArrayOf(3L), divisor = 4L),
                RebuildStep.AffineValue(2, 0L, intArrayOf(0), longArrayOf(5L), 6L, RebuildStep.Division.CEIL),
            ),
        )

        val (reals, ints) = assertNotNull(
            rebuild.liftDirection(
                realDirection = listOf(BigFraction.of(1L, 2L)),
                intDirection = listOf(BigFraction.ONE, BigFraction.ZERO, BigFraction.ZERO),
                numSourceReals = 1,
                numSourceInts = 3,
            ),
        )

        assertEquals(listOf(BigFraction.ofLong(6L)), reals)
        assertEquals(listOf(BigFraction.ofLong(12L), BigFraction.ofLong(9L), BigFraction.ofLong(10L)), ints)
    }

    @Test
    fun `composed rebuilds keep stage independence and recover mixed discrete and real steps`() {
        val vars = intArrayOf(1)
        val coeffs = longArrayOf(2L)
        val stage1 = SourceRebuilds(listOf(RebuildStep.AffineValue(0, 1L, vars, coeffs, 1L)))
        vars[0] = 99
        coeffs[0] = 99L
        val stage2 = SourceRebuilds(
            listOf(
                RebuildStep.RealAffineValue(
                    variable = 0,
                    constTerm = 3.0,
                    termRefs = intArrayOf(Term.ofIntVar(0), Term.ofRealVar(1)),
                    termCoeffs = doubleArrayOf(1.0, -1.0),
                    divisor = 2.0,
                ),
            ),
            sourceBoolVars = 1,
            sourceRealVars = 2,
        )
        val composed = SourceRebuilds.compose(listOf(stage2, stage1))
        val lifted = assertNotNull(composed.asSampleLift())(
            Sample(
                bools = booleanArrayOf(true, false),
                ints = longArrayOf(0L, 4L),
                reals = doubleArrayOf(0.0, 2.0, 5.0),
                exactReals = listOf(BigFraction.ZERO, BigFraction.ofLong(2L), BigFraction.ofLong(5L)),
            ),
        )

        assertContentEquals(booleanArrayOf(true), lifted.bools)
        assertContentEquals(longArrayOf(9L, 4L), lifted.ints)
        assertContentEquals(doubleArrayOf(5.0, 2.0), lifted.reals)
        assertEquals(listOf(BigFraction.ofLong(5L), BigFraction.ofLong(2L)), lifted.exactReals)
    }
}
