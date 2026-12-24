package com.eignex.klause.arithmetic.difference

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RealDifferenceFragmentsTest {
    private fun openLower(n: Int) = DoubleArray(n) { Double.NEGATIVE_INFINITY }
    private fun openUpper(n: Int) = DoubleArray(n) { Double.POSITIVE_INFINITY }

    private fun frag(
        factors: List<Factor>,
        n: Int,
        lower: DoubleArray = openLower(n),
        upper: DoubleArray = openUpper(n),
        complete: Boolean = false,
    ) = realDifferenceFragmentOf(factors.toTypedArray(), n, lower, upper, complete = complete)

    private fun realDiff(
        a: Int,
        b: Int,
        op: LinearOp,
        bound: BigFraction,
        strict: Boolean = false,
        scale: BigFraction = BigFraction.ONE,
        activator: Int = Lit.NONE,
    ): Linear = Linear.exact(
        intArrayOf(Term.ofRealVar(a), Term.ofRealVar(b)),
        listOf(scale, scale.negated()),
        op,
        bound,
        strict = strict,
        reification = if (activator == Lit.NONE) Linear.Reification.NONE else Linear.Reification.EQUIVALENT,
        activatorLit = activator,
    )

    @Test
    fun `unconditional weak and strict rows should produce matching unguarded edges`() {
        val f = assertNotNull(
            frag(
                listOf(
                    realDiff(0, 1, LinearOp.LE, BigFraction.of(3L, 2L), strict = false),
                    realDiff(1, 0, LinearOp.LE, BigFraction.of(5L, 4L), strict = true),
                ),
                2,
                complete = true,
            ),
        )

        assertEquals(2, f.edges.size)
        val weak = f.edges.single { !it.strict }
        val strict = f.edges.single { it.strict }
        assertEquals(1, weak.source)
        assertEquals(0, weak.target)
        assertEquals(BigFraction.of(3L, 2L), weak.bound)
        assertEquals(RealDifferenceEdge.ALWAYS, weak.guard)
        assertEquals(0, strict.source)
        assertEquals(1, strict.target)
        assertEquals(BigFraction.of(5L, 4L), strict.bound)
        assertEquals(RealDifferenceEdge.ALWAYS, strict.guard)
    }

    @Test
    fun `scaled real difference coefficients should normalize to exact rational bounds`() {
        val factor = realDiff(
            0, 1, LinearOp.LE, BigFraction.ONE, strict = true, scale = BigFraction.ofLong(2L),
        )
        val f = assertNotNull(frag(listOf(factor), 2, complete = true))

        val edge = f.edges.single()
        assertEquals(1, edge.source)
        assertEquals(0, edge.target)
        assertEquals(BigFraction.of(1L, 2L), edge.bound)
        assertTrue(edge.strict)
    }

    @Test
    fun `reified weak and strict rows should emit exact complemented negated edges`() {
        val weakRow = realDiff(
            0, 1, LinearOp.LE, BigFraction.of(3L, 2L), strict = false, activator = Lit.make(4, true),
        )
        val strictRow = realDiff(
            0, 1, LinearOp.LE, BigFraction.of(1L, 3L), strict = true, activator = Lit.make(5, true),
        )
        val f = assertNotNull(frag(listOf(weakRow, strictRow), 2, complete = true))

        val weakNeg = f.edges.single { it.guard == Lit.make(4, false) }
        assertEquals(0, weakNeg.source)
        assertEquals(1, weakNeg.target)
        assertEquals(BigFraction.of(-3L, 2L), weakNeg.bound)
        assertTrue(weakNeg.strict)

        val strictNeg = f.edges.single { it.guard == Lit.make(5, false) }
        assertEquals(0, strictNeg.source)
        assertEquals(1, strictNeg.target)
        assertEquals(BigFraction.of(-1L, 3L), strictNeg.bound)
        assertFalse(strictNeg.strict)
    }

    @Test
    fun `reified equality and disequality should produce bidirectional edges and disequalities`() {
        val eqRow = realDiff(0, 1, LinearOp.EQ, BigFraction.ofLong(2L), activator = Lit.make(1, true))
        val neRow = realDiff(0, 1, LinearOp.NE, BigFraction.ofLong(5L), activator = Lit.make(2, true))
        val f = assertNotNull(frag(listOf(eqRow, neRow), 2, complete = true))

        assertEquals(2, f.edges.count { it.guard == Lit.make(1, true) })
        assertEquals(2, f.edges.count { it.guard == Lit.make(2, false) })
        val negEq = f.disequalities.single { it.guard == Lit.make(1, false) }
        assertEquals(1, negEq.source)
        assertEquals(0, negEq.target)
        assertEquals(BigFraction.ofLong(2L), negEq.bound)
        val posNe = f.disequalities.single { it.guard == Lit.make(2, true) }
        assertEquals(BigFraction.ofLong(5L), posNe.bound)
    }

    @Test
    fun `declared finite real bounds should become domain edges while open sides are omitted`() {
        val row = realDiff(0, 1, LinearOp.LE, BigFraction.ONE)
        val f = assertNotNull(
            frag(
                listOf(row),
                2,
                lower = doubleArrayOf(-2.5, Double.NEGATIVE_INFINITY),
                upper = doubleArrayOf(Double.POSITIVE_INFINITY, 3.25),
            ),
        )

        val domainEdges = f.edges.filter { it.domainBound }
        assertEquals(2, domainEdges.size)
        val loEdge = domainEdges.single { it.source == 0 && it.target == RealDifferenceFragment.ZERO }
        assertEquals(BigFraction.of(5L, 2L), loEdge.bound)
        val hiEdge = domainEdges.single { it.source == RealDifferenceFragment.ZERO && it.target == 1 }
        assertEquals(BigFraction.of(13L, 4L), hiEdge.bound)
    }

    @Test
    fun `contradictory declared bounds on an unmentioned real should enter the fragment`() {
        val row = realDiff(0, 1, LinearOp.LE, BigFraction.ONE)
        val f = assertNotNull(
            frag(
                listOf(row),
                3,
                lower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY, 5.0),
                upper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, 2.0),
                complete = true,
            ),
        )

        assertTrue(f.edges.any { it.source == 2 && it.target == RealDifferenceFragment.ZERO && it.domainBound })
        assertTrue(f.edges.any { it.source == RealDifferenceFragment.ZERO && it.target == 2 && it.domainBound })
    }

    @Test
    fun `non difference real rows should fail complete coverage while clauses do not`() {
        val nonDiff = Linear.exact(
            intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1)),
            listOf(BigFraction.ofLong(2L), BigFraction.ofLong(-3L)),
            LinearOp.LE,
            BigFraction.ONE,
        )
        val diff = realDiff(0, 1, LinearOp.LE, BigFraction.ONE)
        val clause = Clause(intArrayOf(Lit.make(0, true)))

        assertTrue(hasCompleteRealDifferenceCoverage(arrayOf(diff, clause)))
        assertFalse(hasCompleteRealDifferenceCoverage(arrayOf(nonDiff)))
        assertNull(frag(listOf(nonDiff, diff), 2, complete = true))
    }

    @Test
    fun `wide rational bounds should remain in the fragment while declining long scale`() {
        val huge = parseBigInt("1000000000000000000000000000000000000000000001")
        val row = realDiff(0, 1, LinearOp.LE, BigFraction.of(huge, BIG_ONE), strict = true)
        val f = assertNotNull(frag(listOf(row), 2, complete = true))

        assertNull(f.longScale())
        assertEquals(BigFraction.of(huge, BIG_ONE), f.edges.single().bound)
    }
}
