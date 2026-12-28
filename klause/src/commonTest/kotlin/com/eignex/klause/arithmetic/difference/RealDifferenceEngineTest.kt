package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RealDifferenceEngineTest {
    private fun engineOf(edges: List<RealDifferenceEdge>): Pair<RealDifferenceFragment, RealDifferenceEngine> {
        val fragment = RealDifferenceFragment(edges)
        val scale = fragment.longScale()
        val engine = assertNotNull(RealDifferenceEngine.create(fragment, scale, ExecutionControl.Never))
        return fragment to engine
    }

    @Test
    fun `incremental engine should detect zero weight strict cycle and allow weak zero cycle`() {
        for (strict in listOf(false, true)) {
            val edges = listOf(
                RealDifferenceEdge(0, 1, BigFraction.ofLong(2L), strict = false),
                RealDifferenceEdge(1, 2, BigFraction.ofLong(-5L), strict = false),
                RealDifferenceEdge(2, 0, BigFraction.ofLong(3L), strict = strict),
            )
            val (_, engine) = engineOf(edges)
            assertIs<RealActivationResult.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
            assertIs<RealActivationResult.Consistent>(engine.activateEdge(1, 0, ExecutionControl.Never))

            val last = engine.activateEdge(2, 1, ExecutionControl.Never)

            if (strict) {
                val conflict = assertIs<RealActivationResult.Conflict>(last)
                assertEquals(setOf(0, 1, 2), conflict.cycleEdges.toSet())
            } else {
                assertIs<RealActivationResult.Consistent>(last)
            }
        }
    }

    @Test
    fun `witness delta extraction should strictly satisfy tight strict fractional chains`() {
        val zero = RealDifferenceFragment.ZERO
        // 0 < x0 < x1 < x2 < 1/3
        val edges = listOf(
            RealDifferenceEdge(0, zero, BigFraction.ZERO, strict = true),
            RealDifferenceEdge(1, 0, BigFraction.ZERO, strict = true),
            RealDifferenceEdge(2, 1, BigFraction.ZERO, strict = true),
            RealDifferenceEdge(zero, 2, BigFraction.of(1L, 3L), strict = true),
        )
        val (fragment, engine) = engineOf(edges)
        for (i in edges.indices) {
            assertIs<RealActivationResult.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }

        val witness = assertNotNull(engine.extractWitness(fragment.zeroNode, ExecutionControl.Never))

        val x0 = witness[fragment.nodeOf(0)]
        val x1 = witness[fragment.nodeOf(1)]
        val x2 = witness[fragment.nodeOf(2)]
        assertTrue(x0 > BigFraction.ZERO)
        assertTrue(x0 < x1)
        assertTrue(x1 < x2)
        assertTrue(x2 < BigFraction.of(1L, 3L))
    }

    @Test
    fun `wide rational constraints should detect strict cycles and produce exact witnesses`() {
        val bigNum = parseBigInt("99999999999999999999999999999999999999")
        val bigDen = parseBigInt("100000000000000000000000000000000000000")
        val bound = BigFraction.of(bigNum, bigDen)
        val zero = RealDifferenceFragment.ZERO
        val edges = listOf(
            RealDifferenceEdge(0, zero, bound.negated(), strict = true),
            RealDifferenceEdge(zero, 0, BigFraction.ONE, strict = true),
            RealDifferenceEdge(zero, 0, bound, strict = false),
        )
        val (fragment, engine) = engineOf(edges)
        assertNull(fragment.longScale())
        assertIs<RealActivationResult.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
        assertIs<RealActivationResult.Consistent>(engine.activateEdge(1, 0, ExecutionControl.Never))

        val witness = assertNotNull(engine.extractWitness(fragment.zeroNode, ExecutionControl.Never))
        val x0 = witness[fragment.nodeOf(0)]
        assertTrue(x0 > bound)
        assertTrue(x0 < BigFraction.ONE)

        val conflict = assertIs<RealActivationResult.Conflict>(engine.activateEdge(2, 1, ExecutionControl.Never))
        assertEquals(setOf(0, 2), conflict.cycleEdges.toSet())
    }

    @Test
    fun `backtracking should deactivate deeper edges and preserve feasible potentials`() {
        val zero = RealDifferenceFragment.ZERO
        val edges = listOf(
            RealDifferenceEdge(zero, 0, BigFraction.ofLong(5L), strict = false),
            RealDifferenceEdge(0, zero, BigFraction.ofLong(-10L), strict = false),
            RealDifferenceEdge(0, zero, BigFraction.ofLong(-2L), strict = true),
        )
        val (fragment, engine) = engineOf(edges)
        assertIs<RealActivationResult.Consistent>(engine.activateEdge(0, 1, ExecutionControl.Never))
        assertIs<RealActivationResult.Conflict>(engine.activateEdge(1, 2, ExecutionControl.Never))
        engine.retractTo(0)

        assertIs<RealActivationResult.Consistent>(engine.activateEdge(1, 1, ExecutionControl.Never))
        assertIs<RealActivationResult.Consistent>(engine.activateEdge(2, 1, ExecutionControl.Never))
        val witness = assertNotNull(engine.extractWitness(fragment.zeroNode, ExecutionControl.Never))
        assertTrue(witness[fragment.nodeOf(0)] >= BigFraction.ofLong(10L))
    }

    @Test
    fun `potentials drifting beyond the long range should continue exactly`() {
        val bound = Long.MAX_VALUE / 32
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ofLong(-bound)),
            RealDifferenceEdge(1, 0, BigFraction.ofLong(-bound)),
        )
        val (fragment, engine) = engineOf(edges)
        assertNotNull(fragment.longScale())
        repeat(101) { step ->
            engine.retractTo(0)
            assertIs<RealActivationResult.Consistent>(engine.activateEdge(step % 2, 1, ExecutionControl.Never))
        }

        val witness = assertNotNull(engine.extractWitness(fragment.zeroNode, ExecutionControl.Never))

        val x0 = witness[fragment.nodeOf(0)]
        val x1 = witness[fragment.nodeOf(1)]
        assertTrue(x0 < BigFraction.ofLong(Long.MIN_VALUE))
        assertTrue(x1 - x0 <= BigFraction.ofLong(-bound))
        assertIs<RealActivationResult.Conflict>(engine.activateEdge(1, 2, ExecutionControl.Never))
    }

    @Test
    fun `zero reduced path should detect entailed equality and leave loose pairs open`() {
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ofLong(3L), strict = false),
            RealDifferenceEdge(1, 2, BigFraction.ofLong(4L), strict = false),
            RealDifferenceEdge(2, 0, BigFraction.ofLong(-7L), strict = false),
        )
        val (fragment, engine) = engineOf(edges)
        val n0 = fragment.nodeOf(0)
        val n2 = fragment.nodeOf(2)
        assertIs<RealActivationResult.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
        assertIs<RealActivationResult.Consistent>(engine.activateEdge(1, 0, ExecutionControl.Never))
        assertNull(engine.zeroReducedPath(n2, n0, ExecutionControl.Never))

        assertIs<RealActivationResult.Consistent>(engine.activateEdge(2, 0, ExecutionControl.Never))
        assertTrue(engine.potentialEquals(n0, n2, BigFraction.ofLong(7L), 7L))
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertTrue(engine.sameZeroReducedScc(n0, n2))
        assertEquals(setOf(0, 1), assertNotNull(engine.zeroReducedPath(n0, n2, ExecutionControl.Never)).toSet())
        assertEquals(setOf(2), assertNotNull(engine.zeroReducedPath(n2, n0, ExecutionControl.Never)).toSet())
    }

    @Test
    fun `zero reduced scc should separate one-way paths and invalidate on retract`() {
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ZERO, strict = false),
            RealDifferenceEdge(1, 2, BigFraction.ZERO, strict = false),
            RealDifferenceEdge(2, 0, BigFraction.ZERO, strict = false),
        )
        val (fragment, engine) = engineOf(edges)
        val n0 = fragment.nodeOf(0)
        val n1 = fragment.nodeOf(1)
        val n2 = fragment.nodeOf(2)
        assertIs<RealActivationResult.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
        assertIs<RealActivationResult.Consistent>(engine.activateEdge(1, 1, ExecutionControl.Never))
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertFalse(engine.sameZeroReducedScc(n0, n2))

        assertIs<RealActivationResult.Consistent>(engine.activateEdge(2, 2, ExecutionControl.Never))
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertTrue(engine.sameZeroReducedScc(n0, n1))
        assertTrue(engine.sameZeroReducedScc(n0, n2))

        engine.retractTo(1)
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertFalse(engine.sameZeroReducedScc(n0, n2))
    }

    @Test
    fun `work budget cancellation should abandon activation without corrupting state`() {
        val edges = List(20) { i ->
            RealDifferenceEdge(i, (i + 1) % 20, BigFraction.ofLong(-1L), strict = false)
        }
        val (_, engine) = engineOf(edges)
        for (i in 0 until 19) {
            assertIs<RealActivationResult.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 5L }, WorkMeter { work += it })

        val abandoned = engine.activateEdge(19, 1, stop)

        assertEquals(RealActivationResult.Abandoned, abandoned)
        assertTrue(work >= 5L)
        assertIs<RealActivationResult.Conflict>(engine.activateEdge(19, 1, ExecutionControl.Never))
    }

    @Test
    fun `witness extraction with active disequalities should perturb across sccs while preserving tight bounds`() {
        val zero = RealDifferenceFragment.ZERO
        // x0 <= 0, x1 <= 0, x1 - x0 <= 1, x2 - x0 < 0, with x0 - x1 != 0 and x1 - x0 != 1/2.
        val edges = listOf(
            RealDifferenceEdge(zero, 0, BigFraction.ZERO, strict = false),
            RealDifferenceEdge(zero, 1, BigFraction.ZERO, strict = false),
            RealDifferenceEdge(0, 1, BigFraction.ONE, strict = false),
            RealDifferenceEdge(0, 2, BigFraction.ZERO, strict = true),
        )
        val disequalities = listOf(
            RealDifferenceDisequality(1, 0, BigFraction.ZERO),
            RealDifferenceDisequality(0, 1, BigFraction.of(1L, 2L)),
        )
        val fragment = RealDifferenceFragment(edges, disequalities)
        val engine = assertNotNull(RealDifferenceEngine.create(fragment, fragment.longScale(), ExecutionControl.Never))
        for (i in edges.indices) {
            assertIs<RealActivationResult.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }
        val activeDiseq = IntArrayList().apply {
            add(0)
            add(1)
        }
        val diseqSource = IntArray(disequalities.size) { fragment.nodeOf(disequalities[it].source) }
        val diseqTarget = IntArray(disequalities.size) { fragment.nodeOf(disequalities[it].target) }

        val witness = assertNotNull(
            engine.extractWitness(
                fragment.zeroNode, activeDiseq, diseqSource, diseqTarget, disequalities, ExecutionControl.Never,
            ),
        )

        val x0 = witness[fragment.nodeOf(0)]
        val x1 = witness[fragment.nodeOf(1)]
        val x2 = witness[fragment.nodeOf(2)]
        assertTrue(x0 <= BigFraction.ZERO)
        assertTrue(x1 <= BigFraction.ZERO)
        assertTrue(x1 - x0 <= BigFraction.ONE)
        assertTrue(x2 < x0)
        assertTrue(x0 != x1)
        assertTrue(x1 - x0 != BigFraction.of(1L, 2L))
    }
}
