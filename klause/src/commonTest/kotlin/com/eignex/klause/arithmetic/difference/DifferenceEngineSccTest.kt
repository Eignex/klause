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

class DifferenceEngineSccTest {
    @Test
    fun `slack edges and pure source fanout do not inflate scc rebuild work`() {
        fun measureRebuildWork(extraCount: Int): Long {
            val edges = buildList {
                add(RealDifferenceEdge(0, 1, BigFraction.ZERO))
                add(RealDifferenceEdge(1, 2, BigFraction.ZERO))
                add(RealDifferenceEdge(2, 0, BigFraction.ZERO))
                for (i in 0 until extraCount) {
                    add(RealDifferenceEdge(0, 1, BigFraction.ofLong(10L + i)))
                    add(RealDifferenceEdge(10 + i, 0, BigFraction.ZERO))
                }
            }
            val (fragment, engine) = differenceEngineOf(
                edges,
                listOf(RealDifferenceDisequality(0, 1, BigFraction.ofLong(100L))),
            )
            for (i in edges.indices) {
                assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
            }
            var work = 0L
            val metered = ExecutionControl(accounting = WorkMeter { work += it })
            assertTrue(engine.ensureZeroReducedScc(metered))
            val n0 = fragment.nodeOf(0)
            val n1 = fragment.nodeOf(1)
            val n2 = fragment.nodeOf(2)
            assertTrue(engine.sameZeroReducedScc(n0, n1))
            assertTrue(engine.sameZeroReducedScc(n0, n2))
            assertFalse(engine.sameZeroReducedScc(n0, fragment.nodeOf(10)))
            return work
        }

        assertEquals(measureRebuildWork(extraCount = 4), measureRebuildWork(extraCount = 256))
    }

    @Test
    fun `potential shift updates tight edges entering and leaving settled nodes`() {
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ZERO),
            RealDifferenceEdge(1, 2, BigFraction.ZERO),
            RealDifferenceEdge(2, 0, BigFraction.ZERO),
            RealDifferenceEdge(3, 1, BigFraction.ofLong(5L)),
            RealDifferenceEdge(4, 3, BigFraction.ZERO),
            RealDifferenceEdge(2, 3, BigFraction.ofLong(-5L)),
        )
        val (fragment, engine) = differenceEngineOf(edges)
        val n0 = fragment.nodeOf(0)
        val n1 = fragment.nodeOf(1)
        val n2 = fragment.nodeOf(2)
        val n3 = fragment.nodeOf(3)
        val n4 = fragment.nodeOf(4)
        for (i in 0..4) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertTrue(engine.sameZeroReducedScc(n0, n1))
        assertTrue(engine.sameZeroReducedScc(n0, n2))
        assertFalse(engine.sameZeroReducedScc(n0, n3))
        assertNotNull(engine.zeroReducedPath(n4, n3, ExecutionControl.Never))

        // Shifting node 3 by -5 makes 4 -> 3 slack while making 3 -> 1 and 2 -> 3 tight.
        assertEquals(DifferenceActivation.Consistent.Tight, engine.activateEdge(5, 1, ExecutionControl.Never))
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertTrue(engine.sameZeroReducedScc(n0, n3))
        assertFalse(engine.sameZeroReducedScc(n0, n4))
        assertNull(engine.zeroReducedPath(n4, n3, ExecutionControl.Never))
        assertNotNull(engine.zeroReducedPath(n3, n0, ExecutionControl.Never))

        // Retracting 2 -> 3 keeps potentials shifted: 3 -> 1 stays tight, 4 -> 3 stays slack, and 3 leaves the SCC.
        engine.retractTo(0)
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertTrue(engine.sameZeroReducedScc(n0, n2))
        assertFalse(engine.sameZeroReducedScc(n0, n3))
        assertNull(engine.zeroReducedPath(n4, n3, ExecutionControl.Never))
        assertNotNull(engine.zeroReducedPath(n3, n1, ExecutionControl.Never))
    }

    @Test
    fun `strict edges track tightness across shifts and produce valid disequality witnesses`() {
        val zero = RealDifferenceFragment.ZERO
        val edges = listOf(
            RealDifferenceEdge(zero, 0, BigFraction.ZERO, strict = false),
            RealDifferenceEdge(0, 1, BigFraction.ZERO, strict = true),
            RealDifferenceEdge(1, 2, BigFraction.ofLong(2L), strict = false),
            RealDifferenceEdge(2, 1, BigFraction.ofLong(-2L), strict = false),
            RealDifferenceEdge(0, 3, BigFraction.ZERO, strict = true),
        )
        val disequalities = listOf(
            RealDifferenceDisequality(0, 1, BigFraction.ZERO),
            RealDifferenceDisequality(1, 3, BigFraction.ZERO),
        )
        val (fragment, engine) = differenceEngineOf(edges, disequalities)
        for (i in edges.indices) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        val n0 = fragment.nodeOf(0)
        val n1 = fragment.nodeOf(1)
        val n2 = fragment.nodeOf(2)
        val n3 = fragment.nodeOf(3)
        assertTrue(engine.sameZeroReducedScc(n1, n2))
        assertFalse(engine.sameZeroReducedScc(n0, n1))
        assertFalse(engine.sameZeroReducedScc(n1, n3))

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
        assertTrue(witness[n0] <= BigFraction.ZERO)
        assertTrue(witness[n1] < witness[n0])
        assertEquals(BigFraction.ofLong(2L), witness[n2] - witness[n1])
        assertTrue(witness[n3] < witness[n0])
        assertTrue(witness[n1] != witness[n3])
    }

    @Test
    fun `retracting slack and inter-scc tight edges preserves cache while intra-scc retract rebuilds`() {
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ZERO),
            RealDifferenceEdge(1, 0, BigFraction.ZERO),
            RealDifferenceEdge(2, 3, BigFraction.ZERO),
            RealDifferenceEdge(3, 2, BigFraction.ZERO),
            RealDifferenceEdge(0, 2, BigFraction.ZERO),
            RealDifferenceEdge(2, 0, BigFraction.ofLong(4L)),
        )
        val (fragment, engine) = differenceEngineOf(edges)
        val n0 = fragment.nodeOf(0)
        val n1 = fragment.nodeOf(1)
        val n2 = fragment.nodeOf(2)
        val n3 = fragment.nodeOf(3)
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(2, 0, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(3, 0, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(1, 1, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(4, 2, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(5, 3, ExecutionControl.Never))
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))

        var work = 0L
        val metered = ExecutionControl(accounting = WorkMeter { work += it })

        // Retract slack edge at level 3.
        engine.retractTo(2)
        assertTrue(engine.ensureZeroReducedScc(metered))
        assertEquals(0L, work)
        assertTrue(engine.sameZeroReducedScc(n0, n1))
        assertTrue(engine.sameZeroReducedScc(n2, n3))
        assertFalse(engine.sameZeroReducedScc(n0, n2))

        // Retract inter-SCC tight edge 0 -> 2 at level 2.
        engine.retractTo(1)
        assertTrue(engine.ensureZeroReducedScc(metered))
        assertEquals(0L, work)
        assertTrue(engine.sameZeroReducedScc(n0, n1))
        assertTrue(engine.sameZeroReducedScc(n2, n3))

        // Retract intra-SCC tight edge 1 -> 0 at level 1.
        engine.retractTo(0)
        assertTrue(engine.ensureZeroReducedScc(metered))
        assertTrue(work > 0L)
        assertFalse(engine.sameZeroReducedScc(n0, n1))
        assertTrue(engine.sameZeroReducedScc(n2, n3))
    }

    @Test
    fun `emptying the core after a prior multi-node scc clears stale component ids`() {
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ZERO),
            RealDifferenceEdge(1, 2, BigFraction.ZERO),
            RealDifferenceEdge(2, 0, BigFraction.ZERO),
        )
        val (fragment, engine) = differenceEngineOf(edges)
        val n0 = fragment.nodeOf(0)
        val n1 = fragment.nodeOf(1)
        val n2 = fragment.nodeOf(2)
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(1, 1, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(2, 1, ExecutionControl.Never))
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertTrue(engine.sameZeroReducedScc(n0, n1))
        assertTrue(engine.sameZeroReducedScc(n0, n2))

        // Retracting level 1 leaves only 0 -> 1, so coreCount drops to 0.
        engine.retractTo(0)
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertFalse(engine.sameZeroReducedScc(n0, n1))
        assertFalse(engine.sameZeroReducedScc(n0, n2))
        for (node in listOf(n0, n1, n2)) {
            val scc = engine.zeroReducedSccOf(node)
            assertEquals(1, engine.zeroReducedSccEnd(scc) - engine.zeroReducedSccStart(scc))
            assertEquals(node, engine.zeroReducedSccNode(engine.zeroReducedSccStart(scc)))
        }
    }

    @Test
    fun `potential shift invalidates a paused scc walk and rebuilds updated components`() {
        val length = 64
        val edges = buildList {
            for (i in 0 until length) {
                add(RealDifferenceEdge(i, i + 1, BigFraction.ZERO))
            }
            add(RealDifferenceEdge(length, 0, BigFraction.ofLong(4L)))
            add(RealDifferenceEdge(length - 1, length, BigFraction.ofLong(-4L)))
        }
        val (fragment, engine) = differenceEngineOf(edges)
        for (i in 0..length) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }
        var work = 0L
        val pause = ExecutionControl(Cancellation { work >= 16L }, WorkMeter { work += it })
        assertFalse(engine.ensureZeroReducedScc(pause))

        // Shifting node `length` by -4 makes `length -> 0 (4)` tight, closing a cycle through `length - 1 -> length`.
        assertEquals(DifferenceActivation.Consistent.Tight, engine.activateEdge(length + 1, 1, ExecutionControl.Never))
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertTrue(engine.sameZeroReducedScc(fragment.nodeOf(0), fragment.nodeOf(length)))
    }

    @Test
    fun `interrupted shift fan-in maintenance respects work budget and recovers on next rebuild`() {
        val fanIn = 256
        val edges = buildList {
            for (i in 1..fanIn) {
                add(RealDifferenceEdge(i, 0, BigFraction.ZERO))
            }
            add(RealDifferenceEdge(fanIn + 1, 0, BigFraction.ofLong(-5L)))
        }
        val (fragment, engine) = differenceEngineOf(
            edges,
            listOf(RealDifferenceDisequality(1, 0, BigFraction.ofLong(10L))),
        )
        for (i in 0 until fanIn) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))

        // Shifting node 0 by -5 invalidates all 256 incoming tight edges; a short grant stops fan-in maintenance early.
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 32L }, WorkMeter { work += it })
        assertEquals(DifferenceActivation.Consistent.Tight, engine.activateEdge(fanIn, 1, stop))
        assertTrue(work in 32L until fanIn.toLong())

        // Resuming component rebuilds across short grants cleanly re-seeds and observes every incoming edge as slack.
        var calls = 0
        var done = false
        while (!done && calls < 32) {
            work = 0L
            val grant = ExecutionControl(Cancellation { work >= 32L }, WorkMeter { work += it })
            calls++
            done = engine.ensureZeroReducedScc(grant)
        }
        assertTrue(done)
        assertTrue(calls > 1)
        val n0 = fragment.nodeOf(0)
        assertNull(engine.zeroReducedPath(fragment.nodeOf(1), n0, ExecutionControl.Never))
        assertNull(engine.zeroReducedPath(fragment.nodeOf(fanIn), n0, ExecutionControl.Never))
        assertNotNull(engine.zeroReducedPath(fragment.nodeOf(fanIn + 1), n0, ExecutionControl.Never))
    }

    @Test
    fun `promoting to exact lane mid-solve preserves scc rebuilds and resumption`() {
        val length = 64
        val edges = buildList {
            for (i in 0 until length) {
                add(RealDifferenceEdge(i, i + 1, BigFraction.ZERO))
            }
            add(RealDifferenceEdge(length, 0, BigFraction.ZERO))
        }
        val fragment = RealDifferenceFragment(edges)
        val dynamicBounds = ArrayList<BigFraction>()
        val engine = assertNotNull(
            DifferenceEngine.create(
                fragment,
                fragment.longScale(),
                ExecutionControl.Never,
                exactEdgeBound = { idx ->
                    if (idx < edges.size) fragment.exactBound(idx) else dynamicBounds[idx - edges.size]
                },
            ),
        )
        for (i in edges.indices) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        val n0 = fragment.nodeOf(0)
        val nLast = fragment.nodeOf(length)
        assertTrue(engine.sameZeroReducedScc(n0, nLast))

        // Appending a bound outside scaled Long range promotes to ExactDifferenceLane.
        val wide = BigFraction.ofInteger(parseBigInt("100000000000000000000000000000000000000"))
        dynamicBounds.add(wide)
        val promotedEdge = engine.appendEdge(n0, nLast, wide, isStrict = false)
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(promotedEdge, 1, ExecutionControl.Never))

        var calls = 0
        var done = false
        while (!done && calls < 32) {
            var work = 0L
            val grant = ExecutionControl(Cancellation { work >= 32L }, WorkMeter { work += it })
            calls++
            done = engine.ensureZeroReducedScc(grant)
        }

        assertTrue(done)
        assertTrue(calls > 1)
        assertTrue(engine.sameZeroReducedScc(n0, nLast))
        val scc = engine.zeroReducedSccOf(n0)
        assertEquals(length + 1, engine.zeroReducedSccEnd(scc) - engine.zeroReducedSccStart(scc))
    }

    @Test
    fun `lazy tight graph seeding resumes across short grants and invalidates on retract`() {
        val length = 64
        val edges = buildList {
            for (i in 0 until length) {
                add(RealDifferenceEdge(i, i + 1, BigFraction.ZERO))
            }
            add(RealDifferenceEdge(length, 0, BigFraction.ZERO))
        }
        val (fragment, engine) = differenceEngineOf(edges)
        for (i in 0 until length) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(length, 1, ExecutionControl.Never))

        // Pause inside lazy seeding before any SCC walk starts, then retract the cycle-closing edge.
        var work = 0L
        val pause = ExecutionControl(Cancellation { work >= 16L }, WorkMeter { work += it })
        assertFalse(engine.ensureZeroReducedScc(pause))
        engine.retractTo(0)

        var calls = 0
        var done = false
        while (!done && calls < 16) {
            work = 0L
            val grant = ExecutionControl(Cancellation { work >= 24L }, WorkMeter { work += it })
            calls++
            done = engine.ensureZeroReducedScc(grant)
        }

        assertTrue(done)
        assertTrue(calls > 1)
        assertFalse(engine.sameZeroReducedScc(fragment.nodeOf(0), fragment.nodeOf(length)))
    }
}
