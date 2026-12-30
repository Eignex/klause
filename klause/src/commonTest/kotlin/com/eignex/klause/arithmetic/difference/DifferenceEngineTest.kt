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

internal fun differenceEngineOf(
    edges: List<RealDifferenceEdge>,
    disequalities: List<RealDifferenceDisequality> = emptyList(),
): Pair<RealDifferenceFragment, DifferenceEngine> {
    val fragment = RealDifferenceFragment(edges, disequalities)
    val scale = fragment.longScale()
    val engine = assertNotNull(DifferenceEngine.create(fragment, scale, ExecutionControl.Never))
    return fragment to engine
}

class DifferenceEngineTest {
    private fun engineOf(
        edges: List<RealDifferenceEdge>,
        disequalities: List<RealDifferenceDisequality> = emptyList(),
    ): Pair<RealDifferenceFragment, DifferenceEngine> = differenceEngineOf(edges, disequalities)

    @Test
    fun `incremental engine should detect zero weight strict cycle and allow weak zero cycle`() {
        for (strict in listOf(false, true)) {
            val edges = listOf(
                RealDifferenceEdge(0, 1, BigFraction.ofLong(2L), strict = false),
                RealDifferenceEdge(1, 2, BigFraction.ofLong(-5L), strict = false),
                RealDifferenceEdge(2, 0, BigFraction.ofLong(3L), strict = strict),
            )
            val (_, engine) = engineOf(edges)
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(1, 0, ExecutionControl.Never))

            val last = engine.activateEdge(2, 1, ExecutionControl.Never)

            if (strict) {
                val conflict = assertIs<DifferenceActivation.Conflict>(last)
                assertEquals(setOf(0, 1, 2), conflict.cycleEdges.toSet())
            } else {
                assertIs<DifferenceActivation.Consistent>(last)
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
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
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
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(1, 0, ExecutionControl.Never))

        val witness = assertNotNull(engine.extractWitness(fragment.zeroNode, ExecutionControl.Never))
        val x0 = witness[fragment.nodeOf(0)]
        assertTrue(x0 > bound)
        assertTrue(x0 < BigFraction.ONE)

        val conflict = assertIs<DifferenceActivation.Conflict>(engine.activateEdge(2, 1, ExecutionControl.Never))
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
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(0, 1, ExecutionControl.Never))
        assertIs<DifferenceActivation.Conflict>(engine.activateEdge(1, 2, ExecutionControl.Never))
        engine.retractTo(0)

        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(1, 1, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(2, 1, ExecutionControl.Never))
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
        val (fragment, engine) = engineOf(edges, listOf(RealDifferenceDisequality(0, 1, BigFraction.ofLong(-bound))))
        assertNotNull(fragment.longScale())
        repeat(101) { step ->
            engine.retractTo(0)
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(step % 2, 1, ExecutionControl.Never))
        }

        val witness = assertNotNull(engine.extractWitness(fragment.zeroNode, ExecutionControl.Never))

        val x0 = witness[fragment.nodeOf(0)]
        val x1 = witness[fragment.nodeOf(1)]
        assertTrue(x0 < BigFraction.ofLong(Long.MIN_VALUE))
        assertTrue(x1 - x0 <= BigFraction.ofLong(-bound))
        assertTrue(engine.matchesDisequalityBound(fragment.nodeOf(0), fragment.nodeOf(1), 0))
        assertIs<DifferenceActivation.Conflict>(engine.activateEdge(1, 2, ExecutionControl.Never))
    }

    @Test
    fun `zero reduced path should detect entailed equality and leave loose pairs open`() {
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ofLong(3L), strict = false),
            RealDifferenceEdge(1, 2, BigFraction.ofLong(4L), strict = false),
            RealDifferenceEdge(2, 0, BigFraction.ofLong(-7L), strict = false),
        )
        val (fragment, engine) = engineOf(
            edges,
            listOf(
                RealDifferenceDisequality(0, 2, BigFraction.of(7L, 2L)),
                RealDifferenceDisequality(0, 2, BigFraction.ofLong(7L)),
            ),
        )
        val n0 = fragment.nodeOf(0)
        val n2 = fragment.nodeOf(2)
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(1, 0, ExecutionControl.Never))
        assertNull(engine.zeroReducedPath(n2, n0, ExecutionControl.Never))

        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(2, 0, ExecutionControl.Never))
        assertFalse(engine.matchesDisequalityBound(n0, n2, 0))
        assertTrue(engine.matchesDisequalityBound(n0, n2, 1))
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
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(1, 1, ExecutionControl.Never))
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertFalse(engine.sameZeroReducedScc(n0, n2))

        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(2, 2, ExecutionControl.Never))
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertTrue(engine.sameZeroReducedScc(n0, n1))
        assertTrue(engine.sameZeroReducedScc(n0, n2))

        engine.retractTo(1)
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertFalse(engine.sameZeroReducedScc(n0, n2))
    }

    @Test
    fun `tight edge inside a known zero-reduced scc should preserve component labels`() {
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ZERO, strict = false),
            RealDifferenceEdge(1, 2, BigFraction.ZERO, strict = false),
            RealDifferenceEdge(2, 0, BigFraction.ZERO, strict = false),
            RealDifferenceEdge(0, 2, BigFraction.ZERO, strict = false),
            RealDifferenceEdge(2, 3, BigFraction.ZERO, strict = false),
            RealDifferenceEdge(3, 2, BigFraction.ZERO, strict = false),
        )
        val (fragment, engine) = engineOf(edges)
        val n0 = fragment.nodeOf(0)
        val n2 = fragment.nodeOf(2)
        val n3 = fragment.nodeOf(3)
        for (edge in 0..2) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(edge, 0, ExecutionControl.Never))
        }
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))

        val chord = engine.activateEdge(3, 1, ExecutionControl.Never)
        var work = 0L
        val metered = ExecutionControl(accounting = WorkMeter { work += it })
        assertTrue(engine.ensureZeroReducedScc(metered))

        assertEquals(DifferenceActivation.Consistent.Implied, chord)
        assertEquals(0L, work)
        assertTrue(engine.sameZeroReducedScc(n0, n2))
        assertFalse(engine.sameZeroReducedScc(n0, n3))

        val toSink = engine.activateEdge(4, 1, ExecutionControl.Never)
        assertEquals(DifferenceActivation.Consistent.OrderedTight, toSink)
        assertTrue(engine.ensureZeroReducedScc(metered))
        assertEquals(0L, work)
        assertFalse(engine.sameZeroReducedScc(n0, n3))

        val closing = engine.activateEdge(5, 1, ExecutionControl.Never)
        assertEquals(DifferenceActivation.Consistent.Tight, closing)
        assertTrue(engine.ensureZeroReducedScc(metered))
        assertTrue(work > 0L)
        assertTrue(engine.sameZeroReducedScc(n0, n3))
    }

    @Test
    fun `work budget cancellation should abandon activation without corrupting state`() {
        val edges = List(20) { i ->
            RealDifferenceEdge(i, (i + 1) % 20, BigFraction.ofLong(-1L), strict = false)
        }
        val (_, engine) = engineOf(edges)
        for (i in 0 until 19) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 5L }, WorkMeter { work += it })

        val abandoned = engine.activateEdge(19, 1, stop)

        assertEquals(DifferenceActivation.Abandoned, abandoned)
        assertTrue(work >= 5L)
        assertIs<DifferenceActivation.Conflict>(engine.activateEdge(19, 1, ExecutionControl.Never))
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
        val engine = assertNotNull(DifferenceEngine.create(fragment, fragment.longScale(), ExecutionControl.Never))
        for (i in edges.indices) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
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

    private fun integerEngineOf(vararg edges: DifferenceEdge): Pair<DifferenceFragment, DifferenceEngine> {
        val fragment = DifferenceFragment(edges.asList())
        val engine = assertNotNull(DifferenceEngine.create(fragment, fragment.longScale(), ExecutionControl.Never))
        return fragment to engine
    }

    @Test
    fun `integer witnesses should be integral and satisfy cycles with incoming paths`() {
        for (returnWeight in listOf(2L, 3L)) {
            val (fragment, engine) = integerEngineOf(
                DifferenceEdge(3, 2, -4L),
                DifferenceEdge(2, 0, -3L),
                DifferenceEdge(0, 1, -2L),
                DifferenceEdge(1, 0, returnWeight),
            )
            for (edge in fragment.edges.indices) {
                assertIs<DifferenceActivation.Consistent>(engine.activateEdge(edge, 0, ExecutionControl.Never))
            }

            val witness = assertNotNull(engine.extractWitness(fragment.zeroNode, ExecutionControl.Never))

            assertTrue(witness.all { it.isInteger })
            for (edge in fragment.edges) {
                val difference = witness[fragment.nodeOf(edge.target)] - witness[fragment.nodeOf(edge.source)]
                assertTrue(difference <= BigFraction.ofLong(edge.bound))
            }
        }
    }

    @Test
    fun `a negative cycle should be named without the edges beside it`() {
        val (_, engine) = integerEngineOf(
            DifferenceEdge(3, 2, -4L), DifferenceEdge(0, 1, -2L), DifferenceEdge(1, 0, 1L),
        )
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(1, 0, ExecutionControl.Never))

        val conflict = assertIs<DifferenceActivation.Conflict>(engine.activateEdge(2, 0, ExecutionControl.Never))

        assertEquals(setOf(1, 2), conflict.cycleEdges.toSet())
    }

    @Test
    fun `extreme integer bounds should not wrap into a false conflict`() {
        val (fragment, engine) = integerEngineOf(
            DifferenceEdge(0, 1, Long.MIN_VALUE), DifferenceEdge(1, 2, Long.MIN_VALUE),
            DifferenceEdge(1, 0, Long.MAX_VALUE), DifferenceEdge(2, 1, Long.MAX_VALUE),
        )
        assertNull(fragment.longScale())
        for (edge in 0..1) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(edge, 0, ExecutionControl.Never))
        }

        val witness = assertNotNull(engine.extractWitness(fragment.zeroNode, ExecutionControl.Never))

        val lowest = BigFraction.ofLong(Long.MIN_VALUE)
        assertTrue(witness[fragment.nodeOf(2)] - witness[fragment.nodeOf(0)] <= lowest + lowest)
        assertIs<DifferenceActivation.Conflict>(engine.activateEdge(2, 0, ExecutionControl.Never))
    }

    @Test
    fun `a later engine should accept the edges its predecessor satisfied`() {
        val edges = listOf(DifferenceEdge(0, 1, -2L), DifferenceEdge(1, 2, -3L))
        val (_, prior) = integerEngineOf(*edges.toTypedArray())
        for (edge in edges.indices) {
            assertIs<DifferenceActivation.Consistent>(prior.activateEdge(edge, 0, ExecutionControl.Never))
        }
        val extended = DifferenceFragment(edges + DifferenceEdge(2, 0, 4L))

        val engine = assertNotNull(
            DifferenceEngine.create(extended, extended.longScale(), ExecutionControl.Never, prior),
        )

        assertFalse(engine.isActive(0))
        for (edge in edges.indices) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(edge, 0, ExecutionControl.Never))
        }
        assertIs<DifferenceActivation.Conflict>(engine.activateEdge(2, 0, ExecutionControl.Never))
    }

    @Test
    fun `a cancelled path query should withhold a previously completed path`() {
        val (_, engine) = integerEngineOf(
            DifferenceEdge(0, 1, -2L), DifferenceEdge(1, 2, -3L), DifferenceEdge(2, 0, 4L),
        )
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(1, 0, ExecutionControl.Never))
        val paths = DifferencePathScratch(engine.numNodes)
        val open = IntArrayList().apply { add(2) }
        val violated = IntArrayList()
        assertEquals(
            DifferencePathCompletion.Completed,
            engine.shortestPathsForOpenBucket(engine.target[2], open, violated, paths, ExecutionControl.Never),
        )
        val path = assertNotNull(paths.pathTo(engine.source[2], engine.source))
        assertEquals(listOf(1, 0), path.toList())
        assertTrue(engine.verifyNegativeCycle(2, path, ExecutionControl.Never))
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 3L }, WorkMeter { work += it })

        val result = engine.shortestPathsForOpenBucket(engine.target[2], open, violated, paths, stop)

        assertEquals(DifferencePathCompletion.Abandoned, result)
        assertNull(paths.pathTo(engine.source[2], engine.source))
        assertTrue(work >= 3L)
    }

    @Test
    fun `interrupted zero reduced scc walk resumes across short grants`() {
        val length = 256
        val edges = List(length) { i ->
            RealDifferenceEdge(i, i + 1, BigFraction.ZERO, strict = false)
        }
        val (fragment, engine) = engineOf(edges)
        for (i in edges.indices) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }

        var calls = 0
        var done = false
        while (!done && calls < 16) {
            var work = 0L
            val grant = ExecutionControl(Cancellation { work >= 64L }, WorkMeter { work += it })
            calls++
            done = engine.ensureZeroReducedScc(grant)
        }

        assertTrue(done)
        assertTrue(calls > 1)
        assertFalse(engine.sameZeroReducedScc(fragment.nodeOf(0), fragment.nodeOf(length)))
    }

    @Test
    fun `activating a tight edge invalidates a paused zero reduced scc walk`() {
        val length = 64
        val edges = buildList {
            for (i in 0 until length) {
                add(RealDifferenceEdge(i, i + 1, BigFraction.ZERO, strict = false))
            }
            add(RealDifferenceEdge(length, 0, BigFraction.ZERO, strict = false))
        }
        val (fragment, engine) = engineOf(edges)
        for (i in 0 until length) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }
        var work = 0L
        val pause = ExecutionControl(Cancellation { work >= 16L }, WorkMeter { work += it })
        assertFalse(engine.ensureZeroReducedScc(pause))

        assertEquals(
            DifferenceActivation.Consistent.Tight,
            engine.activateEdge(length, 1, ExecutionControl.Never),
        )
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertTrue(engine.sameZeroReducedScc(fragment.nodeOf(0), fragment.nodeOf(length)))
    }

    @Test
    fun `retracting an edge invalidates a paused zero reduced scc walk`() {
        val length = 64
        val edges = buildList {
            for (i in 0 until length) {
                add(RealDifferenceEdge(i, i + 1, BigFraction.ZERO, strict = false))
            }
            add(RealDifferenceEdge(length, 0, BigFraction.ZERO, strict = false))
        }
        val (fragment, engine) = engineOf(edges)
        for (i in 0 until length) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(length, 1, ExecutionControl.Never))
        var work = 0L
        val pause = ExecutionControl(Cancellation { work >= 16L }, WorkMeter { work += it })
        assertFalse(engine.ensureZeroReducedScc(pause))

        engine.retractTo(0)
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        assertFalse(engine.sameZeroReducedScc(fragment.nodeOf(0), fragment.nodeOf(length)))
    }

    @Test
    fun `interrupted zero reduced path resumes across short grants and invalidates on retract`() {
        val sinkCount = 1024
        val edges = buildList(sinkCount + 2) {
            add(RealDifferenceEdge(0, 1, BigFraction.ZERO, strict = false))
            add(RealDifferenceEdge(1, 0, BigFraction.ZERO, strict = false))
            for (i in 0 until sinkCount) {
                add(RealDifferenceEdge(1, i + 2, BigFraction.ZERO, strict = false))
            }
        }
        val (fragment, engine) = engineOf(edges)
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
        for (i in 1 until edges.size) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 1, ExecutionControl.Never))
        }
        val from = fragment.nodeOf(1)
        val to = fragment.nodeOf(0)

        var path: IntArray? = null
        var calls = 0
        while (path == null && calls < 32) {
            var work = 0L
            val grant = ExecutionControl(Cancellation { work >= 256L }, WorkMeter { work += it })
            calls++
            path = engine.zeroReducedPath(from, to, grant)
        }

        assertEquals(listOf(1), assertNotNull(path).toList())
        assertTrue(calls > 1)

        engine.retractTo(0)
        assertNull(engine.zeroReducedPath(from, to, ExecutionControl.Never))
    }
}
