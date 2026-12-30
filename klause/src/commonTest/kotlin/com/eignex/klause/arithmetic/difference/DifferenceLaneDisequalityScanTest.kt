package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class DifferenceLaneDisequalityScanTest {
    @Test
    fun `scc disequality scan stops on matching zero bound across empty and consistent nodes`() {
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ZERO),
            RealDifferenceEdge(1, 2, BigFraction.ZERO),
            RealDifferenceEdge(2, 3, BigFraction.ONE),
            RealDifferenceEdge(3, 0, BigFraction.MINUS_ONE),
        )
        val disequalities = listOf(
            RealDifferenceDisequality(0, 3, BigFraction.ZERO),
            RealDifferenceDisequality(1, 2, BigFraction.ZERO),
            RealDifferenceDisequality(1, 3, BigFraction.ZERO),
        )
        val (fragment, engine) = differenceEngineOf(edges, disequalities)
        for (e in edges.indices) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(e, 0, ExecutionControl.Never))
        }
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        val scc = engine.zeroReducedSccOf(fragment.nodeOf(0))
        val head = IntArray(fragment.numNodes) { -1 }
        val next = IntArray(disequalities.size) { -1 }
        val target = IntArray(disequalities.size)
        for (i in disequalities.indices) {
            val s = fragment.nodeOf(disequalities[i].source)
            target[i] = fragment.nodeOf(disequalities[i].target)
            next[i] = head[s]
            head[s] = i
        }
        var remaining = 64
        val stop = object : ExecutionControl() {
            override fun unmeteredSteps(): Int = remaining
            override fun consumeUnmeteredSteps(steps: Int) {
                remaining -= steps
            }
        }

        val packed = engine.advanceConsistentSccDisequalities(
            scc = scc,
            sccEnd = engine.zeroReducedSccEnd(scc),
            nodePos = engine.zeroReducedSccStart(scc),
            diseq = -1,
            activeDiseqBySourceHead = head,
            activeDiseqBySourceNext = next,
            diseqTarget = target,
            stop = stop,
        )

        val hitPos = unpackSccNodePos(packed)
        val hitDiseq = unpackSccDiseq(packed)
        assertEquals(1, hitDiseq)
        assertEquals(fragment.nodeOf(1), engine.zeroReducedSccNode(hitPos))
        assertTrue(remaining < 64)
    }

    @Test
    fun `scc disequality scan pauses at unmetered budget boundary and resumes cleanly`() {
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ONE),
            RealDifferenceEdge(1, 2, BigFraction.ONE),
            RealDifferenceEdge(2, 0, BigFraction.ofLong(-2L)),
        )
        val disequalities = List(8) { i ->
            RealDifferenceDisequality(0, 2, BigFraction.ofLong(if (i == 0) 2L else (i + 10).toLong()))
        }
        val (fragment, engine) = differenceEngineOf(edges, disequalities)
        for (e in edges.indices) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(e, 0, ExecutionControl.Never))
        }
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        val scc = engine.zeroReducedSccOf(fragment.nodeOf(0))
        val sccEnd = engine.zeroReducedSccEnd(scc)
        val head = IntArray(fragment.numNodes) { -1 }
        val next = IntArray(disequalities.size) { -1 }
        val target = IntArray(disequalities.size)
        for (i in disequalities.indices) {
            val s = fragment.nodeOf(disequalities[i].source)
            target[i] = fragment.nodeOf(disequalities[i].target)
            next[i] = head[s]
            head[s] = i
        }

        var pos = engine.zeroReducedSccStart(scc)
        var diseq = -1
        var slices = 0
        while (pos < sccEnd && slices < 16) {
            var remaining = 3
            val stop = object : ExecutionControl() {
                override fun unmeteredSteps(): Int = remaining
                override fun consumeUnmeteredSteps(steps: Int) {
                    remaining -= steps
                }
            }
            val packed = engine.advanceConsistentSccDisequalities(
                scc, sccEnd, pos, diseq, head, next, target, stop,
            )
            pos = unpackSccNodePos(packed)
            diseq = unpackSccDiseq(packed)
            slices++
            if (diseq >= 0 && remaining > 0) break
        }

        assertEquals(0, diseq)
        assertEquals(fragment.nodeOf(0), engine.zeroReducedSccNode(pos))
        assertTrue(slices > 1)
    }

    @Test
    fun `scc disequality scan respects appended non-zero bounds and strict edges`() {
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ONE),
            RealDifferenceEdge(1, 0, BigFraction.MINUS_ONE),
            RealDifferenceEdge(1, 2, BigFraction.ONE, strict = true),
        )
        val disequalities = listOf(
            RealDifferenceDisequality(0, 2, BigFraction.ZERO),
            RealDifferenceDisequality(0, 1, BigFraction.ZERO),
        )
        val (fragment, engine) = differenceEngineOf(edges, disequalities)
        for (e in edges.indices) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(e, 0, ExecutionControl.Never))
        }
        engine.appendDisequality(2, BigFraction.ONE)
        val allDiseqs = disequalities + RealDifferenceDisequality(0, 1, BigFraction.ONE)
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        val scc = engine.zeroReducedSccOf(fragment.nodeOf(0))
        val head = IntArray(fragment.numNodes) { -1 }
        val next = IntArray(allDiseqs.size) { -1 }
        val target = IntArray(allDiseqs.size)
        for (i in allDiseqs.indices) {
            val s = fragment.nodeOf(allDiseqs[i].source)
            target[i] = fragment.nodeOf(allDiseqs[i].target)
            next[i] = head[s]
            head[s] = i
        }
        var remaining = 64
        val stop = object : ExecutionControl() {
            override fun unmeteredSteps(): Int = remaining
            override fun consumeUnmeteredSteps(steps: Int) {
                remaining -= steps
            }
        }

        val packed = engine.advanceConsistentSccDisequalities(
            scc, engine.zeroReducedSccEnd(scc), engine.zeroReducedSccStart(scc), -1, head, next, target, stop,
        )

        assertEquals(2, unpackSccDiseq(packed))
    }

    @Test
    fun `singleton scc disequality scan detects self-disequality match`() {
        val edges = listOf(RealDifferenceEdge(0, 0, BigFraction.ZERO))
        val disequalities = listOf(
            RealDifferenceDisequality(0, 0, BigFraction.ZERO),
            RealDifferenceDisequality(0, 0, BigFraction.ONE),
        )
        val (fragment, engine) = differenceEngineOf(edges, disequalities)
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        val scc = engine.zeroReducedSccOf(fragment.nodeOf(0))
        val head = IntArray(fragment.numNodes) { -1 }
        val next = IntArray(disequalities.size) { -1 }
        val target = IntArray(disequalities.size)
        for (i in disequalities.indices) {
            val s = fragment.nodeOf(disequalities[i].source)
            target[i] = fragment.nodeOf(disequalities[i].target)
            next[i] = head[s]
            head[s] = i
        }
        var remaining = 64
        val stop = object : ExecutionControl() {
            override fun unmeteredSteps(): Int = remaining
            override fun consumeUnmeteredSteps(steps: Int) {
                remaining -= steps
            }
        }

        val packed = engine.advanceConsistentSccDisequalities(
            scc, engine.zeroReducedSccEnd(scc), engine.zeroReducedSccStart(scc), -1, head, next, target, stop,
        )

        assertEquals(0, unpackSccDiseq(packed))
    }

    @Test
    fun `exact lane scc disequality scan detects matching rational bound`() {
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.of(1L, 3L)),
            RealDifferenceEdge(1, 0, BigFraction.of(-1L, 3L)),
        )
        val disequalities = listOf(
            RealDifferenceDisequality(0, 1, BigFraction.of(2L, 3L)),
            RealDifferenceDisequality(0, 1, BigFraction.of(1L, 3L)),
        )
        val fragment = RealDifferenceFragment(edges, disequalities)
        val engine = assertNotNull(DifferenceEngine.create(fragment, scale = null, ExecutionControl.Never))
        for (e in edges.indices) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(e, 0, ExecutionControl.Never))
        }
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        val scc = engine.zeroReducedSccOf(fragment.nodeOf(0))
        val head = IntArray(fragment.numNodes) { -1 }
        val next = IntArray(disequalities.size) { -1 }
        val target = IntArray(disequalities.size)
        for (i in disequalities.indices) {
            val s = fragment.nodeOf(disequalities[i].source)
            target[i] = fragment.nodeOf(disequalities[i].target)
            next[i] = head[s]
            head[s] = i
        }
        var remaining = 64
        val stop = object : ExecutionControl() {
            override fun unmeteredSteps(): Int = remaining
            override fun consumeUnmeteredSteps(steps: Int) {
                remaining -= steps
            }
        }

        val sccPacked = engine.advanceConsistentSccDisequalities(
            scc, engine.zeroReducedSccEnd(scc), engine.zeroReducedSccStart(scc), -1,
            head, next, target, stop,
        )

        assertEquals(1, unpackSccDiseq(sccPacked))
    }

    @Test
    fun `exact lane active disequality scan detects matching rational bound`() {
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.of(1L, 3L)),
            RealDifferenceEdge(1, 0, BigFraction.of(-1L, 3L)),
        )
        val disequalities = listOf(
            RealDifferenceDisequality(0, 1, BigFraction.of(2L, 3L)),
            RealDifferenceDisequality(0, 1, BigFraction.of(1L, 3L)),
        )
        val fragment = RealDifferenceFragment(edges, disequalities)
        val engine = assertNotNull(DifferenceEngine.create(fragment, scale = null, ExecutionControl.Never))
        for (e in edges.indices) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(e, 0, ExecutionControl.Never))
        }
        assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
        val source = IntArray(disequalities.size) { fragment.nodeOf(disequalities[it].source) }
        val target = IntArray(disequalities.size) { fragment.nodeOf(disequalities[it].target) }
        val active = IntArrayList().apply {
            add(0)
            add(1)
        }
        var remaining = 64
        val stop = object : ExecutionControl() {
            override fun unmeteredSteps(): Int = remaining
            override fun consumeUnmeteredSteps(steps: Int) {
                remaining -= steps
            }
        }

        val activePos = engine.advanceConsistentActiveDisequalities(
            start = 0,
            activeDiseq = active,
            diseqSource = source,
            diseqTarget = target,
            stop = stop,
        )

        assertEquals(1, activePos)
    }

    @Test
    fun `active disequality scan stops on first matching bound across all long-lane modes`() {
        for (strict in listOf(false, true)) {
            for (nonZeroBound in listOf(false, true)) {
                val targetBound = if (nonZeroBound) BigFraction.ONE else BigFraction.ZERO
                val edges = buildList {
                    add(RealDifferenceEdge(0, 1, targetBound))
                    add(RealDifferenceEdge(1, 0, targetBound.negated()))
                    if (strict) add(RealDifferenceEdge(1, 2, BigFraction.ONE, strict = true))
                }
                val finalDiseqs = if (!nonZeroBound) {
                    listOf(
                        RealDifferenceDisequality(0, 2, BigFraction.ZERO),
                        RealDifferenceDisequality(0, 1, BigFraction.ZERO),
                    )
                } else {
                    listOf(
                        RealDifferenceDisequality(0, 1, BigFraction.ofLong(2L)),
                        RealDifferenceDisequality(0, 1, targetBound),
                    )
                }
                val (fragment, engine) = differenceEngineOf(edges, finalDiseqs)
                for (e in edges.indices) {
                    assertIs<DifferenceActivation.Consistent>(engine.activateEdge(e, 0, ExecutionControl.Never))
                }
                assertTrue(engine.ensureZeroReducedScc(ExecutionControl.Never))
                val source = IntArray(finalDiseqs.size) { fragment.nodeOf(finalDiseqs[it].source) }
                val target = IntArray(finalDiseqs.size) { fragment.nodeOf(finalDiseqs[it].target) }
                val active = IntArrayList().apply {
                    add(0)
                    add(1)
                }
                var remaining = 64
                val stop = object : ExecutionControl() {
                    override fun unmeteredSteps(): Int = remaining
                    override fun consumeUnmeteredSteps(steps: Int) {
                        remaining -= steps
                    }
                }

                val pos = engine.advanceConsistentActiveDisequalities(
                    start = 0,
                    activeDiseq = active,
                    diseqSource = source,
                    diseqTarget = target,
                    stop = stop,
                )

                assertEquals(1, pos)
            }
        }
    }
}
