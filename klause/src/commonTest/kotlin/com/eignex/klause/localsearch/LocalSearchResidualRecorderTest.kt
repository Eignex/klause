package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.result.LocalSearchResidualFactor
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertSame

class LocalSearchResidualRecorderTest {
    @Test
    fun `element residual coordinates should prioritize the selected cell across index offsets`() {
        for (offset in listOf(0, 1, -17, Int.MIN_VALUE, Int.MAX_VALUE)) {
            val factor = Element(0, 1, LongArray(32) { 2L + it }, true, offset)
            val index = offset.toLong() + 31L
            val domains = Array(34) { IntDomain(0, 40) }
            domains[0] = IntDomain(offset.toLong(), index)
            val problem = Problem(0, 34, domains, arrayOf<Factor>(factor))
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.assignment.setInt(0, index)
            repeat(32) { state.assignment.setInt(2 + it, 1L + it) }
            state.recompute()
            val recorder = LocalSearchResidualRecorder()

            recorder.observe(state)

            val observed = assertNotNull(recorder.best).factors.single()
            assertEquals(listOf(0, 1, 33) + (2..14), observed.ints.keys.toList(), "$offset")
            assertEquals(index, observed.ints[0], "$offset")
            assertEquals(0L, observed.ints[1], "$offset")
            assertEquals(32L, observed.ints[33], "$offset")
            assertEquals(18, observed.omittedInts, "$offset")
            assertEquals(emptyMap(), observed.bools, "$offset")
            assertEquals(state.cost, recorder.best?.cost, "$offset")
        }
    }

    @Test
    fun `element residual snapshots should retain committed best selections through probes and later moves`() {
        val factor = Element(0, 1, LongArray(32) { 2L + it }, true, 0)
        val problem = Problem(0, 34, Array(34) { IntDomain(0, 40) }, arrayOf<Factor>(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignment.setInt(0, 31)
        state.assignment.setInt(32, 8)
        state.assignment.setInt(33, 10)
        state.recompute()
        val recorder = LocalSearchResidualRecorder()
        recorder.observe(state)
        val initial = assertNotNull(recorder.best)

        state.netDelta(Move.Compound(listOf(Move.IntSet(0, 30), Move.IntSet(32, 1))))
        recorder.observe(state)
        assertSame(initial, recorder.best)
        state.apply(Move.IntSet(0, 30))
        recorder.observe(state)
        val improved = assertNotNull(recorder.best)
        state.apply(Move.IntSet(32, 9))
        state.apply(Move.IntSet(33, 12))
        recorder.observe(state)

        assertSame(improved, recorder.best)
        assertEquals(10L, initial.cost)
        assertEquals(listOf(0, 1, 33), initial.factors.single().ints.keys.take(3))
        assertEquals(10L, initial.factors.single().ints[33])
        assertEquals(8L, improved.cost)
        assertEquals(listOf(0, 1, 32), improved.factors.single().ints.keys.take(3))
        assertEquals(8L, improved.factors.single().ints[32])
        assertEquals(18, improved.factors.single().omittedInts)
    }

    @Test
    fun `cumulative residual coordinates should prioritize tasks at the overloaded peak`() {
        for (inactive in listOf("duration", "resource", "presence", "negated presence")) {
            val optional = inactive == "presence" || inactive == "negated presence"
            val positive = inactive != "negated presence"
            val factor = Cumulative(
                IntArray(32) { it },
                LongArray(32) { 1 },
                LongArray(32) { 1 },
                1,
                presents = if (optional) {
                    IntArray(32) { Lit.make(if (it < 30) 0 else 1, positive) }
                } else {
                    intArrayOf()
                },
                durationVars = IntArray(32) { 32 + it },
                resourceVars = IntArray(32) { 64 + it },
            )
            val problem = Problem(2, 96, Array(96) { IntDomain(0, 1) }, arrayOf<Factor>(factor))
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            repeat(32) { i ->
                state.assignment.setInt(i, 0L)
                state.assignment.setInt(32 + i, if (inactive == "duration" && i < 30) 0L else 1L)
                state.assignment.setInt(64 + i, if (inactive == "resource" && i < 30) 0L else 1L)
            }
            state.assignment.setBool(0, !positive)
            state.assignment.setBool(1, positive)
            state.recompute()
            val recorder = LocalSearchResidualRecorder()

            recorder.observe(state)

            val observed = recorder.best?.factors?.single()
            for ((coordinate, value) in mapOf(30 to 0L, 31 to 0L, 62 to 1L, 63 to 1L, 94 to 1L, 95 to 1L)) {
                assertEquals(value, observed?.ints?.get(coordinate), inactive)
            }
            assertEquals(16, observed?.ints?.size, inactive)
            assertEquals(80, observed?.omittedInts, inactive)
            assertEquals(1L, recorder.best?.cost, inactive)
        }
    }

    @Test
    fun `a residual snapshot should keep the degrees from its observed assignment`() {
        val problem = Problem(
            1,
            1,
            arrayOf(IntDomain(0, 3)),
            arrayOf<Factor>(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 10),
                Clause(intArrayOf(Lit.make(0, true))),
            ),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.recompute()
        val recorder = LocalSearchResidualRecorder()
        recorder.observe(state)
        val initial = recorder.best

        state.apply(Move.IntSet(0, 3))
        recorder.observe(state)
        val improved = recorder.best
        state.apply(Move.IntSet(0, 0))
        recorder.observe(state)

        assertEquals(11L, initial?.cost)
        assertEquals(mapOf("Linear" to 10L, "Clause" to 1L), initial?.byKind)
        assertEquals(
            LocalSearchResidualFactor(0, "Linear", 10L, emptyMap(), mapOf(0 to 0L)),
            initial?.factors?.first()?.copy(details = emptyMap()),
        )
        assertEquals(8L, improved?.cost)
        assertEquals(mapOf("Linear" to 7L, "Clause" to 1L), recorder.best?.byKind)
        assertEquals(
            listOf(
                LocalSearchResidualFactor(0, "Linear", 7L, emptyMap(), mapOf(0 to 3L)),
                LocalSearchResidualFactor(1, "Clause", 1L, mapOf(0 to false), emptyMap()),
            ),
            recorder.best?.factors?.map { it.copy(details = emptyMap()) },
        )
    }

    @Test
    fun `representative factors should keep the largest degree of each kind`() {
        val problem = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 3)),
            arrayOf<Factor>(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 2),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 10),
            ),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignment.setInt(0, 0)
        state.recompute()
        val recorder = LocalSearchResidualRecorder()

        recorder.observe(state)

        assertEquals(mapOf("Linear" to 12L), recorder.best?.byKind)
        assertEquals(
            listOf(LocalSearchResidualFactor(1, "Linear", 10L, emptyMap(), mapOf(0 to 0L))),
            recorder.best?.factors?.map { it.copy(details = emptyMap()) },
        )
    }

    @Test
    fun `representative coordinates should be bounded and report omissions`() {
        for (integers in listOf(false, true)) {
            val problem = Problem(
                17,
                17,
                Array(17) { IntDomain(0, 3) },
                arrayOf<Factor>(
                    Linear.reified(Lit.make(16, true), IntArray(17) { 1 }, IntArray(17) { it }, LinearOp.GE, 1),
                    Clause(IntArray(17) { Lit.make(it, true) }),
                ),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            repeat(17) {
                state.assignment.setBool(it, integers && it == 16)
                state.assignment.setInt(it, 0)
            }
            state.recompute()
            val recorder = LocalSearchResidualRecorder()

            recorder.observe(state)

            val factor = recorder.best?.factors?.single()
            assertEquals(if (integers) mapOf(16 to true) else (0 until 16).associateWith { false }, factor?.bools)
            assertEquals(if (integers) (0 until 16).associateWith { 0L } else emptyMap(), factor?.ints)
            assertEquals(if (integers) 0 else 1, factor?.omittedBools)
            assertEquals(if (integers) 1 else 0, factor?.omittedInts)
        }
    }

    @Test
    fun `representative factor count should be bounded without truncating kind totals`() {
        val factors = Array<Factor>(12) { fid ->
            val vars = when (fid % 3) {
                0 -> intArrayOf(0)
                1 -> intArrayOf(1)
                else -> intArrayOf(1, 2)
            }
            Linear.reified(Lit.make(fid, true), IntArray(vars.size) { 1 }, vars, LinearOp.entries[fid / 3], 1)
        }
        val problem = Problem(12, 3, arrayOf(IntDomain(0, 1), IntDomain(0, 3), IntDomain(0, 3)), factors)
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        repeat(3) { state.assignment.setInt(it, 0) }
        repeat(12) {
            val op = LinearOp.entries[it / 3]
            state.assignment.setBool(it, op != LinearOp.LE && op != LinearOp.NE)
        }
        state.recompute()
        val recorder = LocalSearchResidualRecorder()

        recorder.observe(state)

        assertEquals(12L, recorder.best?.cost)
        assertEquals(9, recorder.best?.byKind?.size)
        assertEquals(8, recorder.best?.factors?.size)
        assertEquals(8, recorder.best?.factors?.map { it.kind }?.distinct()?.size)
    }
}
