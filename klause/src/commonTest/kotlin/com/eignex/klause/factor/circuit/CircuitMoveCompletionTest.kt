package com.eignex.klause.factor.circuit

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.localsearch.CircuitMoveCompletion
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.SingleIntObjective
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class CircuitMoveCompletionTest {
    @Test
    fun `relocation after the first visit should complete the schedule at 7994211`() {
        val fixture = Schedule()
        val state = fixture.open()

        state.factors[0].proposeStructuredMoves(state, 0, state.moveSink)

        val move = assertNotNull(state.moveSink.list.firstOrNull { state.netDelta(it) == 0L })
        state.apply(move)
        assertEquals(7_994_211L, state.assignment.intValue(fixture.objective))
    }

    @Test
    fun `relocation should decline a dependent start fixed by the receiving search`() {
        val fixture = Schedule()
        val pinnedStart = fixture.start[3]
        val state = fixture.open(Assumptions.None.withInt(pinnedStart, 21_600))

        state.factors[0].proposeStructuredMoves(state, 0, state.moveSink)

        assertTrue(state.moveSink.list.none { move ->
            move is Move.Compound && state.netDelta(move) == 0L
        })
    }

    @Test
    fun `relocation should preserve an independent variable after the center changes`() {
        val fixture = Schedule()
        val state = fixture.open()
        state.factors[0].proposeStructuredMoves(state, 0, state.moveSink)

        state.apply(Move.IntSet(fixture.unrelated, 37))
        state.moveSink.clear()
        state.factors[0].proposeStructuredMoves(state, 0, state.moveSink)
        val move = assertNotNull(state.moveSink.list.firstOrNull { state.netDelta(it) == 0L })
        state.apply(move)

        assertEquals(37L, state.assignment.intValue(fixture.unrelated))
    }

    @Test
    fun `unread small domains should leave room to complete a relocation`() {
        val fixture = Schedule(unreadColumns = 12)
        val state = fixture.open()

        state.factors[0].proposeStructuredMoves(state, 0, state.moveSink)

        val move = assertNotNull(state.moveSink.list.firstOrNull { state.netDelta(it) == 0L })
        state.apply(move)
        assertEquals(7_994_211L, state.assignment.intValue(fixture.objective))
    }
}

// The two successor patterns from ATP Stage 2 instance 1, with common arcs fixed.
private class Schedule(unreadColumns: Int = 0) {
    private val duration = intArrayOf(0, 7140, 7140, 7140, 7140, 7140, 7140, 10710, 6120)
    private val quantities = arrayOf(
        IntArray(15),
        intArrayOf(0, 2, 0, 4, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0),
        intArrayOf(0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 10),
        intArrayOf(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 12),
        intArrayOf(0, 10, 0, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0),
        intArrayOf(8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 2, 0, 0),
        intArrayOf(0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 12, 0),
        intArrayOf(0, 0, 0, 0, 9, 0, 0, 12, 6, 0, 0, 0, 0, 0, 0),
        intArrayOf(0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0),
    )
    private val products = intArrayOf(5, 2, 9, 15, 13, 14, 1, 8, 7, 5, 13, 12, 10, 11, 3, 5, 13, 1, 6, 4)
    private val demand = intArrayOf(6, 13, 14, 21, 2, 14, 4, 16, 17, 9, 4, 2, 1, 1, 1, 13, 7, 7, 2, 4)
    private val due = intArrayOf(
        -636079, -636079, -636079, -636079, -636079, -636079, -636079, -636079, -636079,
        -518950, -518950, -245650, -245650, -89479, -50436, 27649, 27649, 27649, 27649, 27649,
    )
    private val old = intArrayOf(8, 0, 5, 7, 6, 3, 1, 4, 2)
    private val relocated = intArrayOf(8, 0, 5, 2, 6, 7, 1, 4, 3)
    private val order = intArrayOf(8, 2, 5, 3, 7, 4, 6, 1)
    private val domains = ArrayList<IntDomain>()
    private val ints = ArrayList<Long>()
    private val bools = ArrayList<Boolean>()
    private val factors = ArrayList<Factor>()

    init {
        repeat(unreadColumns) { column(4, IntDomain(1, 9)) }
    }

    private val next = IntArray(old.size) {
        val values = intArrayOf(old[it], relocated[it]).distinct().sorted().map(Int::toLong).toLongArray()
        column(old[it], intDomainFromSurvivors(values))
    }
    private val ends = IntArray(old.size)
    val start = IntArray(old.size)
    private val totals = Array(old.size) { IntArray(15) }
    private val selectors: IntArray
    val unrelated = column(12, IntDomain(0, 100))
    val objective: Int

    init {
        factors += Circuit(next)
        selectors = IntArray(old.size) { job ->
            val normalized = column(old[job] + 1, IntDomain(1, 9))
            val source = column(old[job], IntDomain(0, 8))
            factors += Linear(intArrayOf(1, -1), intArrayOf(normalized, next[job]), LinearOp.EQ, 1)
            factors += Linear(intArrayOf(1, -1), intArrayOf(normalized, source), LinearOp.EQ, 1)
            source
        }
        var time = 0
        var prior = 0
        val produced = IntArray(15)
        for (job in order) {
            time += setup(prior, job)
            start[job] = column(time)
            time += duration[job]
            ends[job] = column(time)
            factors += Linear(intArrayOf(1, -1), intArrayOf(ends[job], start[job]), LinearOp.EQ, duration[job])
            for (p in produced.indices) {
                produced[p] += quantities[job][p]
                totals[job][p] = column(produced[p], IntDomain(0, 22))
            }
            prior = job
        }
        for (job in old.indices) {
            for (to in setOf(old[job], relocated[job])) {
                if (to != 0) guardJob(job, to)
            }
        }
        val leaves = IntArray(products.size + 1)
        products.indices.forEach { leaves[it] = addDemand(it) }
        val makespan = column(time, IntDomain(61_770, 63_870))
        for (job in order) {
            factors += Linear(intArrayOf(1, -1), intArrayOf(ends[job], makespan), LinearOp.LE, 0)
        }
        leaves[products.size] = makespan
        val value = leaves.sumOf { ints[it] }.toInt()
        check(value == 8_008_000)
        objective = column(value, IntDomain(0, 8_596_851))
        factors += Linear(
            IntArray(leaves.size + 1) { if (it == leaves.size) -1 else 1 }, leaves + objective, LinearOp.EQ, 0,
        )
    }

    private fun column(value: Int, domain: IntDomain = IntDomain(0, 63_870)): Int = domains.size.also {
        domains += domain
        ints += value.toLong()
    }

    private fun setup(from: Int, to: Int): Int = when {
        from == 0 -> 0
        from == 8 || to == 8 -> 600
        else -> 300
    }

    private fun guardJob(job: Int, to: Int) {
        val guard = if (old[job] == relocated[job]) null else predicate(intArrayOf(selectors[job]), LinearOp.EQ, to)
        guarded(guard, start[to], ends[job].takeUnless { job == 0 }, LinearOp.EQ, setup(job, to))
        for (p in quantities[to].indices) {
            guarded(guard, totals[to][p], totals[job][p].takeUnless { job == 0 }, LinearOp.EQ, quantities[to][p])
        }
    }

    private fun addDemand(d: Int): Int {
        val p = products[d] - 1
        val choices = order.filter { quantities[it][p] > 0 }
        val job = choices.first { ints[totals[it][p]] >= demand[d] }
        val selector = column(job, intDomainFromSurvivors(choices.sorted().map(Int::toLong).toLongArray()))
        val end = column(ints[ends[job]].toInt())
        for (j in choices) {
            val guard = predicate(intArrayOf(selector), LinearOp.EQ, j)
            guarded(guard, end, ends[j], LinearOp.EQ, 0)
            guarded(guard, totals[j][p], null, LinearOp.GE, demand[d])
        }
        val late = column(maxOf(0, ints[end].toInt() - due[d]), IntDomain(0, 699_949))
        factors += Linear(intArrayOf(1, -1), intArrayOf(end, late), LinearOp.LE, due[d])
        return late
    }

    private fun predicate(vars: IntArray, op: LinearOp, bound: Int): Int = bools.size.also {
        val coeffs = if (vars.size == 1) intArrayOf(1) else intArrayOf(1, -1)
        val value = vars.indices.sumOf { i -> coeffs[i] * ints[vars[i]] }
        bools += if (op == LinearOp.EQ) value == bound.toLong() else value >= bound
        factors += ReifiedLinear(it, coeffs, vars, op, bound)
    }

    private fun guarded(guard: Int?, result: Int, input: Int?, op: LinearOp, bound: Int) {
        val vars = if (input == null) intArrayOf(result) else intArrayOf(result, input)
        if (guard == null) {
            val coeffs = if (vars.size == 1) intArrayOf(1) else intArrayOf(1, -1)
            factors += Linear(coeffs, vars, op, bound)
            return
        }
        val body = predicate(vars, op, bound)
        factors += Clause(intArrayOf(Lit.make(guard, false), Lit.make(body, true)))
    }

    fun open(assumptions: Assumptions = Assumptions.None): LocalSearchState {
        val random = object : Random() {
            private var insert = false
            override fun nextInt(until: Int): Int {
                val value = if (insert) 8 else 3
                insert = !insert
                return value
            }
            override fun nextBits(bitCount: Int): Int = error("unexpected random draw")
        }
        return LocalSearchState(
            Problem(bools.size, ints.size, domains.toTypedArray(), factors.toTypedArray()).bake(), random, assumptions,
        ).also { state ->
            for ((v, value) in ints.withIndex()) state.assignment.setInt(v, value)
            for ((v, value) in bools.withIndex()) state.assignment.setBool(v, value)
            state.circuitCompletion =
                CircuitMoveCompletion.create(state, SingleIntObjective(objective, ascending = true))
            state.recompute()
            check(state.cost == 0L)
        }
    }
}
