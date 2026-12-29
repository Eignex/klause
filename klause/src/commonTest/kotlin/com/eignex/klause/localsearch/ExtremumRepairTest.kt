package com.eignex.klause.localsearch

import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ExtremumRepairTest {
    @Test
    fun `a deep chain of maxima should repair every leaf without exhausting the stack`() {
        val depth = 8_192
        val problem = intProblem(Array(2 * depth + 1) { IntDomain(0, 1) })
        val sweep = DefinitionalSweep(List(depth) { i ->
            val inputs = intArrayOf(depth + i, i)
            val operands = Array(2) { FunctionalObjective.Operand.v(inputs[it]) }
            val node = FunctionalObjective.Extreme(depth + i + 1, operands, max = true)
            DefinitionalSweep.SweepNode.IntDef(node, inputs, inverseRepair = true)
        })
        val state = sweep.maintainedState(problem, *LongArray(depth + 1) { 1L })

        val writes = assertNotNull(extremumRepair(state, 2 * depth, 0L) { true })

        assertTrue((0..depth).all { writes[it] == 0L })
    }

    @Test
    fun `an impossible wide sum should allow scoring to stop during inverse repair`() {
        val width = 1_024
        val inputs = IntArray(width) { it }
        val sum = FunctionalObjective.Lin(
            width, -1L, LongArray(width) { 1L }, Array(width) { FunctionalObjective.Operand.v(it) }, 0L,
        )
        val sweep = DefinitionalSweep(listOf(DefinitionalSweep.SweepNode.IntDef(sum, inputs, inverseRepair = true)))
        val problem = intProblem(Array(width + 1) { IntDomain(0, if (it == width) width.toLong() else 1L) })
        val state = sweep.maintainedState(problem, *LongArray(width))
        var polls = 0

        val completed = state.probe.scoringUnder(ExecutionControl { ++polls >= 2 }) {
            extremumRepair(state, width, 2L) { true }
            true
        }

        assertNull(completed)
    }

    @Test
    fun `interrupted wide verification should leave an unrelated small repair usable`() {
        val width = 1_024
        val problem = intProblem(Array(width + 2) { IntDomain(0, 2) })
        val sweep = DefinitionalSweep(List(width) { i ->
            val inputs = if (i == width - 1) intArrayOf(1, 0) else intArrayOf(0)
            val operands = Array(inputs.size) { FunctionalObjective.Operand.v(inputs[it]) }
            val node = FunctionalObjective.Extreme(i + 2, operands, max = true)
            DefinitionalSweep.SweepNode.IntDef(node, inputs, inverseRepair = true)
        })
        val state = sweep.maintainedState(problem, 0L, 0L)
        val evaluation = ExtremumEvaluation(assertNotNull(state.invariants))
        var polls = 0

        val interrupted = state.probe.scoringUnder(ExecutionControl { ++polls >= 2 }) {
            evaluation.reaches(state, mapOf(0 to 2L), 2, 2L)
        }

        assertNull(interrupted)
        assertTrue(evaluation.reaches(state, mapOf(1 to 1L), width + 1, 1L))
    }

    @Test
    fun `a linear repair may omit the term whose current product overflows`() {
        val inputs = intArrayOf(0, 1)
        val sum = FunctionalObjective.Lin(
            2, -1L, longArrayOf(1L, Long.MAX_VALUE), Array(2) { FunctionalObjective.Operand.v(it) }, 0L,
        )
        val sweep = DefinitionalSweep(listOf(DefinitionalSweep.SweepNode.IntDef(sum, inputs, inverseRepair = true)))
        val state = sweep.maintainedState(intProblem(Array(3) { IntDomain(0, 2) }), 1L, 2L)

        val writes = extremumRepair(state, 2, 1L) { true }

        assertEquals(mapOf(1 to 0L), writes)
    }

    @Test
    fun `alias repairs should backsolve affine min and max operands`() {
        for (extreme in listOf("min", "max")) {
            val state = sweptState(
                """
                <instance><variables><var id="x">0..2</var><var id="y">0..3</var>
                <var id="r">0..3</var><var id="s">0..3</var></variables><constraints>
                <intension>eq(r,$extreme(add(x,1),y))</intension>
                <intension>eq(s,r)</intension></constraints></instance>
                """.trimIndent(),
                0L, if (extreme == "min") 3L else 0L,
            )

            state.moveSink.addChannelingIntSet(state, 3, 2L)
            state.apply(state.moveSink.list.single())

            assertEquals(2L, state.assignment.intValue(2))
            assertEquals(2L, state.assignment.intValue(3))
            state.assertCostSurvivesRecompute(0L)
        }
    }

    @Test
    fun `inverse repairs should respect input domains pins and implicit owners`() {
        for (restriction in listOf("domain", "pin", "owner")) {
            val domain = if (restriction == "domain") "0 2" else "0..2"
            val pins = if (restriction == "pin") Assumptions(ints = mapOf(0 to 0L)) else Assumptions.None
            val state = sweptState(
                """
                <instance><variables><var id="x">$domain</var><var id="y">3</var>
                <var id="r">0..3</var></variables><constraints>
                <intension>eq(r,min(add(x,1),y))</intension></constraints></instance>
                """.trimIndent(),
                0L, 3L,
                pins = pins,
            )
            if (restriction == "owner") {
                state.moveSink.setOwners(IntArray(state.problem.numIntVars) { if (it == 0) 42 else -1 })
            }

            state.moveSink.addChannelingIntSet(state, 2, 2L)

            assertTrue(state.moveSink.list.isEmpty())
            assertEquals(0L, state.assignment.intValue(0))
            assertEquals(1L, state.assignment.intValue(2))
        }
    }

    @Test
    fun `shared input collisions should not publish an unreachable extremum repair`() {
        val state = sweptState(
            """
            <instance><variables><var id="x">-2..2</var><var id="r">-2..2</var></variables>
            <constraints><intension>eq(r,min(x,neg(x)))</intension></constraints></instance>
            """.trimIndent(),
            2L,
        )

        state.moveSink.addChannelingIntSet(state, 1, 1L)

        assertTrue(state.moveSink.list.isEmpty())
        assertEquals(-2L, state.assignment.intValue(1))
        state.moveSink.addChannelingIntSet(state, 1, 0L)
        state.apply(state.moveSink.list.single())
        assertEquals(0L, state.assignment.intValue(1))
        assertEquals(0L, state.cost)
    }

    @Test
    fun `constant witnesses should permit inverse repairs across input domain gaps`() {
        for (max in listOf(false, true)) {
            val domain = if (max) "-3 0" else "0 3"
            val target = if (max) -2L else 2L
            val extreme = if (max) "max" else "min"
            val state = sweptState(
                """
                <instance><variables><var id="x">$domain</var><var id="r">-3..3</var></variables>
                <constraints><intension>eq(r,$extreme(x,$target))</intension></constraints></instance>
                """.trimIndent(),
                0L,
            )

            state.moveSink.addChannelingIntSet(state, 1, target)
            state.apply(state.moveSink.list.single())

            assertEquals(if (max) -3L else 3L, state.assignment.intValue(0))
            assertEquals(target, state.assignment.intValue(1))
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `inverse bound repairs should round affine operands toward a constant witness`() {
        for ((max, coefficient) in listOf(false to 2, true to 2, false to -2, true to -2)) {
            val negativeInput = max == (coefficient > 0)
            val domain = if (negativeInput) "-2..0" else "0..2"
            val target = if (max) -3L else 3L
            val extreme = if (max) "max" else "min"
            val state = sweptState(
                """
                <instance><variables><var id="x">$domain</var><var id="r">-4..4</var></variables>
                <constraints><intension>eq(r,$extreme(mul($coefficient,x),$target))</intension></constraints></instance>
                """.trimIndent(),
                0L,
            )

            state.moveSink.addChannelingIntSet(state, 1, target)
            state.apply(state.moveSink.list.single())

            assertEquals(if (negativeInput) -2L else 2L, state.assignment.intValue(0))
            assertEquals(target, state.assignment.intValue(1))
            state.assertCostSurvivesRecompute(0L)
        }
    }

    @Test
    fun `inverse validation should recompute shared product inputs`() {
        val state = sweptState(
            """
            <instance><variables><var id="x">-2..2</var><var id="y">-2</var><var id="r">-4..4</var></variables>
            <constraints><intension>eq(r,max(mul(x,y),add(x,1)))</intension></constraints></instance>
            """.trimIndent(),
            0L, -2L,
        )

        state.moveSink.addChannelingIntSet(state, 2, 0L)

        assertTrue(state.moveSink.list.isEmpty())
        assertEquals(0L, state.assignment.intValue(0))
        assertEquals(1L, state.assignment.intValue(2))
        assertEquals(0L, state.cost)
    }
}

// A state over the XCSP3 `source` whose defined variables follow from `ints`, the first integer values.
internal fun sweptState(source: String, vararg ints: Long, pins: Assumptions = Assumptions.None): LocalSearchState {
    val parsed = Xcsp3.parse(source)
    val problem = parsed.problem
    val sweep = assertNotNull(DefinitionalSweep.infer(problem.factors, problem.numIntVars, parsed.definedVars))
    val state = LocalSearchState(problem.bake(), Random(0), pins)
    state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
    state.assignInts(*ints)
    sweep.sweep(state.assignment, state.rootDomains)
    state.recompute()
    return state
}
