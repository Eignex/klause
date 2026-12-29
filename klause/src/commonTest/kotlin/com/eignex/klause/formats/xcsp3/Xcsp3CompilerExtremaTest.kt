package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.maintainedState
import com.eignex.klause.localsearch.sweptState
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class Xcsp3CompilerExtremaTest {
    @Test
    fun `intension extrema should retain declared outputs in either equality orientation`() {
        for (function in listOf("min", "max")) {
            for (expression in listOf("eq(r,$function(x,y))", "eq($function(x,y),r)")) {
                val parsed = Xcsp3.parse(
                    """<instance><variables><var id="x">0..2</var><var id="y">0..2</var><var id="r">0..2</var>
                        </variables><constraints><intension>$expression</intension></constraints></instance>""",
                )

                assertEquals(3, parsed.problem.numIntVars)
                assertEquals(2, assertIs<ArrayMinMax>(parsed.problem.factors.single()).result)
                assertEquals(2, assertIs<DefinitionHint.Extreme>(parsed.definitionHints.single()).output)
            }
        }
    }

    @Test
    fun `declared extrema should preserve clipped output solutions`() {
        for (function in listOf("min", "max")) {
            for (expression in listOf("eq(r,$function(x,y))", "eq($function(x,y),r)")) {
                val parsed = Xcsp3.parse(
                    """<instance><variables><var id="x">0..2</var><var id="y">0..2</var><var id="r">1</var>
                        </variables><constraints><intension>$expression</intension></constraints></instance>""",
                )
                val expected = (0L..2L).flatMap { x ->
                    (0L..2L).filter { y -> (if (function == "max") maxOf(x, y) else minOf(x, y)) == 1L }
                        .map { y -> listOf(x, y, 1L) }
                }.toSet()

                val actual = parsed.problem.solutions()

                assertEquals(expected, actual, expression)
            }
        }
    }

    @Test
    fun `self referential extrema should preserve direct and affine source constraints`() {
        for ((expression, expected) in listOf(
            "eq(x,max(x,y))" to setOf(listOf(0L, 0L), listOf(1L, 0L), listOf(1L, 1L)),
            "eq(min(x,y),x)" to setOf(listOf(0L, 0L), listOf(0L, 1L), listOf(1L, 1L)),
            "eq(x,max(sub(x,1),y))" to setOf(listOf(0L, 0L), listOf(1L, 1L)),
            "eq(min(add(x,1),y),x)" to setOf(listOf(0L, 0L), listOf(1L, 1L)),
        )) {
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="x">0..1</var><var id="y">0..1</var>
                    </variables><constraints><intension>$expression</intension></constraints></instance>""",
            )

            val actual = parsed.problem.solutions(2)

            assertEquals(expected, actual, expression)
        }
    }

    @Test
    fun `typed intension extrema should maintain outputs after source moves`() {
        for (function in listOf("min", "max")) {
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="x">0..2</var><var id="y">0..2</var><var id="r">0..2</var>
                    </variables><constraints><intension>eq($function(x,y),r)</intension></constraints></instance>""",
            )
            val problem = parsed.problem
            val sweep = assertNotNull(DefinitionalSweep.fromSource(problem, parsed.definitionHints))
            val state = sweep.maintainedState(problem, 0L, 0L, factors = problem.factors)

            for ((variable, value) in listOf(0 to 2L, 1 to 1L, 0 to 0L)) {
                val move = Move.IntSet(variable, value)
                val predicted = state.netDelta(move)

                state.apply(move)

                val x = state.assignment.intValue(0)
                val y = state.assignment.intValue(1)
                assertEquals(if (function == "max") maxOf(x, y) else minOf(x, y), state.assignment.intValue(2))
                assertEquals(0L, predicted)
                assertEquals(0L, state.cost)
            }
        }
    }

    @Test
    fun `typed extrema should retain violations when the output domain clips a source move`() {
        for (function in listOf("min", "max")) {
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="x">0..2</var><var id="y">0..2</var><var id="r">1</var>
                    </variables><constraints><intension>eq(r,$function(x,y))</intension></constraints></instance>""",
            )
            val problem = parsed.problem
            val sweep = assertNotNull(DefinitionalSweep.fromSource(problem, parsed.definitionHints))
            val state = sweep.maintainedState(problem, 1L, 1L, factors = problem.factors)
            val move = Move.IntSet(0, if (function == "max") 2L else 0L)
            val predicted = state.netDelta(move)

            state.apply(move)

            assertEquals(1L, state.assignment.intValue(2))
            assertTrue(state.cost > 0L)
            assertEquals(predicted, state.cost)
        }
    }

    @Test
    fun `min and max chains should retain aliases and exact source solutions`() {
        for (extreme in listOf("min", "max")) {
            val parsed = Xcsp3.parse(
                """
                <instance><variables>
                <var id="x">0..1</var><var id="y">0..1</var>
                <var id="r">0..2</var><var id="s">0..2</var>
                </variables><constraints>
                <intension>eq(r,$extreme(add(x,1),$extreme(y,1)))</intension>
                <intension>eq(s,r)</intension>
                </constraints></instance>
                """.trimIndent(),
            )
            val problem = parsed.problem
            val sweep = assertNotNull(DefinitionalSweep.infer(problem.factors, problem.numIntVars, parsed.definedVars))
            val state = LocalSearchState(problem.bake(), Random(0))
            state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
            fun r(x: Long, y: Long) = if (extreme == "min") minOf(x + 1, minOf(y, 1)) else maxOf(x + 1, maxOf(y, 1))
            val expected = (0L..1L).flatMap { x -> (0L..1L).map { y -> listOf(x, y, r(x, y), r(x, y)) } }.toSet()

            assertEquals(expected, problem.solutions(4))
            sweep.sweep(state.assignment, state.rootDomains)
            state.recompute()
            for (x in 0L..1L) {
                for (y in 0L..1L) {
                    state.apply(Move.Compound(listOf(Move.IntSet(0, x), Move.IntSet(1, y))))
                    assertEquals(r(x, y), state.assignment.intValue(2))
                    assertEquals(r(x, y), state.assignment.intValue(3))
                    assertEquals(0L, state.cost)
                }
            }
        }
    }

    @Test
    fun `clipped min and max outputs should remain violated and repair searched inputs`() {
        for (extreme in listOf("min", "max")) {
            val fixed = if (extreme == "min") 3L else 1L
            val state = sweptState(
                """
                <instance><variables><var id="x">0..4</var><var id="y">0..4</var>
                <var id="r">1..3</var></variables><constraints>
                <intension>eq(r,$extreme(x,y))</intension>
                <intension>ne(r,x)</intension>
                </constraints></instance>
                """.trimIndent(),
                fixed, if (extreme == "min") 0L else 4L,
                pins = Assumptions(ints = mapOf(0 to fixed)),
            )
            assertEquals(if (extreme == "min") 1L else 3L, state.assignment.intValue(2))
            assertTrue(state.cost > 0)
            state.moveSink.addChannelingIntSet(state, 2, 2L)
            val repair = state.moveSink.list.single()
            state.apply(repair)
            assertEquals(2L, state.assignment.intValue(2))
            assertEquals(0L, state.cost)
            state.recompute()
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `pinned outputs should survive sweep and per move updates`() {
        val parsed = Xcsp3.parse(
            """
            <instance><variables><var id="x">0..3</var><var id="y">0..3</var>
            <var id="r">0..3</var></variables><constraints>
            <intension>eq(r,min(x,y))</intension></constraints></instance>
            """.trimIndent(),
        )
        val problem = parsed.problem
        val sweep = assertNotNull(DefinitionalSweep.infer(problem.factors, problem.numIntVars, parsed.definedVars))
        val pins = Assumptions(ints = mapOf(2 to 2L, 0 to 3L))
        val state = LocalSearchState(problem.bake(), Random(0), pins)
        state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
        state.assignment.setInt(0, 3L)
        state.assignment.setInt(1, 0L)
        state.assignment.setInt(2, 2L)
        sweep.sweepPinned(state.assignment, state.rootDomains, problem.factors, pins)
        state.recompute()
        assertEquals(2L, state.assignment.intValue(2))
        state.apply(Move.IntSet(1, 1L))
        assertEquals(2L, state.assignment.intValue(2))
        assertTrue(state.cost > 0L)
        state.moveSink.addChannelingIntSet(state, 2, 2L)
        state.apply(state.moveSink.list.single())
        assertEquals(3L, state.assignment.intValue(0))
        assertEquals(2L, state.assignment.intValue(1))
        assertEquals(0L, state.cost)
    }

    @Test
    fun `independent output constraints should repair through maintained extrema`() {
        for (extreme in listOf("min", "max")) {
            val fixed = if (extreme == "min") 3L else 1L
            val state = sweptState(
                """
                <instance><variables><var id="x">0..4</var><var id="y">0..4</var>
                <var id="r">1..3</var></variables><constraints>
                <intension>eq(r,$extreme(x,y))</intension>
                <intension>ne(r,x)</intension></constraints></instance>
                """.trimIndent(),
                fixed, fixed,
                pins = Assumptions(ints = mapOf(0 to fixed)),
            )
            assertTrue(state.cost > 0L)

            val factorId = state.problem.factors.lastIndex
            state.factors[factorId].proposeRepairMoves(state, factorId, state.moveSink)
            state.apply(state.moveSink.list.single())

            assertEquals(fixed, state.assignment.intValue(0))
            assertEquals(2L, state.assignment.intValue(2))
            assertEquals(0L, state.cost)
            state.recompute()
            assertEquals(0L, state.cost)
        }
    }
}
