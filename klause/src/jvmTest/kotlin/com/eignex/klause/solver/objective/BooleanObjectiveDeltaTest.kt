package com.eignex.klause.solver.objective

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchPhaseTimer
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import com.eignex.klause.lowering.appendClauseViolationDefinition
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Assignment
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class BooleanObjectiveDeltaTest(private val minimize: Boolean) {
    private class FoldedWcnf(val problem: Problem, val boolFolds: List<BoolFoldDefinition>)

    private fun relaxedWcnf(text: String): FoldedWcnf {
        val doc = Dimacs.parseWcnf(text)
        val factors = ArrayList<Factor>()
        doc.hardClauses.mapTo(factors, ::Clause)
        val folds = ArrayList<BoolFoldDefinition>()
        var relax = doc.numOriginalBoolVars
        for (soft in doc.softClauses) {
            folds.add(appendClauseViolationDefinition(soft.literals, relax++) { factors.add(it) })
        }
        return FoldedWcnf(Problem(relax, 0, emptyArray(), factors.toTypedArray(), semantics = doc.semantics), folds)
    }

    @Test
    fun `maintained objective preparation should pause before admitting its linear view`() {
        val source = relaxedWcnf((1..512).joinToString("\n") { "$it $it 0" })
        val problem = source.problem
        val sweep = assertNotNull(DefinitionalSweep.infer(problem, boolFolds = source.boolFolds))
        val functional = assertIs<FunctionalObjective>(sweep.functionalObjective(
            intArrayOf(), longArrayOf(), 0L, minimize, IntArray(512) { 512 + it }, LongArray(512) { (it + 1L) },
        ))
        val state = LocalSearchState(problem.bake(), Random(0))
        state.invariants = sweep.network(0, 1024)
        val observations = LocalSearchPhaseTimer { 0L }
        state.phaseTimer = observations
        val preparation = state.prepareObjectiveDelta(functional).iterator()

        assertTrue(preparation.hasNext())
        preparation.next()
        assertEquals(0L, observations.objectiveScoringSnapshot().getValue("maintained"))
        preparation.forEach { }

        assertEquals(1L, observations.objectiveScoringSnapshot().getValue("maintained"))
    }

    @Test
    fun `indexed primitive scores should report preparation and completed candidate calls`() {
        val source = relaxedWcnf("7 1 2 0\n11 -1 2 0\n")
        val sweep = assertNotNull(DefinitionalSweep.infer(source.problem, boolFolds = source.boolFolds))
        val functional = assertIs<FunctionalObjective>(sweep.functionalObjective(
            intArrayOf(), longArrayOf(), 0L, minimize, intArrayOf(2, 3), longArrayOf(7L, 11L),
        ))
        val state = LocalSearchState(source.problem.bake(), Random(0))
        val observations = LocalSearchPhaseTimer { 0L }
        state.phaseTimer = observations
        state.prepareObjectiveDelta(functional).forEach { }

        state.objectiveDelta(functional, Move.BoolFlip(0))
        state.objectiveDelta(functional, Move.BoolFlip(1))

        val counts = observations.objectiveScoringSnapshot()
        assertEquals(1L, counts.getValue("prepared"))
        assertEquals(2L, counts.getValue("indexed"))
        assertEquals(0L, counts.getValue("generic"))
    }

    @Test
    fun `propagated indexed scores should report completed candidate calls`() {
        val source = relaxedWcnf("h 1 3 0\nh -1 -3 0\n7 3 2 0\n11 -3 2 0\n")
        val sweep = assertNotNull(DefinitionalSweep.infer(source.problem, boolFolds = source.boolFolds))
        val functional = assertIs<FunctionalObjective>(sweep.functionalObjective(
            intArrayOf(), longArrayOf(), 0L, minimize, intArrayOf(3, 4), longArrayOf(7L, 11L),
        ))
        val state = LocalSearchState(source.problem.bake(), Random(0))
        state.invariants = assertNotNull(DefinitionalSweep.infer(source.problem, boolFolds = listOf(
            BoolFoldDefinition(2, intArrayOf(Lit.make(0, false)), true),
        ))).network(0, 5)
        state.assignment.setBool(2, true)
        state.assignment.setBool(4, true)
        state.recompute()
        val observations = LocalSearchPhaseTimer { 0L }
        state.phaseTimer = observations
        state.prepareObjectiveDelta(functional).forEach { }

        state.objectiveDelta(functional, Move.BoolFlip(0))

        val counts = observations.objectiveScoringSnapshot()
        assertEquals(1L, counts.getValue("indexed"))
        assertEquals(0L, counts.getValue("generic"))
    }

    @Test
    fun `a maintained probe should restore its coordinates after scoring soft clauses`() {
        val source = relaxedWcnf("h 1 3 0\nh -1 -3 0\n7 3 2 0\n11 -3 2 0\n")
        val sweep = assertNotNull(DefinitionalSweep.infer(source.problem, boolFolds = source.boolFolds))
        val functional = assertIs<FunctionalObjective>(sweep.functionalObjective(
            intArrayOf(), longArrayOf(), 0L, minimize, intArrayOf(3, 4), longArrayOf(7L, 11L),
        ))
        val state = LocalSearchState(source.problem.bake(), Random(0))
        state.invariants = assertNotNull(DefinitionalSweep.infer(source.problem, boolFolds = listOf(
            BoolFoldDefinition(2, intArrayOf(Lit.make(0, false)), true),
        ))).network(0, 5)
        state.assignment.setBool(2, true)
        state.assignment.setBool(4, true)
        state.recompute()
        state.prepareObjectiveDelta(functional).forEach { }

        val delta = state.objectiveDelta(functional, Move.BoolFlip(0))

        assertEquals(if (minimize) -4.0 else 4.0, delta)
        assertFalse(state.assignment.boolValue(0))
        assertTrue(state.assignment.boolValue(2))
        assertEquals(0L, state.cost)
    }

    @Test
    fun `parsed soft clauses should score their exchanged violation through local search`() {
        val source = relaxedWcnf("7 1 2 0\n11 -1 2 0\n")
        val sweep = assertNotNull(DefinitionalSweep.infer(source.problem, boolFolds = source.boolFolds))
        val functional = assertIs<FunctionalObjective>(
            sweep.functionalObjective(
                intArrayOf(), longArrayOf(), 0L, minimize, intArrayOf(2, 3), longArrayOf(7L, 11L),
            )
        )
        val state = LocalSearchState(source.problem.bake(), Random(0))
        state.prepareObjectiveDelta(functional).forEach { }

        val delta = state.objectiveDelta(functional, Move.BoolFlip(0))

        assertEquals(if (minimize) 4.0 else -4.0, delta)
        assertFalse(state.assignment.boolValue(0))
    }

    @Test
    fun `a flip should score its affected cone within a bounded poll allowance`() {
        val definitions = List(128) { variable ->
            DefinitionalSweep.SweepNode.BoolFold(128 + variable, intArrayOf(Lit.make(variable, true)), true)
        }
        val evaluator = assertNotNull(
            BooleanObjectiveDelta.preparation(
                definitions, IntArray(128) { 128 + it }, LongArray(128) { 7L }, minimize, 256,
            ).filterNotNull().last().evaluator,
        )
        val assignment = Assignment(256, 0)
        var polls = 0

        val delta = evaluator.delta(assignment, Move.BoolFlip(0)) {
            check(++polls <= 4) { "unrelated objective work" }
        }

        assertEquals(if (minimize) 7.0 else -7.0, delta)
        assertFalse(assignment.boolValue(0))
    }

    @Test
    fun `compound scoring should honor cancellation while collecting repeated flips`() {
        val evaluator = assertNotNull(
            BooleanObjectiveDelta.preparation(
                emptyList(), intArrayOf(0), longArrayOf(1L), minimize, 1,
            ).filterNotNull().last().evaluator,
        )
        val assignment = Assignment(1, 0)
        val move = Move.Compound(List(1024) { Move.BoolFlip(0) })
        var polls = 0

        assertFailsWith<IllegalStateException> {
            evaluator.delta(assignment, move) { check(++polls < 16) { "cancelled" } }
        }

        assertFalse(assignment.boolValue(0))
    }

    @Test
    fun `compound parity should preserve cancellation between wide folded and bare costs`() {
        val fold = DefinitionalSweep.SweepNode.BoolFold(
            3,
            intArrayOf(Lit.make(0, true), Lit.make(0, true), Lit.make(1, true)),
            false,
        )
        val evaluator = assertNotNull(
            BooleanObjectiveDelta.preparation(
                listOf(fold), intArrayOf(3, 0, 2), longArrayOf(Long.MAX_VALUE, Long.MIN_VALUE, 7L), minimize, 4,
            ).filterNotNull().last().evaluator,
        )
        val assignment = Assignment(4, 0)
        val move = Move.Compound(
            listOf(
                Move.BoolFlip(0), Move.BoolFlip(1), Move.BoolFlip(2), Move.BoolFlip(1),
            )
        )

        val delta = evaluator.delta(assignment, move) {}

        assertEquals(if (minimize) 6.0 else -6.0, delta)
        assertFalse(assignment.boolValue(0))
        assertFalse(assignment.boolValue(1))
        assertFalse(assignment.boolValue(2))
    }

    @Test
    fun `flipping a defined output should not change its input based cost`() {
        val fold = DefinitionalSweep.SweepNode.BoolFold(2, intArrayOf(Lit.make(0, true), Lit.make(1, false)), true)
        val evaluator = assertNotNull(
            BooleanObjectiveDelta.preparation(
                listOf(fold), intArrayOf(2), longArrayOf(9L), minimize, 3,
            ).filterNotNull().last().evaluator,
        )
        val assignment = Assignment(3, 0)
        assignment.setBool(2, true)

        val delta = evaluator.delta(assignment, Move.BoolFlip(2)) {}

        assertEquals(0.0, delta)
        assertTrue(assignment.boolValue(2))
    }

    @Test
    fun `nested objective folds should retain generic evaluation`() {
        val first = DefinitionalSweep.SweepNode.BoolFold(1, intArrayOf(Lit.make(0, true)), true)
        val second = DefinitionalSweep.SweepNode.BoolFold(2, intArrayOf(Lit.make(1, true)), true)
        val definitions = listOf(first, second)

        val prepared = BooleanObjectiveDelta.preparation(
            definitions,
            intArrayOf(2),
            longArrayOf(1L),
            minimize,
            3,
        ).filterNotNull().last()

        assertNull(prepared.evaluator)
    }

    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "minimize={0}")
        fun parameters(): List<Array<Any>> = listOf(true, false).map { arrayOf<Any>(it) }
    }
}
