package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.integerSource
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.RealOperatorDefinitions
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SymbolicLocalSearchModelTest {
    @Test
    fun `a violated polynomial should give the walk a repair cost before completion`() {
        val atoms = listOf(
            "(= (* x y) z)",
            "(< (+ (^ x 2) (* 2 x y)) 16)",
            "(> (* x y z) 30)",
            "(distinct (* x y) 6)",
            "(not (<= (* (+ x y) x) 10))",
            "(not (= (^ x 3) 8))",
        )
        for (atom in atoms) {
            val source = SmtLibPolynomial.parse(
                "(declare-const x Int) (declare-const y Int) (declare-const z Int) (assert $atom)",
            ).integerSource()
            val seeds = listOf(2L, 3L, 5L).map { BigFraction.ofLong(it) }
            val built = buildNonlinearIntegerLocalSearchModel(source, PolynomialCondition(), seeds)
            val state = LocalSearchState(built.model, Random(17))
            state.initialAssignmentSteps(built.initialAssignment).forEach { }

            state.recompute()

            assertTrue(state.cost > 0L, atom)
        }
    }

    @Test
    fun `a feasible seed should satisfy its nested product and power definitions`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const y Int) (assert (= (+ (^ (+ x y) 2) (* x y)) 31))",
        ).integerSource()
        val built = buildNonlinearIntegerLocalSearchModel(
            source, PolynomialCondition(), listOf(BigFraction.ofLong(2), BigFraction.ofLong(3)),
        )
        val state = LocalSearchState(built.model, Random(17))
        state.initialAssignmentSteps(built.initialAssignment).forEach { }

        state.recompute()

        assertEquals(0L, state.cost)
        state.apply(Move.IntSet(0, 3L))
        assertTrue(state.cost > 0L)
    }

    @Test
    fun `a repeated integer factor should propose its root directly from zero`() {
        val source = SmtLibPolynomial.parse("(declare-const x Int) (assert (= (* x x x) 27))").integerSource()
        val built = buildNonlinearIntegerLocalSearchModel(source, PolynomialCondition(), listOf(BigFraction.ZERO))
        val state = LocalSearchState(built.model, Random(17))
        state.initialAssignmentSteps(built.initialAssignment).forEach { }
        state.recompute()

        for (id in state.factors.indices) {
            if (state.factorDegree[id] > 0) state.factors[id].proposeRepairMoves(state, id, state.moveSink)
        }

        assertTrue(Move.IntSet(0, 3L) in state.moveSink.list)
    }

    @Test
    fun `a metered power should follow a move of its integer input`() {
        val source = SmtLibPolynomial.parse("(declare-const x Int) (assert (> (^ x 2) 3))").integerSource()
        val built = buildNonlinearIntegerLocalSearchModel(
            source, PolynomialCondition(), listOf(BigFraction.ONE), guideWork = WorkMeter { },
        )
        val state = LocalSearchState(built.model, Random(17))
        state.realOperators = RealOperatorDefinitions.detect(state.problem, state.realDefinitions, state.factors)
        state.initialAssignmentSteps(built.initialAssignment).forEach { }
        state.recompute()
        assertTrue(state.cost > 0L)

        state.apply(Move.IntSet(0, 2L))

        assertEquals(0L, state.cost)
    }

    @Test
    fun `a wide intermediate should not block a feasible integer proposal`() {
        val x = BigFraction.ofLong(4_000_000_000L)
        val condition = PolynomialCondition(lower = mapOf(0 to x), upper = mapOf(0 to x))
        for (term in listOf("(^ x 2)", "(* x x)", "(* (+ (* 4000000000 x) 1) x)")) {
            val source = SmtLibPolynomial.parse(
                "(declare-const x Int) (assert (> $term 10000000000000000000))",
            ).integerSource()
            val built = buildNonlinearIntegerLocalSearchModel(source, condition, listOf(x))
            val state = LocalSearchState(built.model, Random(17))
            state.initialAssignmentSteps(built.initialAssignment).forEach { }

            state.recompute()

            assertEquals(0L, state.cost, term)
        }
    }

    @Test
    fun `strict integer bounds should keep the square between adjacent wide thresholds`() {
        val x = BigFraction.ofLong(4_000_000_000L)
        val source = SmtLibPolynomial.parse(
            "(declare-const x Int) (assert (and (> (^ x 2) 15999999999999999999) " +
                "(< (^ x 2) 16000000000000000001)))",
        ).integerSource()
        val built = buildNonlinearIntegerLocalSearchModel(
            source, PolynomialCondition(lower = mapOf(0 to x)), listOf(x),
        )
        val state = LocalSearchState(built.model, Random(17))
        state.initialAssignmentSteps(built.initialAssignment).forEach { }

        state.recompute()

        assertEquals(0L, state.cost)
        state.apply(Move.IntSet(0, 4_000_000_001L))
        assertTrue(state.cost > 0L)
    }

    @Test
    fun `a power beyond binary64 should leave feasible integers available for source checking`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Int) (assert (and (> x 1) (> (^ x 2048) 0)))",
        ).integerSource()
        val built = buildNonlinearIntegerLocalSearchModel(source, PolynomialCondition(), listOf(BigFraction.ofLong(2)))
        val state = LocalSearchState(built.model, Random(17))
        state.initialAssignmentSteps(built.initialAssignment).forEach { }

        state.recompute()

        assertEquals(0L, state.cost)
        state.apply(Move.IntSet(0, 1L))
        assertTrue(state.cost > 0L)
    }

    @Test
    fun `completion should rebuild mixed guide coordinates from the checked source point`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const r Real) (assert (= (+ (* (to_real x) r) (^ r 2)) 15))",
        ).integerSource()
        val built = buildNonlinearIntegerLocalSearchModel(source, PolynomialCondition(), listOf(BigFraction.ofLong(2)))
        val witness = Sample(booleanArrayOf(), longArrayOf(2), doubleArrayOf(3.0))
        val completion = built.sourceCompletion(0, { it }, { 0L }) { _, _ -> NeighborhoodResult.Witness(witness) }
        val state = LocalSearchState(built.model, Random(17))
        state.initialAssignmentSteps(built.initialAssignment).forEach { }
        state.recompute()
        assertTrue(state.cost > 0L)

        val result = completion.complete(built.initialAssignment, ExecutionControl.Never)
        state.initialAssignmentSteps(assertIs<Completion.Witness>(result).sample).forEach { }
        state.recompute()

        assertEquals(0L, state.cost)
    }

    @Test
    fun `sourceCompletion should attribute refutations to violated guide factors and cache repeats`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const y Int) (assert (= (* x y) 6)) (assert (> x 0))",
        ).integerSource()
        val built = buildNonlinearIntegerLocalSearchModel(
            source, PolynomialCondition(), listOf(BigFraction.ofLong(2), BigFraction.ofLong(2)),
        )
        var calls = 0
        val completion = built.sourceCompletion(0, { it }, { 0L }) { _, _ ->
            calls++
            NeighborhoodResult.Refuted
        }

        val first = assertIs<Completion.Refuted>(completion.complete(built.initialAssignment, ExecutionControl.Never))
        val callsAfterFirst = calls
        val second = assertIs<Completion.Refuted>(completion.complete(built.initialAssignment, ExecutionControl.Never))

        assertTrue(first.factors.isNotEmpty())
        assertTrue(second.factors.isEmpty())
        assertTrue(callsAfterFirst > 0)
        assertEquals(callsAfterFirst, calls)
    }

    @Test
    fun `sourceCompletion should return empty refuting factors when only an overflowing dropped atom fails`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Int) (assert (> x 1)) (assert (> (^ x 2048) 1000000))",
        ).integerSource()
        val built = buildNonlinearIntegerLocalSearchModel(
            source, PolynomialCondition(), listOf(BigFraction.ofLong(2)),
        )
        val completion = built.sourceCompletion(0, { it }, { 0L }) { _, _ -> NeighborhoodResult.Refuted }

        val refuted = assertIs<Completion.Refuted>(completion.complete(built.initialAssignment, ExecutionControl.Never))

        assertTrue(refuted.factors.isEmpty())
    }
}
