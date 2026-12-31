package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.realProblem
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.Completion
import kotlin.math.abs
import kotlin.math.exp
import kotlin.math.ln
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RealOperatorDefinitionsTest {
    @Test
    fun `acyclic real chain should propagate during probe and apply and restore cleanly`() {
        val row = Linear.real(
            intArrayOf(), doubleArrayOf(), intArrayOf(2), doubleArrayOf(1.0), LinearOp.EQ, 4.0,
        )
        val source = realProblem(
            RealFunction(RealFunction.Kind.EXP, 0, 1),
            Power(Power.Coordinate.Real(SourceRealId(1)), 2, Power.Coordinate.Real(SourceRealId(2))),
            row,
            realLower = doubleArrayOf(-5.0, 0.0, 0.0),
            realUpper = doubleArrayOf(5.0, 100.0, 100.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        val ops = assertNotNull(RealOperatorDefinitions.detect(source, state.realDefinitions))
        state.realOperators = ops
        state.assignment.setReal(0, 0.0)
        ops.sweep(state)
        state.recompute()
        assertEquals(1.0, state.assignment.realValue(1), 1e-12)
        assertEquals(1.0, state.assignment.realValue(2), 1e-12)
        assertTrue(state.cost > 0L)

        val move = Move.RealSet(0, ln(2.0))
        val predicted = state.netDelta(move)
        assertEquals(0.0, state.assignment.realValue(0), 1e-12)
        assertEquals(1.0, state.assignment.realValue(1), 1e-12)
        assertEquals(1.0, state.assignment.realValue(2), 1e-12)

        val before = state.cost
        state.apply(move)
        assertEquals(0L, state.cost)
        assertEquals(-before, predicted)
        assertEquals(2.0, state.assignment.realValue(1), 1e-12)
        assertEquals(4.0, state.assignment.realValue(2), 1e-12)
    }

    @Test
    fun `out of bound defined output should clamp and leave violation on defining factor`() {
        val source = realProblem(
            Product.real(0, 0, 1),
            realLower = doubleArrayOf(-10.0, 0.0),
            realUpper = doubleArrayOf(10.0, 4.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        val ops = assertNotNull(RealOperatorDefinitions.detect(source, state.realDefinitions))
        state.realOperators = ops
        state.assignment.setReal(0, 1.0)
        ops.sweep(state)
        state.recompute()
        assertEquals(0L, state.cost)

        state.apply(Move.RealSet(0, 3.0))
        assertEquals(4.0, state.assignment.realValue(1), 1e-12)
        assertTrue(state.cost > 0L)
    }

    @Test
    fun `cycles and multiply defined outputs should be excluded from real operator definitions`() {
        val cycleSource = realProblem(
            RealFunction(RealFunction.Kind.EXP, 0, 1),
            RealFunction(RealFunction.Kind.LN, 1, 0),
            realLower = doubleArrayOf(0.1, 0.1),
            realUpper = doubleArrayOf(10.0, 10.0),
        )
        assertNull(RealOperatorDefinitions.detect(cycleSource, null))

        val multiSource = realProblem(
            RealFunction(RealFunction.Kind.EXP, 0, 2),
            Product.real(0, 1, 2),
            realLower = doubleArrayOf(-5.0, -5.0, -20.0),
            realUpper = doubleArrayOf(5.0, 5.0, 20.0),
        )
        assertNull(RealOperatorDefinitions.detect(multiSource, null))
    }

    @Test
    fun `local search engine should solve chained real function constraint via backwards repairs`() {
        val row = Linear.real(
            intArrayOf(), doubleArrayOf(), intArrayOf(2), doubleArrayOf(1.0), LinearOp.EQ, 4.0,
        )
        val source = realProblem(
            RealFunction(RealFunction.Kind.EXP, 0, 1),
            Power(Power.Coordinate.Real(SourceRealId(1)), 2, Power.Coordinate.Real(SourceRealId(2))),
            row,
            realLower = doubleArrayOf(-5.0, 0.0, 0.0),
            realUpper = doubleArrayOf(5.0, 100.0, 100.0),
        )
        val engine = LocalSearchEngine(
            LocalSearchModel.open(source),
            completion = CandidateCompletion { sample, _ ->
                val sx = sample.approximateRealValue(0)
                val sy = sample.approximateRealValue(1)
                val sz = sample.approximateRealValue(2)
                if (abs(exp(sx) - sy) < 1e-6 && abs(sy * sy - sz) < 1e-6 && abs(sz - 4.0) < 1e-6) {
                    Completion.Witness(sample)
                } else {
                    Completion.Refuted()
                }
            },
        )

        val result = engine.solve(LocalSearchParams(maxFlips = 500, randomSeed = 1), warm = null)

        val sat = assertIs<SolveResult.Sat>(result)
        val x = sat.assignment.approximateRealValue(0)
        val y = sat.assignment.approximateRealValue(1)
        val z = sat.assignment.approximateRealValue(2)
        assertTrue(abs(exp(x) - y) < 1e-6)
        assertTrue(abs(y * y - z) < 1e-6)
        assertTrue(abs(z - 4.0) < 1e-6)
    }

    @Test
    fun `committed integer definition update should propagate into mixed real operator consumer`() {
        val intDefRow = Linear(intArrayOf(1, -1), intArrayOf(1, 0), LinearOp.EQ, 0)
        val mixedProd = Product.mixed(intOperand = 1, realOperand = 0, result = 1)
        val targetRow = Linear.real(
            intArrayOf(), doubleArrayOf(), intArrayOf(1), doubleArrayOf(1.0), LinearOp.EQ, 6.0,
        )
        val source = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 10), IntDomain(0, 10)),
            factors = arrayOf(intDefRow, mixedProd, targetRow),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 100.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        val defNode = DefinitionalSweep.SweepNode.IntDef(
            node = FunctionalObjective.Lin(
                out = 1,
                outCoeff = 1L,
                coeffs = longArrayOf(-1L),
                ins = arrayOf(FunctionalObjective.Operand.v(0)),
                c = 0L,
            ),
            intInputs = intArrayOf(0),
        )
        state.invariants = InvariantNetwork(listOf(defNode), numIntVars = 2, numBoolVars = 0)
        val ops = assertNotNull(RealOperatorDefinitions.detect(source, state.realDefinitions))
        state.realOperators = ops
        state.assignment.setInt(0, 1)
        state.assignment.setInt(1, 1)
        state.assignment.setReal(0, 2.0)
        ops.sweep(state)
        state.recompute()
        assertEquals(2.0, state.assignment.realValue(1), 1e-12)
        val before = state.cost
        assertTrue(before > 0L)

        val move = Move.IntSet(0, 3)
        val predicted = state.netDelta(move)
        state.apply(move)

        assertEquals(3L, state.assignment.intValue(1))
        assertEquals(6.0, state.assignment.realValue(1), 1e-12)
        assertEquals(0L, state.cost)
        assertEquals(-before, predicted)
    }
}
