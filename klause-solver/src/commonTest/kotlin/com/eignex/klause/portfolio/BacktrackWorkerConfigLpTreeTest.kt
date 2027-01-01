package com.eignex.klause.portfolio

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.formats.flatzinc.flatZincSemantics
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class BacktrackWorkerConfigLpTreeTest {
    private fun conditional(activatorLit: Int, relation: LinearOp, bound: Long): Linear = Linear.exact(
        intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE), relation, BigFraction.ofLong(bound),
        reification = if (activatorLit == Lit.NONE) Linear.Reification.NONE else Linear.Reification.IMPLIED,
        activatorLit = activatorLit,
    )

    private fun treeWorker(
        problem: Problem,
        objective: LinearObjective,
        numerical: Boolean,
        accepts: (Sample) -> Boolean = { true },
    ): PortfolioWorker {
        val config = BacktrackWorkerConfig.byLabel("lp-default")
        val moded = if (numerical) {
            config.copy(numericalLp = true, toleranceCheck = FiniteSourceAcceptance(accepts, true))
        } else {
            config
        }
        return moded.materializeAlone(problem.bake(), objective)
    }

    private fun treeOptimum(
        problem: Problem,
        objective: LinearObjective,
        numerical: Boolean,
        externalBound: Double = Double.POSITIVE_INFINITY,
        accepts: (Sample) -> Boolean,
    ): MinimizeResult.WithSample = treeWorker(problem, objective, numerical, accepts).use { worker ->
        assertTrue(worker.lpTree)
        // A worker that reads a shared bound leaves the claim to its portfolio.
        val terminal = worker.improvements({ externalBound }, ExecutionControl.Never).last()
        val last = assertIs<MinimizeResult.BestFound>(terminal, "numerical = $numerical")
        assertEquals(TerminationReason.SearchExhausted, last.reason, "numerical = $numerical")
        last
    }

    @Test
    fun `conditional rows of unbounded activity bind on the branch that fixes their Boolean`() {
        // Maximize 10a + x over x >= 1 with a -> x <= 5 and not a -> x <= 8. The root relaxation is unbounded.
        val problem = realProblem(
            conditional(Lit.NONE, LinearOp.GE, 1),
            conditional(Lit.make(0, true), LinearOp.LE, 5),
            conditional(Lit.make(0, false), LinearOp.LE, 8),
            numBoolVars = 1, realLower = doubleArrayOf(0.0),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(-10L), realCoefficients = doubleArrayOf(-1.0))
        for (numerical in listOf(true, false)) {
            val optimum = treeOptimum(problem, objective, numerical) {
                it.approximateRealValue(0) <= (if (it.boolValue(0)) 5.0 else 8.0) + 1e-6
            }
            assertEquals(-15.0, optimum.objective, 1e-6)
            assertEquals(5.0, optimum.assignment.approximateRealValue(0), 1e-6)
        }
    }

    @Test
    fun `a disequality splits into its two sides`() {
        val terms = intArrayOf(0, 1)
        val problem = intProblem(
            Array(2) { IntDomain(0, 9) },
            Linear(intArrayOf(1, 1), terms, LinearOp.GE, 3),
            Linear(intArrayOf(1, 1), terms, LinearOp.NE, 3),
            Linear.reified(0, intArrayOf(1, 1), terms, LinearOp.EQ, 4),
            numBoolVars = 1,
        )
        // Reaching the total 4 costs the Boolean, which outweighs the step to 5.
        val objective = LinearObjective(boolWeights = longArrayOf(3L), intCoefficients = longArrayOf(2L, 2L))
        for (numerical in listOf(true, false)) {
            val optimum = treeOptimum(problem, objective, numerical) {
                it.ints.sum() >= 4L && it.boolValue(0) == (it.ints.sum() == 4L)
            }
            assertEquals(10.0, optimum.objective, 1e-6)
            assertEquals(5L, optimum.assignment.ints.sum())
        }
    }

    @Test
    fun `a binary64 disequality over integers excludes its value`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 9) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 3),
            Linear.real(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), intArrayOf(), doubleArrayOf(), LinearOp.NE, 3.0),
        )
        for (numerical in listOf(true, false)) {
            val optimum = treeOptimum(problem, LinearObjective(intCoefficients = longArrayOf(1L, 1L)), numerical) {
                it.ints.sum() >= 4L
            }
            assertEquals(4L, optimum.assignment.ints.sum())
        }
    }

    @Test
    fun `a binary64 conditional row over integers holds at the point that fixes its Boolean`() {
        // Maximize 20a + x + y with a -> 3x + 3y <= 8. The root relaxation takes a with both integers at 9.
        val problem = intProblem(
            Array(2) { IntDomain(0, 9) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear.real(
                intArrayOf(0, 1), doubleArrayOf(3.0, 3.0), intArrayOf(), doubleArrayOf(), LinearOp.LE, 8.0,
                reification = Linear.Reification.IMPLIED, activatorLit = Lit.make(0, true),
            ),
            numBoolVars = 1,
        )
        val objective = LinearObjective(boolWeights = longArrayOf(-20L), intCoefficients = longArrayOf(-1L, -1L))
        for (numerical in listOf(true, false)) {
            val optimum = treeOptimum(problem, objective, numerical) { !it.boolValue(0) || it.ints.sum() <= 2L }
            assertEquals(-22.0, optimum.objective, 1e-6)
        }
    }

    @Test
    fun `the tree serves conditional rows and integer disequalities but no open real side`() {
        fun model(factor: Linear) = Problem(
            numBoolVars = 1, numIntVars = 1, intDomains = arrayOf(IntDomain(0, 9)), factors = arrayOf(factor),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(9.0),
        )
        val guard = Lit.make(0, true)

        assertTrue(isLinearBnbModel(model(conditional(guard, LinearOp.LE, 5))))
        assertTrue(isLinearBnbModel(model(Linear.implied(guard, longArrayOf(1), intArrayOf(0), LinearOp.LE, 5))))
        assertTrue(isLinearBnbModel(model(Linear(longArrayOf(1), intArrayOf(0), LinearOp.NE, 5))))
        assertFalse(isLinearBnbModel(model(conditional(guard, LinearOp.NE, 5))))
        assertFalse(isLinearBnbModel(model(Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE),
            LinearOp.LE, BigFraction.ofLong(5), reification = Linear.Reification.EQUIVALENT, activatorLit = guard))))
    }

    @Test
    fun `linear MIP with symmetry handling is solved by the tree`() {
        val swap = intArrayOf(2, 3, 0, 1) to IntArray(0)
        val symmetry = SymmetryHandling(listOf(swap))
        val symOnly = Problem(0, 4, Array(4) { IntDomain(0, 1) }, arrayOf<Factor>(symmetry))
        assertFalse(isLinearBnbModel(symOnly))

        // Compact b-ball structure: 4 binaries, 3 nonnegative reals (y0, y1, z), minimize -z.
        // 2*y0 = x0 + x1, 2*y1 = x2 + x3, x0 + x2 = 1, x1 + x3 = 1, z <= y0, z <= y1.
        // Optimal z = 0.5 (objective -0.5); symmetry breaking requires (x0, x1) <=lex (x2, x3).
        val problem = realProblem(
            Linear(longArrayOf(-1, -1), intArrayOf(0, 1), doubleArrayOf(2.0), intArrayOf(0), LinearOp.EQ, 0L),
            Linear(longArrayOf(-1, -1), intArrayOf(2, 3), doubleArrayOf(2.0), intArrayOf(1), LinearOp.EQ, 0L),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.EQ, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 3), LinearOp.EQ, 1),
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(-1.0, 1.0), intArrayOf(0, 2), LinearOp.LE, 0L),
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(-1.0, 1.0), intArrayOf(1, 2), LinearOp.LE, 0L),
            symmetry,
            intDomains = Array(4) { IntDomain(0, 1) },
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        assertTrue(isLinearBnbModel(problem))

        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, 0.0, -1.0))
        for (numerical in listOf(true, false)) {
            val optimum = treeOptimum(problem, objective, numerical) { sample ->
                val x = sample.ints
                val y0 = sample.approximateRealValue(0)
                val y1 = sample.approximateRealValue(1)
                val z = sample.approximateRealValue(2)
                x[0] + x[2] == 1L && x[1] + x[3] == 1L &&
                    abs(2.0 * y0 - (x[0] + x[1])) <= 1e-6 &&
                    abs(2.0 * y1 - (x[2] + x[3])) <= 1e-6 &&
                    z <= y0 + 1e-6 && z <= y1 + 1e-6
            }
            assertEquals(-0.5, optimum.objective, 1e-6)
            val x = optimum.assignment.ints
            assertTrue(x[0] < x[2] || (x[0] == x[2] && x[1] <= x[3]), "expected lex-leader witness, got ${x.toList()}")
        }
    }

    @Test
    fun `an unbounded direction no conditional row blocks ends the search at its first leaf`() {
        // Real 0 falls without limit, while every guarded row bounds another real.
        val guards = 20
        val rows = Array<Factor>(guards) { id ->
            Linear.exact(intArrayOf(Term.ofRealVar(id + 1)), listOf(BigFraction.ONE), LinearOp.LE,
                BigFraction.ofLong(5), reification = Linear.Reification.IMPLIED, activatorLit = Lit.make(id, true))
        }
        val total = Linear.exact(IntArray(guards) { Term.ofRealVar(it + 1) }, List(guards) { BigFraction.ONE },
            LinearOp.GE, BigFraction.ONE)
        val problem = realProblem(
            total, *rows, numBoolVars = guards,
            realLower = DoubleArray(guards + 1) { if (it == 0) Double.NEGATIVE_INFINITY else 0.0 },
            realUpper = DoubleArray(guards + 1) { Double.POSITIVE_INFINITY },
        ).withSourceSemantics(flatZincSemantics.resolve())
        val objective = LinearObjective(realCoefficients = DoubleArray(guards + 1) { if (it == 0) 1.0 else 0.0 })
        treeWorker(problem, objective, numerical = true).use { worker ->
            assertTrue(worker.lpTree)
            val search = assertNotNull(worker.newResumableSearch { Double.POSITIVE_INFINITY })
            val result = search.use {
                (0 until 20).firstNotNullOfOrNull { _ ->
                    it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 20L) {}
                }
            }

            assertIs<MinimizeResult.Unbounded>(result)
        }
    }

    @Test
    fun `a disequality beyond double precision ends in a domain split`() {
        val target = 1L shl 54
        val terms = intArrayOf(0, 1)
        val problem = intProblem(
            arrayOf(IntDomain(target - 4, target), IntDomain(0, 4)),
            Linear(longArrayOf(1, 1), terms, LinearOp.GE, target),
            Linear(longArrayOf(1, 1), terms, LinearOp.NE, target),
        )

        val optimum = treeOptimum(problem, LinearObjective(intCoefficients = longArrayOf(1L, 1L)), numerical = true) {
            it.ints.sum() > target
        }

        assertTrue(optimum.assignment.ints.sum() > target)
    }

    @Test
    fun `reduced cost fixing should keep an optimum one unit below the peer bound`() {
        // The peer holds x1 at 2000000. The LP bound is 1999999, which moving x0 to one still attains.
        val problem = intProblem(
            Array(2) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1_999_999L, 2_000_000L))

        val optimum = treeOptimum(problem, objective, numerical = true, externalBound = 2_000_000.0) {
            it.ints.sum() >= 1L
        }

        assertEquals(1_999_999.0, optimum.objective, 1e-6)
    }
}
