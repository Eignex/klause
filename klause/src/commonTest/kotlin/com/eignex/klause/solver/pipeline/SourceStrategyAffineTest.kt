package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.numericalSourceTolerance
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.inertPropagation
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.schema.times
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.FactorProjectionProviders
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.theory.PolynomialStrategyParams
import com.eignex.klause.solver.theory.PolynomialTheoryParams
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SourceStrategyAffineTest {
    private fun numericalSource() = parseFlatZinc("var 0.0..1.0: x; var 0.0..1.0: y; constraint float_le(x, y); " +
        "constraint float_lin_eq([1.0], [y], 0.5); solve satisfy;").sourceProgram.problem

    @Test
    fun `finite affine optimization should preserve complete decision limits`() {
        val source = Problem(2, 0, emptyArray(), arrayOf(Clause(
            intArrayOf(Lit.make(0, true), Lit.make(1, true)),
        )))
        val objective = LinearObjective(boolWeights = longArrayOf(1, 2), constant = 7)
        val strategy = BacktrackSolver.source(source)
        val params = PolynomialTheoryParams(strategy = PolynomialStrategyParams(
            backtrack = BacktrackParams(randomSeed = 0L, maxDecisions = 0L, nativeSat = false),
        ))

        val stopped = assertIs<OpenTheoryExecution.Optimize>(strategy.optimizeOpen(objective, params)).result
        val completed = assertIs<OpenTheoryExecution.Optimize>(strategy.optimizeOpen(objective)).result

        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryOptimum.Bounded>(stopped).reason)
        assertEquals(BigFraction.ofLong(8), assertIs<OpenTheoryOptimum.Optimal>(completed).value)
    }

    @Test
    fun `finite affine optimization should keep assumption scopes isolated`() {
        val source = Problem(1, 0, emptyArray(), emptyArray())
        val objective = LinearObjective(boolWeights = longArrayOf(1), constant = 7)
        val strategy = BacktrackSolver.source(source)
        val params = PolynomialTheoryParams(strategy = PolynomialStrategyParams(
            backtrack = BacktrackParams(randomSeed = 0L, assumptions = Assumptions(bools = mapOf(0 to true))),
        ))

        val pinned = assertIs<OpenTheoryExecution.Optimize>(strategy.optimizeOpen(objective, params)).result
        val unpinned = assertIs<OpenTheoryExecution.Optimize>(strategy.optimizeOpen(objective)).result

        assertEquals(BigFraction.ofLong(8), assertIs<OpenTheoryOptimum.Optimal>(pinned).value)
        assertEquals(BigFraction.ofLong(7), assertIs<OpenTheoryOptimum.Optimal>(unpinned).value)
    }

    @Test
    fun `finite affine optimization should retain a heuristic starting point`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 100)), emptyArray())
        val initial = Sample(booleanArrayOf(), longArrayOf(73))
        val objective = LinearObjective(constant = 7)
        val params = heuristicParams(LocalSearchParams(initialAssignment = initial, maxFlips = 1L, randomSeed = 17L))

        val execution = LocalSearchSolver.source(source).optimizeOpen(objective, params)

        val result = assertIs<OpenTheoryOptimum.Bounded>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals("73", assertNotNull(result.incumbent).intValue(0))
        assertEquals(BigFraction.ofLong(7), result.value)
        assertEquals(TerminationReason.BudgetExhausted, result.reason)
        assertEquals(73L, initial.intValue(0))
    }

    @Test
    fun `finite affine heuristic completion should optimize its real objective in the original direction`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 1)), emptyArray(),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val objective = LinearObjective(constant = 7, realCoefficients = doubleArrayOf(3.0))
        for (sense in ObjectiveSense.entries) {
            val budget = NodeBudget(1000)
            val params = heuristicParams(LocalSearchParams(maxFlips = 1, randomSeed = 17, nodeBudget = budget,
                initialAssignment = Sample(booleanArrayOf(), longArrayOf(0), doubleArrayOf(0.0))))

            val execution = assertIs<OpenTheoryExecution.Optimize>(LocalSearchSolver.source(source).optimizeOpen(
                objective, params, TheoryParams(randomSeed = 17, nodeBudget = budget), sense,
            ))

            val result = assertIs<OpenTheoryOptimum.Bounded>(execution.result)
            val maximize = sense == ObjectiveSense.MAXIMIZE
            assertEquals(if (maximize) "1" else "0", assertNotNull(result.incumbent).realValue(0))
            assertEquals(BigFraction.ofLong(if (maximize) -10 else 7), result.value)
            assertEquals(BigFraction.ofLong(if (maximize) 10 else 7),
                assertIs<SourceValue.Rational>(assertNotNull(execution.acceptedIncumbent).value).value)
        }
    }

    @Test
    fun `finite affine heuristic optimization should complete rational coordinates without a supplied start`() {
        val source = Problem(0, 1, arrayOf(IntDomain(1, 2)),
            arrayOf(Linear(intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), doubleArrayOf(3.0),
                LinearOp.EQ, 0.0)), numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY), realUpper = doubleArrayOf(Double.POSITIVE_INFINITY))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        for (sense in ObjectiveSense.entries) {
            val budget = NodeBudget(1000)
            val params = heuristicParams(LocalSearchParams(maxFlips = 1, randomSeed = 17, nodeBudget = budget))

            val execution = assertIs<OpenTheoryExecution.Optimize>(LocalSearchSolver.source(source).optimizeOpen(
                objective, params, TheoryParams(randomSeed = 17, nodeBudget = budget), sense,
            ))

            val result = assertIs<OpenTheoryOptimum.Bounded>(execution.result)
            val point = assertNotNull(result.incumbent)
            val exact = assertIs<SourceValue.Rational>(assertNotNull(execution.acceptedIncumbent).value).value
            assertEquals(exact.toString(), point.realValue(0))
            assertTrue(point.intValue(0) in setOf("1", "2"))
            assertEquals(BigFraction.ofInteger(parseBigInt(point.intValue(0))), exact * BigFraction.ofLong(3))
            assertEquals(if (sense == ObjectiveSense.MAXIMIZE) exact.negated() else exact, result.value)
        }
    }

    @Test
    fun `affine optimization should retain original direction after source bound closure`() {
        val source = Problem(
            0, 1, arrayOf(IntDomain(0, 3)),
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 2)),
            openIntHi = booleanArrayOf(true),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(3), constant = 7)
        val strategy = BacktrackSolver.source(source)

        for (sense in ObjectiveSense.entries) {
            val execution = strategy.optimizeOpen(objective, sense = sense)

            val completed = assertIs<OpenTheoryExecution.Optimize>(execution)
            val result = assertIs<OpenTheoryOptimum.Optimal>(completed.result)
            val maximize = sense == ObjectiveSense.MAXIMIZE
            assertEquals(if (maximize) "2" else "0", result.assignment.intValue(0))
            assertEquals(BigFraction.ofLong(if (maximize) -13 else 7), result.value)
            val publication = assertNotNull(completed.acceptedIncumbent)
            assertEquals(BigFraction.ofLong(if (maximize) 13 else 7),
                assertIs<SourceValue.Rational>(publication.value).value)
        }
    }

    @Test
    fun `finite source satisfaction should complete a numerical source within its tolerance`() {
        val results = mapOf(
            "backtrack" to BacktrackSolver.source(numericalSource()).solve(BacktrackParams(randomSeed = 17L)),
            "local search" to LocalSearchSolver.source(numericalSource())
                .solve(LocalSearchParams(randomSeed = 17L, maxFlips = 1000L)),
        )

        assertEquals(results.mapValues { true }, results.mapValues { (_, result) -> result is OpenTheoryResult.Sat })
    }

    @Test
    fun `affine optimization should complete a numerical source within its tolerance`() {
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0, 0.0))
        val budget = NodeBudget(100)
        val localSearch = heuristicParams(LocalSearchParams(maxFlips = 1, randomSeed = 17, nodeBudget = budget))
        val executions = mapOf(
            "backtrack" to BacktrackSolver.source(numericalSource()).optimizeOpen(objective,
                sense = ObjectiveSense.MAXIMIZE),
            "local search" to LocalSearchSolver.source(numericalSource()).optimizeOpen(objective, localSearch,
                TheoryParams(randomSeed = 17, nodeBudget = budget), ObjectiveSense.MAXIMIZE),
        )

        val values = executions.mapValues { (_, execution) ->
            when (val result = assertIs<OpenTheoryExecution.Optimize>(execution).result) {
                is OpenTheoryOptimum.Optimal -> result.value
                is OpenTheoryOptimum.Bounded -> result.value
                else -> null
            }
        }

        assertEquals(executions.mapValues { BigFraction.of(bigIntOf(-1), bigIntOf(2)) }, values)
    }

    @Test
    fun `a numerical real maximum should reach its source optimum`() {
        val source = Problem.of(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(5, 5)),
            factors = listOf(ArrayMinMax.real(2, intArrayOf(0, 1), max = true)),
            numRealVars = 3,
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(1.0, 2.0, 3.0),
            semantics = SourceSemantics(SourceFormat.IR, feasibilityTolerance = numericalSourceTolerance).resolve(),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, 0.0, 1.0))

        val execution = BacktrackSolver.source(source).optimizeOpen(objective, sense = ObjectiveSense.MAXIMIZE)

        val optimum = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals(BigFraction.ofLong(-2), optimum.value)
        val sample = assertIs<OpenTheoryAssignment.Sampled>(optimum.assignment).sample
        assertEquals(listOf(5L), sample.ints.toList())
        assertEquals(maxOf(sample.reals[0], sample.reals[1]), sample.reals[2])
    }

    @Test
    fun `finite affine optimization should state the minimized bound that closed its gap`() {
        val source = Problem.of(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = Array(4) { IntDomain(0, 1) },
            factors = listOf(0 to 1, 1 to 2, 0 to 2).map { (first, second) ->
                Linear(intArrayOf(1, 1), intArrayOf(first, second), LinearOp.GE, 1)
            },
            semantics = SourceSemantics(SourceFormat.IR, feasibilityTolerance = numericalSourceTolerance,
                optimalityTolerance = OptimalityTolerance(SemanticRational.ofLong(17))).resolve(),
        )
        val params = PolynomialTheoryParams(strategy = PolynomialStrategyParams(backtrack = BacktrackParams(
            randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax,
        )))

        val execution = BacktrackSolver.source(source).optimizeOpen(
            LinearObjective(intCoefficients = longArrayOf(-10, -12, -14, 0)), params, sense = ObjectiveSense.MAXIMIZE,
        )

        // The search starts at a cost of 36, and the least cost of 22 is within 17 of it. The free last column keeps
        // that least cost at an open node, where the gap prunes it.
        val optimum = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals(listOf(36L, 22L).map(BigFraction::ofLong), listOf(optimum.value, optimum.gapBound))
    }

    @Test
    fun `finite affine optimization should report a timeout that trips while its root is propagated`() {
        val source = intProblem(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1), IntDomain(0, 2))
        var expired = false
        val providers = FactorProjectionProviders(
            propagation = PropagationProjectionProvider {
                inertPropagation("The original source is checked at complete points.") { expired = true }
            },
        )

        val execution = BacktrackSolver.source(source).withProjectionProviders(providers).optimizeOpen(
            LinearObjective(intCoefficients = longArrayOf(1)),
            PolynomialTheoryParams(timeout = ExecutionControl { expired }),
        )

        val result = assertIs<OpenTheoryOptimum.Bounded>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals(TerminationReason.Timeout, result.reason)
    }
}
