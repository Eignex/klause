package com.eignex.klause.solver

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.arithmetic.json.ExactRealJson
import com.eignex.klause.arithmetic.real.compareExactly
import com.eignex.klause.arithmetic.real.toExactRealValue
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.json.ProblemJson
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.pipeline.solveSample
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.checkExactRealSample
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SourceSamplesTest : RuntimeInitializedTest() {
    @Test
    fun `optimization should retain exact pins outside the objective`() {
        for (value in listOf(
            "\"1/3\"", """{"root":{"coefficients":["-2","0","1"],"index":2}}""",
            """{"exp":"1"}""", """{"pi":{}}""",
        )) {
            val problem = ProblemJson.default.decodeFromString("""
                {"bools":2,"reals":[{}],"factors":[{"exactRealEquality":{"real":0,"value":$value}}]}
            """.trimIndent())
            val objective = LinearObjective(boolWeights = longArrayOf(-1, 2), realCoefficients = doubleArrayOf(0.0))

            val execution = BacktrackSolver.source(problem).optimize(objective)

            val optimum = assertIs<QuadraticOptimizationResult.Optimal>(execution.result, value)
            assertEquals(BigFraction.MINUS_ONE, optimum.incumbent.value.rational, value)
            assertEquals(BigFraction.MINUS_ONE, optimum.bound.value.rational, value)
            val sample = optimum.incumbent.sample
            assertTrue(sample.boolValue(0), value)
            assertEquals(false, sample.boolValue(1), value)
            assertEquals(0, sample.exactRealValue(0).compareExactly(ExactRealJson.decodeFromString(value)), value)
            assertEquals(true, problem.checkExactRealSample(sample), value)
        }
    }

    @Test
    fun `maximization with a symbolic pin should report the original objective direction`() {
        val problem = ProblemJson.default.decodeFromString("""
            {"bools":2,"reals":[{}],"factors":[{"exactRealEquality":{"real":0,"value":{"pi":{}}}}]}
        """.trimIndent())
        val objective = LinearObjective(boolWeights = longArrayOf(-1, 2), constant = -7)

        val execution = BacktrackSolver.source(problem).optimize(objective, FiniteEngine.BACKTRACK,
            sense = ObjectiveSense.MAXIMIZE)

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        assertEquals(ObjectiveSense.MAXIMIZE, optimum.sense)
        assertEquals(BigFraction.ofLong(-5), optimum.incumbent.value.rational)
        assertEquals(BigFraction.ofLong(-5), optimum.bound.value.rational)
        val sample = optimum.incumbent.sample
        assertEquals(false, sample.boolValue(0))
        assertTrue(sample.boolValue(1))
        assertEquals(true, problem.checkExactRealSample(sample))
    }

    @Test
    fun `optimization with a symbolic pin should retain an algebraic score`() {
        val root = """{"root":{"coefficients":["-2","0","1"],"index":2}}"""
        val problem = ProblemJson.default.decodeFromString("""
            {"reals":[{},{}],"factors":[{"exactRealEquality":{"real":0,"value":{"pi":{}}}},
             {"exactRealEquality":{"real":1,"value":$root}}]}
        """.trimIndent())
        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, 1.0))

        val execution = BacktrackSolver.source(problem).optimize(
            objective, PolynomialTheoryParams(maximumWork = 100000),
        )

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        val expected = ExactRealJson.decodeFromString(root)
        assertEquals(0, expected.compareExactly(optimum.incumbent.value.toExactRealValue()))
        assertEquals(0, expected.compareExactly(optimum.bound.value.toExactRealValue()))
        assertEquals(true, problem.checkExactRealSample(optimum.incumbent.sample))
    }

    @Test
    fun `open optimization should retain a symbolic score in the source direction`() {
        for (value in listOf("""{"pi":{}}""", """{"exp":"1"}""")) {
            val problem = ProblemJson.default.decodeFromString("""
                {"reals":[{}],"factors":[{"exactRealEquality":{"real":0,"value":$value}}]}
            """.trimIndent())
            val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
            val polynomial = PolynomialTheoryParams(maximumWork = 100000)

            val execution = assertIs<OpenTheoryExecution.Optimize>(BacktrackSolver.source(problem)
                .optimizeOpen(objective, polynomial, sense = ObjectiveSense.MAXIMIZE))

            val optimum = assertIs<OpenTheoryOptimum.ExactOptimal>(execution.result)
            val score = assertIs<SourceValue.Symbolic>(optimum.value).value
            val expected = ExactRealJson.decodeFromString(value)
            assertEquals(0, expected.compareExactly(score), value)
            val sample = assertIs<TranscendentalAssignment>(optimum.assignment).sample
            assertEquals(true, problem.checkExactRealSample(sample), value)
        }
    }

    @Test
    fun `algebraic optimization should decline a symbolic score`() {
        val problem = ProblemJson.default.decodeFromString("""
            {"reals":[{}],"factors":[{"exactRealEquality":{"real":0,"value":{"pi":{}}}}]}
        """.trimIndent())
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))

        val execution = BacktrackSolver.source(problem).optimize(
            objective, PolynomialTheoryParams(maximumWork = 100000),
        )

        val outcome = assertIs<QuadraticOptimizationResult.Unknown>(execution.result)
        assertEquals(TerminationReason.Unsupported, outcome.reason)
    }

    @Test
    fun `optimization should refute a symbolic pin that contradicts a real bound`() {
        val problem = ProblemJson.default.decodeFromString("""
            {"bools":1,"reals":[{"upper":3}],"factors":[{"exactRealEquality":{"real":0,"value":{"pi":{}}}}]}
        """.trimIndent())

        val execution = BacktrackSolver.source(problem).optimize(LinearObjective(boolWeights = longArrayOf(-1)))

        assertIs<QuadraticOptimizationResult.Infeasible>(execution.result)
    }

    @Test
    fun `exact native equality should retain algebraic and symbolic coordinate authority`() {
        for (value in listOf(
            """{"root":{"coefficients":["-2","0","1"],"index":2}}""",
            """{"exp":"1"}""", """{"pi":{}}""",
        )) {
            val problem = ProblemJson.default.decodeFromString("""
                {"bools":1,"reals":[{"lower":0,"upper":4}],
                 "factors":[{"exactRealEquality":{"real":0,"value":$value}}]}
            """.trimIndent())
            val result =
                assertIs<SolveResult.Sat>(BacktrackSolver.source(problem).solveSample(BacktrackParams(randomSeed = 0L)))
            assertEquals(0, result.assignment.exactRealValue(0).compareExactly(ExactRealJson.decodeFromString(value)))
            assertTrue(result.assignment.approximateRealValue(0).isFinite())
            assertEquals(true, problem.checkExactRealSample(result.assignment))
        }
    }

    @Test
    fun `native exact sample checking should reject a different symbolic value`() {
        val problem = ProblemJson.default.decodeFromString("""
            {"reals":[{}],"factors":[{"exactRealEquality":{"real":0,"value":{"exp":"1"}}}]}
        """.trimIndent())
        val pi = ExactRealJson.decodeFromString("""{"pi":{}}""")
        val sample = Sample(
            booleanArrayOf(), longArrayOf(), doubleArrayOf(3.141592653589793), symbolicReals = listOf(pi),
        )
        assertEquals(false, problem.checkExactRealSample(sample))
        assertEquals(null, problem.checkExactRealSample(sample, com.eignex.klause.util.ExecutionControl { true }))
    }

    @Test
    fun `symbolic pins should respect the original native real constraints`() {
        val problem = ProblemJson.default.decodeFromString("""
            {"reals":[{"upper":2}],"factors":[{"exactRealEquality":{"real":0,"value":{"exp":"1"}}}]}
        """.trimIndent())
        assertIs<SolveResult.Unsat>(BacktrackSolver.source(problem).solveSample(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `native exact sample checking should reject an uncertified invalid real coordinate`() {
        val problem = ProblemJson.default.decodeFromString("""{"reals":[{}],"factors":[]}""")
        for (invalid in listOf(
            """{"root":{"coefficients":["1","0","1"],"index":1}}""",
            """{"log":"-1"}""",
        )) {
            val sample = Sample(
                booleanArrayOf(),
                longArrayOf(),
                doubleArrayOf(0.0),
                symbolicReals = listOf(ExactRealJson.decodeFromString(invalid)),
            )
            assertEquals(false, problem.checkExactRealSample(sample))
        }
    }
}
