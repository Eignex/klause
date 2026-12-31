package com.eignex.klause.bench.metric

import com.eignex.klause.bench.catalog.Format
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SolverInvocationProtocolTest {
    @Test
    fun `a MiniZinc objective should retain its native numeric and exact coordinates`() {
        val lines = "% objective=1.0000000999999998\n" +
            "_objective = 1.0000000999999998;\n% klause-exact: _objective = 10000001/10000000;\n----------\n" +
            "% objective=2.0\n_objective = 2.0;\n% klause-exact: _objective = 2;"

        val result = SolverInvocation.invoke(
            listOf("sh", "-c", "printf '%s\\n' '$lines'"),
            SolverInvocation.Dialect.MINIZINC,
        )

        assertEquals(1.0000000999999998, result.objective)
        assertEquals("10000001/10000000", result.exactObjective)
    }

    @Test
    fun `portfolio diagnostics should survive protocol parsing`() {
        val diagnostic = """{"armId":7,"phase":"slice","message":"row \"R\"\u000aarm failure"}"""
        for (dialect in SolverInvocation.Dialect.entries) {
            val lines = when (dialect) {
                SolverInvocation.Dialect.MINIZINC -> "%%%mzn-stat: armFailure.failed=$diagnostic\n----------"
                SolverInvocation.Dialect.PB_COMPETITION -> "c armFailure.failed=$diagnostic\ns SATISFIABLE"
                SolverInvocation.Dialect.SMT_LIB -> "; armFailure.failed=$diagnostic\nsat"
            }

            val result = SolverInvocation.invoke(listOf("sh", "-c", "printf '%s\\n' '$lines'"), dialect)

            assertEquals(true, result.feasible)
            assertEquals(diagnostic, result.stats["armFailure.failed"])
        }
    }

    @Test
    fun `objective precision should survive parsing for each protocol`() {
        val objectives = listOf("9223372036854775808", "9007199254740993", "1/3", "-1/3", "1e400")
        for (dialect in SolverInvocation.Dialect.entries) {
            for (objective in objectives) {
                val lines = when (dialect) {
                    SolverInvocation.Dialect.MINIZINC -> "_objective = $objective;\n----------\n=========="
                    SolverInvocation.Dialect.PB_COMPETITION -> "o $objective\ns OPTIMUM FOUND"
                    SolverInvocation.Dialect.SMT_LIB -> "; objective=$objective\nsat\n; optimizationStatus=optimal"
                }
                val result = SolverInvocation.invoke(listOf("sh", "-c", "printf '%s\\n' '$lines'"), dialect)

                assertEquals(ExactObjective.parse(objective).toString(), result.exactObjective)
                assertEquals(true, result.feasible)
                assertTrue(result.proven)
            }
        }
    }

    @Test
    fun `a symbolic source objective should survive PB protocol parsing`() {
        val lines = "o 1\no exp(2)\ns OPTIMUM FOUND"

        val result = SolverInvocation.invoke(listOf("sh", "-c", "printf '%s\\n' '$lines'"),
            SolverInvocation.Dialect.PB_COMPETITION, captureSourceObjectives = true)

        assertEquals("exp(2)", result.stats["reportedObjective"])
        assertEquals(null, result.objective)
        assertEquals(null, result.exactObjective)
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `an unbounded source should record a proven unbounded verdict`(captureSourceObjectives: Boolean) {
        val lines = listOf("o 0", "v x0=0", "s UNBOUNDED").joinToString("\n", postfix = "\n")

        val result = SolverInvocation.invoke(
            listOf("fake"),
            SolverInvocation.Dialect.PB_COMPETITION,
            captureSourceObjectives = captureSourceObjectives,
            startProcess = { SolverInvocationFakeProcess("".byteInputStream(), stdout = lines) },
        )

        assertEquals(true, result.feasible)
        assertEquals("unbounded", result.stats["optimizationStatus"])
        assertTrue(result.proven)
    }

    @Test
    fun `a MiniZinc UNSATISFIABLE verdict should be a proof of infeasibility`() {
        val r = SolverInvocation.invoke(
            listOf("sh", "-c", "echo '=====UNSATISFIABLE====='; echo '%%%mzn-core: [x > 8, x < 3]'"),
            SolverInvocation.Dialect.MINIZINC,
        )

        assertEquals(listOf(false, true), listOf(r.feasible, r.proven))
    }

    @Test
    fun `a MiniZinc satisfaction solution without completion line should record feasible without proven`() {
        val r = SolverInvocation.invoke(
            listOf("fake"),
            SolverInvocation.Dialect.MINIZINC,
            startProcess = { SolverInvocationFakeProcess("".byteInputStream(), stdout = "x = 1;\n----------\n") },
        )

        assertEquals(listOf(true, false), listOf(r.feasible, r.proven))
        assertNull(r.objective)
        assertNull(r.exactObjective)
        assertNotNull(r.timeToBestMs)
        assertEquals(r.timeToBestMs, r.timeToFirstFeasibleMs)
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `a MiniZinc UNBOUNDED verdict should record a proven unbounded verdict`(
        withIncumbent: Boolean,
    ) {
        val lines = if (withIncumbent) {
            listOf("_objective = 0.0;", "----------", "=====UNBOUNDED=====")
        } else {
            listOf("=====UNBOUNDED=====")
        }
        val result = SolverInvocation.invoke(
            listOf("fake"),
            SolverInvocation.Dialect.MINIZINC,
            startProcess = {
                SolverInvocationFakeProcess("".byteInputStream(), stdout = lines.joinToString("\n", postfix = "\n"))
            },
        )

        assertEquals(true, result.feasible)
        assertEquals("unbounded", result.stats["optimizationStatus"])
        assertTrue(result.proven)
    }

    @Test
    fun `a MiniZinc UNBOUNDED verdict should retain the last incumbent objective`() {
        val lines = listOf("_objective = 0.0;", "----------", "=====UNBOUNDED=====")
        val result = SolverInvocation.invoke(
            listOf("fake"),
            SolverInvocation.Dialect.MINIZINC,
            startProcess = {
                SolverInvocationFakeProcess("".byteInputStream(), stdout = lines.joinToString("\n", postfix = "\n"))
            },
        )

        assertEquals(0.0, result.objective)
        assertEquals("0", result.exactObjective)
    }

    @Test
    fun `flattening infeasibility should retain wall clock without an incumbent time`() {
        val r = SolverInvocation.invoke(
            listOf("sh", "-c", "printf '%s\\n' '%%%mzn-stat: flatTime=0.14' '=====UNSATISFIABLE====='"),
            SolverInvocation.Dialect.MINIZINC,
        )

        assertTrue(assertNotNull(r.elapsedMs) >= 0)
        assertNull(r.timeToBestMs)
        assertNull(r.timeToFirstFeasibleMs)
        assertNull(r.stats["solveTime"])
    }

    @Test
    fun `a rational competition objective should retain incumbent and optimum status`() {
        val r = SolverInvocation.invoke(
            listOf("sh", "-c", "printf '%s\\n' 'o -1/3' 's OPTIMUM FOUND'"),
            SolverInvocation.Dialect.PB_COMPETITION,
        )

        assertTrue(r.feasible == true)
        assertTrue(r.proven)
        assertEquals(-1.0 / 3.0, r.objective)
        assertNotNull(r.timeToBestMs)
        assertEquals(SolverOutput.Text("o -1/3\ns OPTIMUM FOUND\n"), r.stdout)
    }

    @Test
    fun `an SMT optimum should require explicit status and a finite objective`() {
        val r = SolverInvocation.invoke(
            listOf("sh", "-c", "printf '%s\\n' '; objective=9' '; objective=7' 'sat' '; optimizationStatus=optimal'"),
            SolverInvocation.Dialect.SMT_LIB,
        )

        assertEquals(true, r.feasible)
        assertEquals(7.0, r.objective)
        assertTrue(r.proven)
        assertNotNull(r.timeToBestMs)
        assertNotNull(r.timeToFirstFeasibleMs)
    }

    @Test
    fun `SMT partial objectives should remain distinct from proved verdicts`() {
        for (status in listOf("best-found", "unknown", "satisfiable", "unrecognized")) {
            val stdout = listOf("; objective=-1/3", "sat", "; optimizationStatus=$status")
                .joinToString("\n", postfix = "\n")
            val r = SolverInvocation.invoke(
                listOf("fake"),
                SolverInvocation.Dialect.SMT_LIB,
                startProcess = { SolverInvocationFakeProcess("".byteInputStream(), stdout = stdout) },
            )

            assertEquals(true, r.feasible, status)
            assertEquals(-1.0 / 3.0, r.objective, status)
            assertFalse(r.proven, status)
            assertEquals(status, r.stats["optimizationStatus"])
        }
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `an SMT unbounded verdict should record a proven unbounded verdict`(withObjective: Boolean) {
        val lines = if (withObjective) {
            listOf("; objective=-1/3", "sat", "; optimizationStatus=unbounded")
        } else {
            listOf("sat", "; optimizationStatus=unbounded")
        }
        val stdout = lines.joinToString("\n", postfix = "\n")

        val result = SolverInvocation.invoke(
            listOf("fake"),
            SolverInvocation.Dialect.SMT_LIB,
            startProcess = { SolverInvocationFakeProcess("".byteInputStream(), stdout = stdout) },
        )

        assertEquals(true, result.feasible)
        assertEquals("unbounded", result.stats["optimizationStatus"])
        assertTrue(result.proven)
    }

    @ParameterizedTest
    @ValueSource(strings = ["optimal", "unbounded"])
    fun `SMT optimization metadata alone should not prove a verdict`(status: String) {
        val r = SolverInvocation.invoke(
            listOf("fake"),
            SolverInvocation.Dialect.SMT_LIB,
            startProcess = {
                SolverInvocationFakeProcess(
                    "".byteInputStream(),
                    stdout = "; objective=7\n; optimizationStatus=$status\n",
                )
            },
        )

        assertEquals(7.0, r.objective)
        assertFalse(r.proven)
    }

    @Test
    fun `SMT malformed objectives should receive no optimum credit`() {
        for (objective in listOf("", "NaN", "Infinity", "1/0")) {
            val r = SolverInvocation.invoke(
                listOf("sh", "-c", "printf '%s\\n' '; objective=$objective' 'sat' '; optimizationStatus=optimal'"),
                SolverInvocation.Dialect.SMT_LIB,
            )

            assertEquals(true, r.feasible, objective)
            assertNull(r.objective, objective)
            assertFalse(r.proven, objective)
        }
    }

    @Test
    fun `SMT unsat should retain its infeasibility proof`() {
        val r = SolverInvocation.invoke(
            listOf("sh", "-c", "printf '%s\\n' 'unsat' '; optimizationStatus=unsatisfiable'"),
            SolverInvocation.Dialect.SMT_LIB,
        )

        assertEquals(false, r.feasible)
        assertNull(r.objective)
        assertTrue(r.proven)
    }

    @ParameterizedTest
    @ValueSource(strings = ["unsat", "unknown", "sat"])
    fun `the latest SMT response replaces earlier feasibility and optimization claims`(status: String) {
        val result = SolverInvocation.invoke(listOf("fake"), SolverInvocation.Dialect.SMT_LIB,
            startProcess = {
                SolverInvocationFakeProcess("".byteInputStream(),
                    stdout = "; objective=7\nsat\n; optimizationStatus=optimal\n$status\n")
            })

        assertEquals(when (status) {
            "sat" -> true
            "unsat" -> false
            else -> null
        }, result.feasible)
        assertEquals(status == "unsat", result.proven)
        assertNull(result.objective)
        assertNull(result.exactObjective)
        assertEquals("2", result.stats["smtQueryResponses"])
        assertNull(result.stats["optimizationStatus"])
        assertNull(result.stats["objective"])
    }

    @ParameterizedTest
    @ValueSource(strings = ["x\nunsat\ny", "x\n; objective=7\n; optimizationStatus=optimal\ny",
        "x\runsat\ry", "x\r\n; objective=7\r\n; optimizationStatus=optimal\r\ny"])
    fun `quoted SMT model names cannot fabricate verdicts or optimization observations`(name: String) {
        val model = "((define-fun |$name| () Int 3))"
        val result = SolverInvocation.invoke(listOf("fake"), SolverInvocation.Dialect.SMT_LIB,
            startProcess = { SolverInvocationFakeProcess("".byteInputStream(), stdout = "sat\n$model\n") })

        assertEquals(true, result.feasible)
        assertFalse(result.proven)
        assertNull(result.objective)
        assertNull(result.stats["optimizationStatus"])
        assertEquals("1", result.stats["smtQueryResponses"])
        assertEquals(SolverOutput.Text("sat\n$model\n"), result.stdout)
        assertEquals(model, SolveEvidence.finalWitness(Format.SMTLIB, result.stdout))
    }

    @Test
    fun `competition objectives should parse decimal exponent and large finite fractions`() {
        val huge = "1" + "0".repeat(400)
        val cases = listOf("-2.5" to -2.5, "1e2" to 100.0, "+1/-4" to -0.25, "$huge/$huge" to 1.0)

        cases.forEach { (source, expected) ->
            assertEquals(expected, SolverInvocation.parsePbObjective(source), source)
        }
    }

    @Test
    fun `competition objectives should reject malformed and nonfinite fractions`() {
        val cases = listOf("1/0", "1//2", "1.0/2", "NaN", "Infinity", "1e999", "1${"0".repeat(400)}/1")

        cases.forEach { source ->
            assertNull(SolverInvocation.parsePbObjective(source), source)
        }
    }
}
