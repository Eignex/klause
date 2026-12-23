package com.eignex.klause.cli
import com.eignex.klause.cli.mode.renderModel
import com.eignex.klause.solution.Sample
import com.eignex.util.numbers.BigFraction
import org.junit.BeforeClass
import java.io.File
import java.util.zip.GZIPOutputStream
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CliModeSmtTest {
    companion object {
        @BeforeClass
        @JvmStatic
        fun initializeFunctionRuntime() {
            functionDescentOutput()
        }

        private fun functionDescentOutput(): String = solveSource(
            ".smt2",
            "(set-option :produce-models true) (declare-const x Real) " +
                "(assert (>= (exp x) 2)) (minimize x) (check-sat) (get-model)",
            "-s", "--param", "nra-work-limit=2500",
        )
    }

    @Test
    fun `SMT inconsistent integer scalar equations should print unsat from the refuted route`() {
        val output = solveSource(
            ".smt2",
            """
            (set-info :smt-lib-version 2.6)
            (set-logic QF_LIA)
            (set-info :source | Leonardo de Moura |)
            (set-info :category "check")
            (set-info :status unsat)
            (set-info :notes |This benchmark is designed to check if the integer DP is complete.|)
            (declare-fun x1 () Int)
            (declare-fun x2 () Int)
            (declare-fun x3 () Int)
            (declare-fun x4 () Int)
            (assert (and (= (+ x1 x2) 8) (= x1 (* 3 x3)) (= x2 (* 6 x4))))
            (check-sat)
            (exit)
            """.trimIndent(),
            "-e", "cp", "-s",
        )

        assertEquals("unsat", output.lineSequence().first())
        assertTrue("; frontendRoutingOutcome=refuted" in output.lines(), output)
        assertFalse("incomplete_nia" in output, output)
    }

    @Test
    fun `SMT function witness should use exact closed value constructors`() {
        val output = solveSource(
            ".smt2",
            "(set-option :produce-models true) (declare-const x Real) " +
                "(assert (= (exp x) 2)) (check-sat) (get-model)",
            "-e", "cp", "-s",
        )

        assertTrue("sat" in output.lines(), output)
        assertTrue("(define-fun x () Real ((_ klause-real log) 2.0))" in output, output)
        assertTrue("; solvePipeline=transcendental-theory" in output.lines(), output)
        assertTrue("; declaredTheoryRoute=transcendental" in output.lines(), output)
    }

    @Test
    fun `SMT zero function work allowance should report unknown without a model`() {
        val output = solveSource(
            ".smt2",
            "(declare-const x Real) (assert (= (exp x) 2)) (check-sat)",
            "-e", "cp", "-s", "--param", "nra-work-limit=0",
        )

        assertTrue("unknown" in output.lines(), output)
        assertFalse("define-fun" in output, output)
        assertTrue("; transcendentalWork=0" in output.lines(), output)
    }

    @Test
    fun `SMT function objectives should not acquire a satisfaction verdict`() {
        val output = solveSource(".smt2", "(declare-const x Real) (minimize (exp x)) (check-sat)", "-e", "cp")

        assertTrue("unknown" in output.lines(), output)
        assertFalse("sat" in output.lines(), output)
        assertFalse("optimizationStatus=optimal" in output, output)
    }

    @Test
    fun `SMT transcendental descent reports an unfinished objective as best found`() {
        val output = functionDescentOutput()

        assertTrue("; optimizationStatus=best-found" in output.lines(), output)
        assertTrue(output.lines().count { it.startsWith("; objective=") } >= 2, output)
    }

    @Test
    fun `SMT quadratic optimum should report an exact incumbent and certified bound`() {
        val output = solveSource(".smt2", "(declare-const x Real) (minimize (* x x)) (check-sat)", "-e", "cp", "-s")

        assertTrue("sat" in output.lines(), output)
        assertTrue("; objective=0.0" in output.lines(), output)
        assertTrue("; objectiveBound=0.0" in output.lines(), output)
        assertTrue("; optimizationStatus=optimal" in output.lines(), output)
        assertTrue("; solvePipeline=quadratic-polynomial" in output.lines(), output)
    }

    @Test
    fun `SMT strict quadratic infimum should retain a feasible model distinct from its bound`() {
        val output = solveSource(
            ".smt2",
            "(declare-const x Real) (assert (> x 0)) (minimize (* x x)) (check-sat)",
            "-e", "cp",
        )

        assertTrue("; optimizationStatus=unattained-infimum" in output.lines(), output)
        assertTrue("; objectiveBound=0.0" in output.lines(), output)
        assertTrue("; objectiveBoundStrict=true" in output.lines(), output)
        assertFalse("; optimizationStatus=optimal" in output.lines(), output)
        assertFalse("(define-fun x () Real 0.0)" in output, output)
    }

    @Test
    fun `SMT strict quadratic maximization should report its nonzero supremum in source direction`() {
        val output = solveSource(
            ".smt2",
            "(declare-const x Real) (assert (> x 0)) (maximize (- 5 (* x x))) (check-sat)",
            "-e", "cp",
        )

        assertTrue("; optimizationStatus=unattained-supremum" in output.lines(), output)
        assertTrue("; objectiveBoundDirection=upper" in output.lines(), output)
        assertTrue("; objectiveBound=5.0" in output.lines(), output)
        assertFalse("; objective=5.0" in output.lines(), output)
    }

    @Test
    fun `SMT quadratic local search should preserve a wide integer objective without optimal status`() {
        val output = solveSource(
            ".smt2",
            "(set-option :produce-models true) (declare-const i Int) " +
                "(assert (= i 100000000000000000000)) (minimize (* i i)) (check-sat) (get-model)",
            "-e", "ls", "-s", "--param", "nia-moves=1",
        )

        assertTrue("; objective=10000000000000000000000000000000000000000.0" in output.lines(), output)
        assertTrue("(define-fun i () Int 100000000000000000000)" in output, output)
        assertTrue("; optimizationStatus=best-found" in output.lines(), output)
        assertTrue("; lsMoves=1" in output.lines(), output)
    }

    @Test
    fun `SMT finite decimals and integral reals should render as exact real terms`() {
        val half = BigFraction.ofLong(2).reciprocal()
        val whole = BigFraction.ofLong(5)
        val sample = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.5, 5.0), listOf(half, whole))

        val model = renderModel(emptyMap(), emptyMap(), mapOf("half" to 0, "whole" to 1), sample)

        assertTrue("(define-fun half () Real (/ 1.0 2.0))" in model, model)
        assertTrue("(define-fun whole () Real 5.0)" in model, model)
    }

    @Test
    fun `SMT model should refuse an uncertified real sample`() {
        val sample = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(2.0 / 3.0))

        assertFailsWith<IllegalArgumentException> {
            renderModel(emptyMap(), emptyMap(), mapOf("x" to 0), sample)
        }
    }

    @Test
    fun `SMT polynomial witnesses should render exact irrational roots under source names`() {
        val output = solveSource(
            ".smt2",
            "(set-option :produce-models true) (declare-const |source x| Real) " +
                "(assert (= (* |source x| |source x|) 2)) " +
                "(assert (> |source x| 0)) (check-sat) (get-model)",
            "-e", "cp",
        )

        assertTrue("sat\n" in output, output)
        assertTrue("(define-fun |source x| () Real (root-obj (+ (- 2) (* 1 (^ x 2))) 2))" in output, output)
    }

    @Test
    fun `SMT nonlinear integer witnesses should retain wide exact values on local search`() {
        val output = solveSource(
            ".smt2",
            "(set-option :produce-models true) (declare-const |source n| Int) " +
                "(declare-const q Int) (assert (= (* q q) 1)) " +
                "(assert (= |source n| 100000000000000000000)) " +
                "(assert (= (* |source n| |source n|) 10000000000000000000000000000000000000000)) " +
                "(check-sat) (get-model)",
            "-e", "ls", "-s",
        )

        assertTrue(output.startsWith("sat\n"), output)
        assertTrue("(define-fun |source n| () Int 100000000000000000000)" in output, output)
        assertTrue("; lsMoves=" in output, output)
        assertTrue("; solvePipeline=nonlinear-integer-theory" in output, output)
    }

    @Test
    fun `SMT incomplete integer candidate exhaustion should publish unknown`() {
        val output = solveSource(
            ".smt2",
            "(declare-const n Int) (assert (= (* n n n) 2)) (check-sat)",
            "-e", "cp", "--param", "nia-candidates=2",
        )

        assertEquals(listOf("unknown", "; fixed work exhausted"), output.trim().lines())
    }

    @Test
    fun `compressed polynomial sources should reopen after rejected linear admission`() {
        val source = File.createTempFile("nra-compressed", ".smt2.gz").apply {
            GZIPOutputStream(outputStream()).writer().use {
                it.write("(declare-const x Real) (assert (= (* x x) 2)) (check-sat)")
            }
            deleteOnExit()
        }

        val output = captureStdout { assertEquals(0, runCli(arrayOf("-e", "cp", source.absolutePath))) }

        assertTrue(output.startsWith("sat\n"), output)
    }

    @Test
    fun `SMT polynomial strict boundaries should be provable unsatisfiable`() {
        val output = solveSource(
            ".smt2",
            "(declare-const x Real) (assert (= (* x x) 2)) (assert (> x 2)) (check-sat)",
            "-e", "cp",
        )

        assertEquals("unsat", output.trim())
    }

    @Test
    fun `SMT polynomial native work exhaustion should report unknown without a witness`() {
        val output = solveSource(
            ".smt2",
            "(declare-const x Real) (assert (= (* x x) 2)) (check-sat)",
            "-e", "cp", "-s", "--param", "nra-work-limit=0",
        )

        assertTrue(output.startsWith("unknown\n"), output)
        assertTrue("; nraWork=0" in output, output)
        assertTrue("; solvePipeline=polynomial-theory" in output, output)
        assertTrue("; declaredTheoryRoute=exact_nra" in output, output)
        assertTrue("; reportedBackend=backtrack" in output, output)
        assertTrue("; frontendLoadMs=" in output, output)
        assertTrue("; frontendRoutingMs=" in output, output)
        assertTrue("; frontendRoutingOutcome=polynomial" in output, output)
        assertTrue("nativeCpPropagationMs=" in output, output)
        assertFalse("define-fun" in output, output)
    }

    @Test
    fun `disabling linear bound proof should not interrupt polynomial source admission`() {
        val output = solveSource(
            ".smt2",
            "(declare-const x Real) (assert (= (* x x) 2)) (check-sat)",
            "--param", "open-bound-proof=false",
        )

        assertTrue(output.startsWith("sat\n"), output)
    }

    @Test
    fun `a product with shared quotient and remainder should reconstruct only declarations without bound proof`() {
        val output = solveSource(
            ".smt2",
            """
            (set-option :produce-models true)
            (declare-const |x value| Int) (declare-const y Int)
            (assert (= |x value| 2)) (assert (= y (+ |x value| 1)))
            (assert (= (* |x value| y) 6))
            (assert (= (div y 2) 1)) (assert (= (mod y 2) 1))
            (check-sat) (get-model)
            """.trimIndent(),
            "-e", "cp", "--param", "open-bound-proof=false",
        )

        assertTrue(output.startsWith("sat\n"), output)
        assertTrue("(define-fun |x value| () Int 2)" in output, output)
        assertTrue("(define-fun y () Int 3)" in output, output)
        assertEquals(2, output.split("(define-fun ").size - 1)
    }

    @Test
    fun `SMT-LIB statistics should include exact theory counters`() {
        val smt = sourceFile(".smt2", "(set-logic QF_LRA)\n(declare-const x Real)\n(assert (<= x 1))\n(check-sat)\n")

        val output = captureStdout { runCli(arrayOf("-s", smt.absolutePath)) }

        assertTrue("; smtTheoryChecks=" in output, output)
        assertTrue("; smtWitnessCandidates=1" in output, output)
        assertEquals("sat", output.lineSequence().first())
        assertTrue("; frontendLoadMs=" in output, output)
        assertTrue("; frontendRoutingMs=" in output, output)
        assertTrue("; frontendRoutingOutcome=open" in output, output)
        assertTrue("; solvePipeline=open-theory" in output, output)
        assertTrue("; declaredTheoryRoute=exact_lra" in output, output)
        assertFalse("; nativeCpRootPropagationMs=" in output, output)
        assertFalse("optimizationStatus=" in output, output)
    }

    @Test
    fun `SMT optimization objectives should use the source direction`() {
        for ((sort, bound) in listOf("Int" to "2", "Real" to "1.5")) {
            for (direction in listOf("minimize", "maximize")) {
                val bounds = if (sort == "Int") {
                    "(assert (>= x (- $bound))) (assert (<= x $bound))"
                } else {
                    """
                    (declare-const y Int)
                    (assert (= (* 2 x) y))
                    (assert (>= y (- 3))) (assert (<= y 3))
                    """.trimIndent()
                }
                val out = solveSource(
                    ".smt2",
                    """
                    (declare-const x $sort)
                    $bounds
                    ($direction x)
                    (check-sat)
                    """.trimIndent(),
                    "-e", "cp",
                )

                val magnitude = if (sort == "Real") "3/2" else bound
                val expected = if (direction == "minimize") "-$magnitude" else magnitude
                assertTrue("sat" in out.lines(), "$sort $direction: $out")
                assertTrue(out.lines().any { it.startsWith("; objective=") }, "$sort $direction: $out")
                assertEquals("; objective=$expected", out.lines().last { it.startsWith("; objective=") }, out)
                assertTrue("; optimizationStatus=optimal" in out.lines(), out)
            }
        }
    }

    @Test
    fun `SMT optimization should report an unbounded descent beside its witness`() {
        val out = solveSource(
            ".smt2",
            "(set-option :produce-models true)\n(declare-const x Int)\n(assert (<= x 9))\n" +
                "(minimize x)\n(check-sat)\n(get-model)\n",
        )

        assertTrue("sat" in out.lines(), out)
        assertTrue("; optimizationStatus=unbounded" in out.lines(), out)
        assertTrue("(define-fun x () Int" in out, out)
    }
}
