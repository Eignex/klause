package com.eignex.klause.cli

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CliModeOpenTheoryTest {
    @Test
    fun `unknown execution parameters should be refused across captured source families`() {
        for (source in listOf(
            "(declare-const b Bool) (assert b)",
            "(declare-const x Real) (assert (> x 0))",
            "(declare-const x Real) (assert (= (* x x) 2))",
            "(declare-const x Int) (assert (= (* x x) 2))",
            "(declare-const x Real) (assert (= (sin x) 0))",
        )) {
            val smt = sourceFile(".smt2", "$source\n(check-sat)")
            var code = -1

            val err = captureStderr {
                code = runCli(arrayOf("-e", "backtrack", "--param", "unknown=1", smt.absolutePath))
            }

            assertEquals(2, code, err)
            assertTrue("unknown" in err, err)
        }
    }

    @Test
    fun `a zero node allowance should retain an open root witness and report its ledger`() {
        val out = solveSource(
            ".smt2",
            "(declare-const x Real) (assert (> x 0)) (check-sat)",
            "-s", "-e", "backtrack", "--param", "node-limit=0",
        )

        assertEquals("sat", out.lines().first())
        assertTrue("; nodeBudgetLimit=0" in out, out)
        assertTrue("; nodeBudgetSpent=0" in out, out)
    }

    @Test
    fun `fixed parallel selection should be rejected across source families`() {
        val sources = listOf(
            "(declare-const b Bool) (assert b)",
            "(declare-const x Real) (assert (> x 0))",
            "(declare-const x Real) (assert (= (* x x) 2))",
            "(declare-const x Int) (assert (= (* x x) 2))",
            "(declare-const x Real) (assert (= (sin x) 0))",
        ).map { ".smt2" to it } + (".mps" to (
            "NAME T\nROWS\n N COST\n G LOWER\nCOLUMNS\n" +
                " MARKER 'MARKER' 'INTORG'\n X COST 1 LOWER 1\n MARKER 'MARKER' 'INTEND'\n" +
                "RHS\n RHS1 LOWER 1\nENDATA\n"
            ))
        for ((extension, source) in sources) {
            val smt = sourceFile(extension, if (extension == ".smt2") "$source\n(check-sat)" else source)
            var code = -1

            val err = captureStderr { code = runCli(arrayOf("-e", "fixed", "-p", "2", smt.absolutePath)) }

            assertEquals(2, code, err)
            assertTrue("single-core" in err, err)
        }
    }

    @Test
    fun `an open theory optimum should report its incumbent under all-solutions`() {
        val out = solveSource(
            ".mps",
            "NAME          T\nROWS\n N  COST\n G  R1\nCOLUMNS\n" +
                "    MARKER                 'MARKER'                 'INTORG'\n" +
                "    x  COST  1.0   R1  1.0\n" +
                "    MARKER                 'MARKER'                 'INTEND'\n" +
                "RHS\n    RHS  R1  2.0\nBOUNDS\n LI BND  x  0\nENDATA\n",
            "-a", "-s", "--exact", "-t", "10000",
        )

        assertFalse("openTheoryChecks=0" in out, out)
        assertTrue("v x=2" in out, out)
    }

    @Test
    fun `an open theory satisfaction model should report unknown for all-solutions`() {
        val out = solveSource(
            ".smt2",
            """
            (declare-const x Int)
            (assert (>= x 5))
            (check-sat)
            """.trimIndent(),
            "-a",
        )

        assertEquals("unknown", out.lines().first(), out)
    }

    @Test
    fun `open branching policies should reach the same verdict and an unknown one should be refused`() {
        val smt = sourceFile(
            ".smt2",
            """
            (declare-const x Int)
            (declare-const p Bool)
            (declare-const q Bool)
            (assert (>= x 5))
            (assert (or p q))
            (assert (or (not p) (not q)))
            (check-sat)
            """.trimIndent(),
        )

        val activity = captureStdout {
            assertEquals(0, runCli(arrayOf("--param", "open-branching=activity", smt.absolutePath)))
        }
        val sourceOrder = captureStdout {
            assertEquals(0, runCli(arrayOf("--param", "open-branching=source-order", smt.absolutePath)))
        }
        val automatic = captureStdout {
            assertEquals(0, runCli(arrayOf("--param", "open-branching=auto", smt.absolutePath)))
        }
        var code = -1
        val err = captureStderr {
            code = runCli(arrayOf("--param", "open-branching=nope", smt.absolutePath))
        }

        assertEquals("sat", activity.lines().firstOrNull(), activity)
        assertEquals("sat", sourceOrder.lines().firstOrNull(), sourceOrder)
        assertEquals("sat", automatic.lines().firstOrNull(), automatic)
        assertEquals(2, code, err)
        assertTrue("open-branching" in err, err)
    }

    @Test
    fun `an open theory shared decision limit should name the cause and print counters`() {
        val out = solveSource(
            ".smt2",
            """
            (declare-const x Int)
            (declare-const b Bool)
            (assert (>= x 5))
            (check-sat)
            """.trimIndent(),
            "-s", "-e", "backtrack", "--param", "max-decisions=0",
        )

        assertTrue(out.lines().firstOrNull() == "unknown", out)
        assertTrue("; fixed work exhausted" in out, out)
        assertTrue("; openBoolDecisions=0" in out, out)
    }

    @Test
    fun `an open SMT objective over a continuous column should be searched by local search`() {
        val out = solveSource(
            ".smt2",
            """
            (set-logic QF_LIRA)
            (declare-const x Int)
            (declare-const y Real)
            (assert (>= x 3))
            (assert (>= y (to_real x)))
            (minimize y)
            (check-sat)
            """.trimIndent(),
            "-e", "ls", "--param", "node-limit=100",
        )

        assertTrue("sat" in out.lines(), out)
    }

    @Test
    fun `constant SMT sources should execute with ALNS`() {
        for ((source, expected) in listOf(
            "" to "sat",
            "(assert (= 0.0 0.0))" to "sat",
            "(assert (= 0.0 1.0))" to "unsat",
        )) {
            val out = solveSource(".smt2", "$source\n(check-sat)", "-e", "alns")

            assertEquals(expected, out.lines().first(), out)
        }
    }

    @Test
    fun `alns should search an open model with exact source completion`() {
        var code = -1
        val out = captureStdout {
            code = runCli(arrayOf("-e", "alns", "--param", "max-flips=30", openSmt().absolutePath))
        }

        assertEquals(0, code, out)
        assertEquals("sat", out.lines().first(), out)
        assertTrue("(define-fun x () Int" in out, out)
        assertTrue("(define-fun y () Int" in out, out)
    }

    @Test
    fun `bounded SMT mixed model should preserve a nonterminating rational witness`() {
        val out = solveSource(
            ".smt2",
            """(set-option :produce-models true)
(set-logic QF_LIRA)
(declare-const x Real) (declare-const y Int) (assert (= (* 3 x) y)) (assert (> y 1)) (assert (< y 4)) (assert (distinct x 1))
(check-sat)
(get-model)
""",
        )

        assertEquals("sat", out.lines().firstOrNull(), out)
        assertTrue("(define-fun y () Int 2)" in out, out)
        assertTrue("(define-fun x () Real (/ 2.0 3.0))" in out, out)
        assertFalse("0.6666666666666666" in out, out)
    }

    private fun openSmt(): File = sourceFile(
        ".smt2",
        """
        (set-option :produce-models true)
        (declare-const x Int)
        (declare-const y Int)
        (assert (<= (+ (* 2 x) y) 3))
        (check-sat)
        (get-model)
        """.trimIndent(),
    )
}
