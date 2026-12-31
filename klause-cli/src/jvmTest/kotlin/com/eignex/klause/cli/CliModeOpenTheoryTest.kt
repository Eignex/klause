package com.eignex.klause.cli

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CliModeOpenTheoryTest {
    @Test
    fun `an unknown solver parameter should be named in the CLI error`() {
        val smt = sourceFile(".smt2", "(declare-const x Real) (assert (> x 0)) (check-sat)")

        val err = refusedCli("-e", "backtrack", "--param", "unknown-knob=1", smt.absolutePath)

        assertTrue("unknown-knob" in err, err)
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

            val err = refusedCli("-e", "fixed", "-p", "2", smt.absolutePath)

            assertTrue("single-core" in err, err)
        }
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
    fun `alns should search an open model with exact source completion`() {
        val out = acceptedCli("-e", "alns", "--param", "max-flips=30", openSmt().absolutePath)

        assertEquals("sat", out.lines().first(), out)
        assertMentions(out, "(define-fun x () Int", "(define-fun y () Int")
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
        assertMentions(out, "(define-fun y () Int 2)", "(define-fun x () Real (/ 2.0 3.0))")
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
