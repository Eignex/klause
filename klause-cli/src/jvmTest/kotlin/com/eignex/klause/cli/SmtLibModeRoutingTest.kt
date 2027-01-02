package com.eignex.klause.cli

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.mode.SmtScriptSessionKind
import com.eignex.klause.cli.mode.SmtSessionUse
import com.eignex.klause.cli.mode.prescanSession
import com.eignex.klause.cli.mode.sessionUse
import com.eignex.klause.formats.smtlib.SExprReader
import com.eignex.klause.util.ExecutionControl
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SmtLibModeRoutingTest {
    @Test
    fun `a session should open every arithmetic and bitvector script with one check`() {
        val scripts = listOf(
            """
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert (> x 0))
            (check-sat)
            (get-model)
            (exit)
            """,
            """
            (set-logic QF_BV)
            (declare-const a (_ BitVec 8))
            (assert (= (bvadd a #x01) #x03))
            (check-sat)
            """,
            """
            (set-logic QF_ABV)
            (declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
            (assert (= (select a #x00) #x01))
            (check-sat)
            """,
            """
            (set-logic QF_NIA)
            (declare-const x Int)
            (assert (= (* x x) 4))
            (check-sat)
            """,
            """
            (set-logic QF_NRA)
            (declare-const x Real)
            (assert (= (* x x) 2.0))
            (check-sat)
            """,
            """
            (declare-const x Int)
            (assert (> x 1))
            (minimize x)
            (check-sat)
            """,
            """
            (set-option :produce-unsat-cores true)
            (set-option :produce-unsat-cores false)
            (set-option :reproducible-resource-limit 10)
            (set-option :reproducible-resource-limit 0)
            (declare-const p Bool)
            (assert p)
            (check-sat)
            """,
            """
            (set-logic QF_AUFDTLIA)
            (declare-sort S 0)
            (declare-datatype Pair ((pair (first Int))))
            (declare-fun f (S) Int)
            (declare-const a (Array Int Int))
            (declare-const s S)
            (assert (= (select a 0) (f s) (first (pair 1))))
            (check-sat)
            """,
            """
            (declare-const p Bool)
            (assert p)
            (check-sat)
            (exit)
            (push 1)
            (check-sat)
            """,
        )

        for (script in scripts) {
            val prescan = prescanSession(SExprReader(script.trimIndent()))

            assertEquals(SmtScriptSessionKind.SINGLE_QUERY, prescan.kind, script)
            assertEquals(SmtSessionUse.OPEN, sessionUse(RunContext(), prescan), script)
            assertTrue(prescan.reachedEnd, script)
            assertFalse(prescan.parseError, script)
        }
    }

    @Test
    fun `multi-query stack and reset commands stay on incremental session and stop prescan early`() {
        val cases = listOf(
            "(declare-const x Int)(push 1)(assert (> x 0))(check-sat)(pop 1)" to 2,
            "(declare-const x Int)(pop 1)(check-sat)" to 2,
            "(declare-const x Int)(check-sat)(reset)(declare-const y Int)(check-sat)" to 3,
            "(declare-const x Int)(assert (> x 0))(reset-assertions)(check-sat)" to 3,
            "(declare-const x Int)(check-sat)(assert (> x 0))(check-sat)(get-model)" to 4,
            "(declare-const x Int)(check-sat)(check-sat-assuming ((> x 0)))" to 3,
        )

        for ((script, expectedBuffered) in cases) {
            val prescan = prescanSession(SExprReader(script))

            assertEquals(SmtScriptSessionKind.INCREMENTAL, prescan.kind, script)
            assertFalse(prescan.reachedEnd, script)
            assertFalse(prescan.parseError, script)
            assertEquals(expectedBuffered, prescan.buffered.size, script)
        }
    }

    @Test
    fun `a session should persist for scripts of several checks and for streamed scripts`() {
        val stacked = prescanSession(SExprReader("(declare-const x Int)(push 1)(assert (> x 0))(check-sat)(pop 1)"))

        assertEquals(SmtSessionUse.PERSIST, sessionUse(RunContext(), stacked))
        assertEquals(SmtSessionUse.PERSIST, sessionUse(RunContext(), prescan = null))
    }

    @Test
    fun `options about the portfolio should keep every script out of a session`() {
        val scripts = listOf("(check-sat)", "(push 1)(check-sat)").map { prescanSession(SExprReader(it)) }
        val portfolioRuns = listOf(
            CliOptions(presolve = "off"),
            CliOptions(tuningOverrides = listOf("bnb.polish-max-rounds=6")),
            CliOptions(engineParams = listOf("max-flips=12")),
            CliOptions(engine = "fixed", parallel = 2),
            CliOptions(reproducible = true, parallel = 2),
        )

        for (options in portfolioRuns) {
            for (prescan in scripts) {
                assertEquals(SmtSessionUse.NONE, sessionUse(RunContext(options), prescan), "$options")
            }
        }
    }

    @Test
    fun `a chosen search should leave the session a script of several checks`() {
        val stacked = prescanSession(SExprReader("(push 1)(check-sat)"))

        for (options in listOf(CliOptions(engine = "cp"), CliOptions(freeSearch = true), CliOptions(lp = "off"))) {
            assertEquals(SmtSessionUse.PERSIST, sessionUse(RunContext(options), stacked), "$options")
        }
    }

    @Test
    fun `a chosen search should run without an opening session`() {
        val single = prescanSession(SExprReader("(declare-const x Int)(assert (> x 1))(minimize x)(check-sat)"))
        val chosen = listOf(
            CliOptions(engine = "cp"),
            CliOptions(freeSearch = true),
            CliOptions(lp = "off"),
            CliOptions(engineParams = listOf("source-arm=false")),
        )

        for (options in chosen) {
            assertEquals(SmtSessionUse.NONE, sessionUse(RunContext(options), single), "$options")
        }
    }

    @Test
    fun `an optimization script should report the same optimum when all solutions are asked for`() {
        val script = "(declare-const x Int) (assert (or (>= x 5) (= x 3))) (minimize x) (check-sat) (get-objectives)"

        for (args in listOf(emptyArray<String>(), arrayOf("-a"))) {
            val replies = solveSource(".smt2", script, *args).trim().lines().filterNot { it.startsWith(";") }

            assertEquals(listOf("sat", "(objectives (x 3))"), replies)
        }
    }

    @Test
    fun `a numerical run should accept a real gap within the default tolerance`() {
        val script = "(declare-const x Real) (declare-const y Real) (assert (>= (+ x y) 1.0)) " +
            "(assert (<= (+ x y) 0.99999995)) (check-sat)"

        for ((args, verdict) in listOf(emptyArray<String>() to "unsat", arrayOf("--numerical") to "sat")) {
            val replies = solveSource(".smt2", script, *args).trim().lines().filterNot { it.startsWith(";") }

            assertEquals(listOf(verdict), replies)
        }
    }

    @Test
    fun `a numerical run should keep the tolerance of a real equality that fixes a factor`() {
        val script = "(declare-const x Real) (assert (= x 0.0)) (assert (= (* 100000000.0 x) 1.0)) (check-sat)"

        val replies = solveSource(".smt2", script, "--numerical").trim().lines().filterNot { it.startsWith(";") }

        assertEquals(listOf("sat"), replies)
    }

    @Test
    fun `a numerical run should not judge a real relation that its tolerance leaves open`() {
        val answers = mapOf(
            "(= (- x x) 0.00000001)" to null,
            "(or false (not (= (- x x) 0.0000005)))" to null,
            "(< (- x x) 0.00000095)" to null,
            "(distinct (- x x) 0.0000005)" to null,
            "(or false (distinct x (+ x 1.0) (+ x 0.0000005)))" to null,
            "(= (to_real n) 0.00000001)" to null,
            "(= (to_real n) 0.5)" to "unsat",
            "(< (- x x) 0.5)" to "sat",
            "(= (- x x) 0.5)" to "unsat",
        )

        for ((formula, answer) in answers) {
            val script = "(declare-const x Real) (declare-const n Int) (assert $formula) (check-sat)"
            val replies = solveSource(".smt2", script, "--numerical").trim().lines()

            assertEquals(answer, replies.find { it == "sat" || it == "unsat" }, formula)
        }
    }

    @Test
    fun `a numerical run should decline reals beside theories that need them exact`() {
        val scripts = listOf(
            "(declare-const x Real) (declare-const y Real) (declare-fun f (Real) Bool) " +
                "(assert (= x y)) (assert (f x)) (assert (not (f y))) (check-sat)",
            "(declare-const x Real) (declare-const b (_ BitVec 1)) (assert (= b #b1)) (assert (= x 1.0)) (check-sat)",
        )

        for (script in scripts) {
            val replies = solveSource(".smt2", script, "--numerical").trim().lines()

            assertTrue(replies.none { it == "sat" || it == "unsat" }, "$replies")
        }
    }

    @Test
    fun `the portfolio should decide a single query that its session cannot`() {
        // The root is irrational and a session has rational models only, so it proves nothing.
        val output = solveSource(
            ".smt2", "(declare-const x Real) (assert (= (* x x) 2.0)) (assert (< 1.0 x 2.0)) (check-sat)", "-p", "1",
        )

        assertEquals("sat", output.trim())
    }

    @Test
    fun `prescan marks syntax errors and respects logical cancellation`() {
        val malformed = prescanSession(SExprReader("(echo \"ok\") )"))

        assertEquals(SmtScriptSessionKind.INCREMENTAL, malformed.kind)
        assertTrue(malformed.parseError)
        assertEquals(1, malformed.buffered.size)

        var polls = 0
        val stopAfterTwo = ExecutionControl { ++polls > 2 }
        assertFailsWith<CancellationException> {
            prescanSession(
                SExprReader("(declare-const a Int)(declare-const b Int)(declare-const c Int)(check-sat)"),
                stopAfterTwo,
            )
        }
    }
}
