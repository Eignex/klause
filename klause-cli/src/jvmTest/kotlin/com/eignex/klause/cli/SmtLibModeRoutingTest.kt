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
    fun `a session should lead single-query arithmetic and bitvector scripts under session prescan`() {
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
            (set-option :produce-unsat-cores true)
            (set-option :produce-unsat-cores false)
            (set-option :reproducible-resource-limit 10)
            (set-option :reproducible-resource-limit 0)
            (declare-const p Bool)
            (assert p)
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

            assertEquals(SmtScriptSessionKind.LED_SINGLE_QUERY, prescan.kind, script)
            assertEquals(SmtSessionUse.LEAD, sessionUse(RunContext(), prescan), script)
            assertTrue(prescan.reachedEnd, script)
            assertFalse(prescan.parseError, script)
        }
    }

    @Test
    fun `single-query UF array and datatype scripts stay on incremental session under session prescan`() {
        val scripts = listOf(
            """
            (set-logic QF_UFLIA)
            (declare-fun f (Int) Int)
            (declare-const a Int)
            (assert (= (f a) 3))
            (check-sat)
            """,
            """
            (set-logic QF_AX)
            (declare-const a (Array Int Int))
            (assert (= (select a 0) 1))
            (check-sat)
            """,
            """
            (declare-datatype Option ((none) (some (val Int))))
            (declare-const o Option)
            (assert ((_ is some) o))
            (check-sat)
            """,
            """
            (declare-fun f (Int) Int)
            (declare-const x Int)
            (assert (= (f x) 5))
            (check-sat)
            """,
            """
            (set-logic QF_AUFBV)
            (declare-fun f ((_ BitVec 8)) (_ BitVec 8))
            (declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
            (assert (= (f (select a #x00)) #x03))
            (check-sat)
            """,
            """
            (set-logic QF_ABV)
            (declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
            (push 1)
            (assert (= (select a #x00) #x01))
            (check-sat)
            (pop 1)
            """,
            """
            (set-logic QF_UFDTBV)
            (declare-datatype Box ((box (v (_ BitVec 4)))))
            (declare-const b Box)
            (assert (= (v b) #x5))
            (check-sat)
            """,
            """
            (set-logic QF_UFDTNIA)
            (declare-datatype Box ((box (v Int))))
            (declare-const b Box)
            (assert (= (* (v b) (v b)) 9))
            (check-sat)
            """,
            """
            (set-logic QF_AUFNIA)
            (declare-const a (Array Int Int))
            (declare-const x Int)
            (assert (= (select a x) (* x x)))
            (check-sat)
            """,
            """
            (set-logic QF_UFNIA)
            (declare-fun f (Int) Int)
            (declare-const x Int)
            (assert (= (f (* x x)) 1))
            (check-sat)
            """,
            """
            (set-logic QF_ANIA)
            (declare-const a (Array Int Int))
            (declare-const x Int)
            (assert (= (select a 0) (* x x)))
            (check-sat)
            """,
        )

        for (script in scripts) {
            val prescan = prescanSession(SExprReader(script.trimIndent()))

            assertEquals(SmtScriptSessionKind.INCREMENTAL, prescan.kind, script)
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
    fun `unsat-core unsat-assumption and reproducible-resource-limit options stay incremental`() {
        val scripts = listOf(
            """
            (set-option :produce-unsat-cores true)
            (declare-const x Int)
            (assert (! (> x 0) :named a))
            (check-sat)
            (get-unsat-core)
            """,
            """
            (set-option :produce-unsat-assumptions true)
            (declare-const x Int)
            (assert (> x 0))
            (check-sat-assuming ((< x 0)))
            (get-unsat-assumptions)
            """,
            """
            (set-option :produce-unsat-cores true)
            (set-logic QF_LIA)
            (set-option :produce-unsat-cores false)
            (check-sat)
            """,
            """
            (set-logic)
            (set-option :produce-unsat-cores true)
            (check-sat)
            """,
            """
            (set-option :reproducible-resource-limit 50)
            (declare-const x Int)
            (assert (> x 0))
            (check-sat)
            """,
        )

        for (script in scripts) {
            val prescan = prescanSession(SExprReader(script.trimIndent()))

            assertEquals(SmtScriptSessionKind.INCREMENTAL, prescan.kind, script)
            assertFalse(prescan.parseError, script)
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
    fun `a chosen search should skip only a leading session`() {
        val single = prescanSession(SExprReader("(declare-const p Bool)(check-sat)"))
        val stacked = prescanSession(SExprReader("(push 1)(check-sat)"))

        for (options in listOf(CliOptions(engine = "cp"), CliOptions(freeSearch = true), CliOptions(lp = "off"))) {
            assertEquals(SmtSessionUse.NONE, sessionUse(RunContext(options), single), "$options")
            assertEquals(SmtSessionUse.PERSIST, sessionUse(RunContext(options), stacked), "$options")
        }
    }

    @Test
    fun `caller bounds on undeclared integers should hold in every script`() {
        for (scope in listOf("", "(push 1)")) {
            val output = solveSource(
                ".smt2", "(declare-const x Int) $scope (assert (> x 3)) (check-sat)", "--unbounded-int-hi", "3",
            )

            assertTrue("unsat" in output.lines(), output)
        }
    }

    @Test
    fun `asking for several solutions should leave only a satisfaction query to the portfolio`() {
        val satisfaction = prescanSession(SExprReader("(declare-const p Bool)(check-sat)"))
        val optimization = prescanSession(SExprReader("(declare-const x Int)(assert (> x 1))(minimize x)(check-sat)"))

        for (options in listOf(CliOptions(allSolutions = true), CliOptions(solutionCap = 3L))) {
            val context = RunContext(options)

            assertEquals(SmtSessionUse.NONE, sessionUse(context, satisfaction), "$options")
            assertEquals(SmtSessionUse.LEAD, sessionUse(context, optimization), "$options")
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
    fun `the portfolio should decide a single query that its leading session cannot`() {
        // The root is irrational and a session has rational models only, so it runs into its limits.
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
