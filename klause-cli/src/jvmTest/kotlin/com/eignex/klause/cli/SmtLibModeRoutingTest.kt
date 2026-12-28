package com.eignex.klause.cli

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.mode.SmtScriptSessionKind
import com.eignex.klause.cli.mode.canUseIncrementalSession
import com.eignex.klause.cli.mode.prescanSession
import com.eignex.klause.cli.mode.shouldPrescanSession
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
    fun `session prescan activates for file inputs eligible for incremental mode`() {
        val defaultParallel = RunContext(CliOptions(parallel = 4))
        val mixedParallel = RunContext(CliOptions(engine = "mixed", parallel = 2))
        val portfolioParallel = RunContext(CliOptions(engine = "portfolio", parallel = 2))
        val backtrackParallel = RunContext(CliOptions(engine = "cp", parallel = 2))
        val singleCore = RunContext(CliOptions(parallel = 1))
        val defaultCores = RunContext(CliOptions())
        val statsParallel = RunContext(CliOptions(parallel = 4, statistics = true))
        val presolveParallel = RunContext(CliOptions(parallel = 4, presolve = "off"))
        val fixedParallel = RunContext(CliOptions(engine = "fixed", parallel = 2))
        val reproducibleParallel = RunContext(CliOptions(parallel = 2, reproducible = true))
        val nodeLimitParallel = RunContext(CliOptions(parallel = 2, engineParams = listOf("node-limit=50")))
        val progressParam = RunContext(
            CliOptions(statistics = true, engineParams = listOf("node-limit=50", "portfolio-progress=false")),
        )
        val otherParamParallel = RunContext(CliOptions(parallel = 2, engineParams = listOf("arms=4")))

        assertTrue(shouldPrescanSession("query.smt2", defaultParallel))
        assertTrue(shouldPrescanSession("query.smt2", mixedParallel))
        assertTrue(shouldPrescanSession("query.smt2", portfolioParallel))
        assertTrue(shouldPrescanSession("query.smt2", backtrackParallel))
        assertTrue(shouldPrescanSession("query.smt2", singleCore))
        assertTrue(shouldPrescanSession("query.smt2", defaultCores))
        assertTrue(shouldPrescanSession("query.smt2", nodeLimitParallel))
        assertTrue(shouldPrescanSession("query.smt2", statsParallel))
        assertTrue(shouldPrescanSession("query.smt2", progressParam))

        assertFalse(shouldPrescanSession("-", defaultParallel))
        assertFalse(shouldPrescanSession("query.smt2", presolveParallel))
        assertFalse(shouldPrescanSession("query.smt2", fixedParallel))
        assertFalse(shouldPrescanSession("query.smt2", reproducibleParallel))
        assertFalse(shouldPrescanSession("query.smt2", otherParamParallel))

        assertTrue(canUseIncrementalSession(defaultParallel))
        assertTrue(canUseIncrementalSession(statsParallel))
        assertTrue(canUseIncrementalSession(progressParam))
        assertTrue(canUseIncrementalSession(RunContext(CliOptions(statistics = true))))
        assertFalse(canUseIncrementalSession(fixedParallel))
        assertFalse(canUseIncrementalSession(reproducibleParallel))
    }

    @Test
    fun `single-query linear and bitvector scripts route to snapshot pipeline under session prescan`() {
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

            assertEquals(SmtScriptSessionKind.SINGLE_QUERY_SNAPSHOT, prescan.kind, script)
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
