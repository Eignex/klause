package com.eignex.klause.cli

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.mode.SmtScriptSessionKind
import com.eignex.klause.cli.mode.SmtSessionUse
import com.eignex.klause.cli.mode.prescanSession
import com.eignex.klause.cli.mode.sessionUse
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.smtlib.SExprReader
import com.eignex.klause.formats.smtlib.smtRootTerm
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.unaryMinus
import java.util.concurrent.atomic.AtomicLong
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SmtLibModeTest {
    @Test
    fun `source receipts should retain exact objective units through ordinary and native routing`() {
        for (route in listOf("ordinary", "quadratic")) {
            val objective = if (route == "ordinary") "(+ 7 (* 0.25 x))" else "(+ 0.3 (* 0.1 x))"
            val source = sourceFile(
                ".smt2",
                "(declare-const x Real) (assert (= (* 3 x) 1)) (minimize $objective) (check-sat)",
            )
            for (engine in listOf("cp", "ls")) {
                val context = RunContext(
                    CliOptions(
                        engine = engine,
                        parallel = 1,
                        randomSeed = 17,
                        presolve = if (route == "ordinary") "off" else null,
                        engineParams = listOf("max-flips=12"),
                    ),
                )
                val session = SmtLibMode.newSession()
                val values = mutableListOf<BigFraction>()
                val output = object : RecordingOutput(session.output(context)) {
                    override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                        assertNull(verdictContext)
                        values += if (route == "ordinary") {
                            assertIs<SourceValue.Rational>(objective).value
                        } else {
                            assertNotNull(assertIs<SourceValue.Algebraic>(objective).value.rational)
                        }
                        return true
                    }
                }

                SolveCore.solve(session.load(source.absolutePath, context), context, output)

                val expected = if (route == "ordinary") {
                    BigFraction.ofLong(85) * BigFraction.ofLong(12).reciprocal()
                } else {
                    BigFraction.ofLong(3).reciprocal()
                }
                assertEquals(listOf(expected), values)
                assertNotNull(output.verdictContext)
                assertEquals(if (engine == "ls") Verdict.BEST_FOUND else Verdict.OPTIMAL, output.verdict)
            }
        }
    }

    @Test
    fun `source affine and zero quadratic encodings should publish the same exact polynomial result`() {
        for (engine in listOf("cp", "ls")) {
            for (zeroSquare in listOf(false, true)) {
                val term = if (zeroSquare) "(+ y (* 0 x x))" else "y"
                val text = solveSource(
                    ".smt2",
                    "(set-option :produce-models true) (declare-const i Int) (declare-const x Real) " +
                        "(declare-const y Real) (assert (and (>= i 0) (<= i 1))) (assert (> x 0)) " +
                        "(assert (= (* x x) 1)) (assert (= (* (to_real i) x) y)) " +
                        "(minimize (+ 7 $term)) (check-sat) (get-model)",
                    "-s", "-e", engine, "-p", "1", "-r", "17",
                    "--param", "max-flips=1", "--param", "alns-iterations=1",
                )
                val integer = assertNotNull(
                    Regex("""\(define-fun (?:\|i\||i) \(\) Int ([01])\)""").findAll(text).lastOrNull(),
                    text,
                ).groupValues[1].toInt()
                val status = if (engine == "ls") "best-found" else "optimal"
                assertPrints(text, "; objective=${7 + integer}", "; optimizationStatus=$status")
                assertTrue(text.lines().any { it.startsWith("; quadraticNativeWork=") && !it.endsWith("=0") }, text)
                assertTrue(
                    "(define-fun |y| () Real $integer.0)" in text || "(define-fun y () Real $integer.0)" in text,
                    text,
                )
            }
        }
    }

    @Test
    fun `product preparation should retain original objective units on its selected source plan`() {
        val file = sourceFile(
            ".smt2",
            "(declare-const i Int) (declare-const j Int) (assert (<= 1 i 2)) " +
                "(assert (= j (+ i 1))) (assert (<= (* i j) 6)) (maximize (+ 7 (* 2 i))) (check-sat)",
        )
        val sample = Sample(BooleanArray(0), longArrayOf(2, 3, 6))
        for (engine in listOf("cp", "ls", "alns", "mixed")) {
            val solvable = SmtLibMode.newSession().load(file.absolutePath, RunContext(CliOptions(engine = engine)))
            val invocation = assertNotNull(solvable.sourceInvocation)
            assertEquals(-11L, assertNotNull(invocation.finiteObjective).evaluateLong(sample))
            assertEquals(true, invocation.maximizeSourceObjective)
            assertEquals(11L, assertNotNull(solvable.objectiveValue)(sample))
        }
    }

    @Test
    fun `the totals of the checks should add up to the time of the last answer`() {
        val scripts = listOf(
            "(set-option :produce-unsat-cores true) (declare-const p Bool) (declare-const q Bool) " +
                "(assert (! p :named a)) (assert (! (not p) :named b)) (assert (! q :named c)) " +
                "(check-sat) (get-unsat-core) (check-sat)",
            "(set-option :produce-unsat-assumptions true) (declare-const p Bool) (declare-const q Bool) " +
                "(assert p) (check-sat-assuming (q (not p))) (get-unsat-assumptions) (check-sat)",
            "(define-fun-rec f ((p Bool)) Bool (f p)) (assert (f true)) (check-sat) (check-sat)",
        )
        for (script in scripts) {
            val run = PolledRun(statistics = true)
            val times = printedTimes(run.output(script))
            assertEquals(run.lastReading, times.sumOf { it.totalMs })
        }
    }

    @Test
    fun `rational defining coefficients should render the same exact selected real root`() {
        val coefficients = listOf(
            BigFraction.of(bigIntOf(-2), bigIntOf(3)),
            BigFraction.ZERO,
            BigFraction.of(bigIntOf(1), bigIntOf(3)),
        )
        assertEquals("(root-obj (+ (- 2) (* 1 (^ x 2))) 2)", smtRootTerm(coefficients, rootIndex = 2))
    }

    @Test
    fun `root coefficients should preserve integers beyond machine precision`() {
        val coefficient = parseBigInt("123456789012345678901234567890")
        val value = smtRootTerm(
            listOf(BigFraction.ofInteger(-coefficient), BigFraction.ZERO, BigFraction.ONE),
            rootIndex = 2,
        )
        assertEquals("(root-obj (+ (- 123456789012345678901234567890) (* 1 (^ x 2))) 2)", value)
    }

    @Test
    fun `a session should open every arithmetic and bitvector script with one check`() {
        val scripts = listOf(
            "(set-logic QF_LIA)(declare-const x Int)(assert (> x 0))(check-sat)(get-model)(exit)",
            "(set-logic QF_BV)(declare-const a (_ BitVec 8))(assert (= (bvadd a #x01) #x03))(check-sat)",
            "(set-logic QF_ABV)(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))" +
                "(assert (= (select a #x00) #x01))(check-sat)",
            "(set-logic QF_NIA)(declare-const x Int)(assert (= (* x x) 4))(check-sat)",
            "(set-logic QF_NRA)(declare-const x Real)(assert (= (* x x) 2.0))(check-sat)",
            "(declare-const x Int)(assert (> x 1))(minimize x)(check-sat)",
            "(set-option :produce-unsat-cores true)(set-option :produce-unsat-cores false)" +
                "(set-option :reproducible-resource-limit 10)(set-option :reproducible-resource-limit 0)" +
                "(declare-const p Bool)(assert p)(check-sat)",
            "(declare-const p Bool)(assert p)(check-sat)(exit)(push 1)(check-sat)",
        )
        for (script in scripts) {
            val prescan = prescanSession(SExprReader(script))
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
    fun `the portfolio should decide a single query that its session cannot`() {
        val output = solveSource(
            ".smt2", "(declare-const x Real) (assert (= (* x x) 2.0)) (assert (< 1.0 x 2.0)) (check-sat)", "-p", "1",
        )
        assertEquals("sat", output.trim())
    }

    @Test
    fun `prescan should mark syntax errors on malformed input`() {
        val malformed = prescanSession(SExprReader("(echo \"ok\") )"))
        assertEquals(SmtScriptSessionKind.INCREMENTAL, malformed.kind)
        assertTrue(malformed.parseError)
        assertEquals(1, malformed.buffered.size)
    }

    @Test
    fun `prescan should respect logical cancellation`() {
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

// Runs a script on a clock that moves by a millisecond at each poll of the time limit.
internal class PolledRun(statistics: Boolean) {
    private val polls = AtomicLong()
    var lastReading = 0L
        private set
    private val context = RunContext(
        CliOptions(engine = "cp", parallel = 1, statistics = statistics),
        clock = readingClock { polls.get().also { lastReading = it } },
        deadline = Cancellation {
            polls.incrementAndGet()
            false
        },
    )

    fun output(script: String): String {
        val source = sourceFile(".smt2", script)
        return captureStdout { SmtLibMode.newSession().runCommands(source.absolutePath, context) }
    }
}
