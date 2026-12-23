package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceProblemRoute
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtLibSessionTest {
    @Test
    fun `inconsistent product premises should refute a validated session snapshot during preparation`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession.forSnapshots({ snapshot ->
            val invocation = SourceSetup.prepare(SourceSetupRequest(
                SourceAttachment(snapshot.parse(), ProblemSettings()), ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
            ))
            assertIs<SourceProblemRoute.Refuted>(invocation.route)
            SmtSessionResult("unsat")
        }, replies::add)

        session.execute(SExprReader("""
            (declare-const x Int) (declare-const y Int)
            (assert (= (* x y) 0))
            (assert (= (* 2 x) (+ (* 2 y) 1)))
            (check-sat)
        """.trimIndent()))

        assertEquals(listOf("unsat"), replies)
    }

    @Test
    fun `retained parsed snapshots preserve scoped declarations after a pop`() {
        val snapshots = ArrayList<SmtSessionSnapshot>()
        val session = SmtLibSession.forSnapshots({
            snapshots += it
            SmtSessionResult("unknown")
        }, {})

        session.execute(SExprReader("""
            (declare-const x Int)
            (push 1)
            (declare-const |local value| Int)
            (check-sat-assuming ((= x |local value|)))
            (pop 1)
            (check-sat)
        """.trimIndent()))

        assertEquals(
            listOf(setOf("x", "|local value|"), setOf("x")),
            snapshots.map { it.parse().admit().intVarNames.keys },
        )
    }

    @Test
    fun `interrupted command preparation preserves the active assertion snapshot`() {
        var work = 0L
        var limit = Long.MAX_VALUE
        val control = ExecutionControl(Cancellation { work >= limit }, WorkMeter { work += it })
        val snapshots = ArrayList<String>()
        val replies = ArrayList<String>()
        val session = SmtLibSession({
            snapshots += it
            SmtSessionResult("unknown")
        }, replies::add, control)
        session.execute(SExprReader("(assert true) (check-sat)"))
        val command = SExprReader("(assert (and${" true".repeat(64)}))").readAll().single()
        limit = work + 16

        assertFailsWith<CancellationException> { session.execute(command) }
        limit = Long.MAX_VALUE
        session.execute(SExprReader("(check-sat)"))

        assertEquals(listOf("unknown", "unknown"), replies)
        assertEquals(2, snapshots.size)
        assertEquals(snapshots.first(), snapshots.last())
    }

    @Test
    fun `interrupted assumption preparation returns unknown without solving`() {
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 16 }, WorkMeter { work += it })
        val replies = ArrayList<String>()
        val session = SmtLibSession({ error("interrupted assumptions cannot be solved") }, replies::add, control)
        val command = SExprReader("(check-sat-assuming ((and${" true".repeat(64)})))").readAll().single()

        val open = session.execute(command)

        assertFalse(open)
        assertEquals(listOf("unknown"), replies)
    }

    @Test
    fun `a check that ends at the deadline still answers a model query`() {
        var cancelled = false
        val replies = ArrayList<String>()
        val model = object : SmtSessionModel {
            override fun render(): String = "((define-fun p () Bool true))"
            override fun evaluate(term: SExpr): String = "true"
        }
        val session = SmtLibSession({
            cancelled = true
            SmtSessionResult("sat", model)
        }, replies::add, ExecutionControl(Cancellation { cancelled }, WorkMeter { }))

        session.execute(SExprReader("""
            (set-option :produce-models true)
            (declare-const p Bool)
            (check-sat)
            (get-model)
            (check-sat)
        """.trimIndent()))

        assertEquals(listOf("sat", "((define-fun p () Bool true))"), replies)
    }

    @Test
    fun `each query solves the active assertion stack`() {
        val snapshots = ArrayList<String>()
        val replies = ArrayList<String>()
        val session = SmtLibSession({
            snapshots += it
            SmtSessionResult("sat")
        }, replies::add)

        session.execute(SExprReader("""
            (set-option :print-success false)
            (declare-const p Bool)
            (assert p)
            (check-sat)
            (push 1)
            (assert (not p))
            (check-sat)
            (pop 1)
            (check-sat)
        """.trimIndent()))

        assertEquals(listOf("sat", "sat", "sat"), replies)
        assertTrue("(assert (not p))" in snapshots[1])
        assertEquals(snapshots[0], snapshots[2])
    }

    @Test
    fun `an objective in a parent scope prevents a second active objective`() {
        val snapshots = ArrayList<String>()
        val replies = ArrayList<String>()
        val session = SmtLibSession({
            snapshots += it
            SmtSessionResult("sat")
        }, replies::add)

        session.execute(SExprReader("""
            (declare-const x Int)
            (assert (<= 0 x 2))
            (minimize x)
            (push 1)
            (maximize x)
            (check-sat)
        """.trimIndent()))

        assertEquals(listOf("(error \"klause SMT-LIB: multiple active objectives are unsupported\")", "sat"), replies)
        assertEquals(listOf("(declare-const x Int)", "(assert (<= 0 x 2))", "(minimize x)", "(check-sat)"),
            snapshots.single().lines())
    }

    @Test
    fun `an objective removed from the assertion stack frees the slot`() {
        val cases = listOf(
            "(push 1) (minimize 1) (pop 1)",
            "(set-option :global-declarations true) (minimize 1) (reset-assertions)",
            "(minimize 1) (reset)",
        )
        for (clear in cases) {
            val snapshots = ArrayList<String>()
            val replies = ArrayList<String>()
            val session = SmtLibSession({
                snapshots += it
                SmtSessionResult("sat")
            }, replies::add)

            session.execute(SExprReader("$clear (maximize 2) (check-sat)"))

            assertEquals(listOf("sat"), replies, clear)
            assertEquals(listOf("(maximize 2)", "(check-sat)"), snapshots.single().lines(), clear)
        }
    }

    @Test
    fun `assumptions apply to only their query`() {
        val snapshots = ArrayList<String>()
        val session = SmtLibSession({
            snapshots += it
            SmtSessionResult("unsat")
        }, {})

        session.execute(SExprReader("""
            (declare-const p Bool)
            (check-sat-assuming ((not p)))
            (check-sat)
        """.trimIndent()))

        assertTrue("(assert (not p))" in snapshots[0])
        assertFalse("(assert (not p))" in snapshots[1])
    }

    @Test
    fun `popped declarations can be redeclared`() {
        val snapshots = ArrayList<String>()
        val replies = ArrayList<String>()
        val session = SmtLibSession({
            snapshots += it
            SmtSessionResult("sat")
        }, replies::add)

        session.execute(SExprReader("""
            (set-option :print-success false)
            (push 1)
            (declare-const x Int)
            (pop 1)
            (declare-const x Bool)
            (check-sat)
        """.trimIndent()))

        assertEquals(listOf("sat"), replies)
        assertFalse("(declare-const x Int)" in snapshots.single())
        assertTrue("(declare-const x Bool)" in snapshots.single())
    }

    @Test
    fun `global declarations survive pop and reset assertions`() {
        val snapshots = ArrayList<String>()
        val session = SmtLibSession({
            snapshots += it
            SmtSessionResult("sat")
        }, {})

        session.execute(SExprReader("""
            (set-option :global-declarations true)
            (push 1)
            (declare-const p Bool)
            (assert p)
            (reset-assertions)
            (check-sat)
        """.trimIndent()))

        assertTrue("(declare-const p Bool)" in snapshots.single())
        assertFalse("(assert p)" in snapshots.single())
    }

    @Test
    fun `global declarations preserve dependencies across nested pops`() {
        val snapshots = ArrayList<String>()
        val replies = ArrayList<String>()
        val session = SmtLibSession({
            snapshots += it
            SmtSessionResult("sat")
        }, replies::add)

        session.execute(SExprReader("""
            (set-option :global-declarations true)
            (push 1)
            (declare-sort U 0)
            (push 1)
            (declare-const x U)
            (pop 1)
            (assert (= x x))
            (check-sat)
            (push 2)
            (define-fun y () U x)
            (pop 3)
            (assert (= y x))
            (check-sat)
        """.trimIndent()))

        assertEquals(listOf("sat", "sat"), replies)
        assertTrue(snapshots.all { it.indexOf("declare-sort U") < it.indexOf("declare-const x") })
        assertTrue("(define-fun y () U x)" in snapshots.last())
    }

    @Test
    fun `model queries require enabled production and a current sat result`() {
        val replies = ArrayList<String>()
        val model = object : SmtSessionModel {
            override fun render(): String = "((define-fun p () Bool true))"
            override fun evaluate(term: SExpr): String = "true"
        }
        val session = SmtLibSession({ SmtSessionResult("sat", model) }, replies::add)

        session.execute(SExprReader("""
            (set-option :print-success false)
            (set-option :produce-models true)
            (declare-const p Bool)
            (check-sat)
            (get-value (p (not p)))
            (push 1)
            (get-model)
        """.trimIndent()))

        assertEquals("sat", replies[0])
        assertEquals("((p true) ((not p) true))", replies[1])
        assertTrue(replies[2].startsWith("(error "))
    }

    @Test
    fun `unsupported proof production is reported without enabling it`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({ SmtSessionResult("unsat") }, replies::add)

        session.execute(SExprReader("""
            (set-option :print-success false)
            (set-option :produce-proofs true)
            (get-option :produce-proofs)
            (get-proof)
        """.trimIndent()))

        assertEquals(listOf("unsupported", "false"), replies.take(2))
        assertTrue(replies[2].startsWith("(error "))
    }

    @Test
    fun `reset clears declarations options and query result`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({ SmtSessionResult("sat") }, replies::add)

        session.execute(SExprReader("""
            (set-option :print-success false)
            (declare-const p Bool)
            (reset)
            (declare-const p Int)
            (get-option :produce-models)
        """.trimIndent()))

        assertEquals(listOf("false"), replies)
    }

    @Test
    fun `exit stops reading later commands`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({ error("unexpected query") }, replies::add)

        session.execute(SExprReader("(set-option :print-success false) (exit) (check-sat)"))

        assertTrue(replies.isEmpty())
    }

    @Test
    fun `sexpression rendering preserves quoted tokens`() {
        val text = "(echo \"a \"\"quote\"\"\") (declare-const |a (b)| Bool)"
        val commands = SExprReader(text).readAll()

        assertEquals(text, commands.joinToString(" ") { it.smtText() })
    }

    @Test
    fun `print success defaults to false and applies to its own command`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({ SmtSessionResult("sat") }, replies::add)

        session.execute(SExprReader("(declare-const p Bool) (set-option :print-success true) " +
            "(push 0) (set-option :print-success false)"))

        assertEquals(listOf("success", "success"), replies)
    }

    @Test
    fun `reset assertions removes base declarations unless global`() {
        val snapshots = ArrayList<String>()
        val session = SmtLibSession({
            snapshots += it
            SmtSessionResult("sat")
        }, {})

        session.execute(SExprReader("(declare-const p Bool) (reset-assertions) (declare-const p Int) (check-sat)"))

        assertFalse("(declare-const p Bool)" in snapshots.single())
        assertTrue("(declare-const p Int)" in snapshots.single())
    }

    @Test
    fun `model production options reject changes after start mode`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({ SmtSessionResult("sat") }, replies::add)

        session.execute(SExprReader("(declare-const p Bool) (set-option :produce-models true) " +
            "(get-option :produce-models)"))

        assertTrue(replies[0].startsWith("(error "))
        assertEquals("false", replies[1])
    }

    @Test
    fun `query assumptions preserve arbitrary Boolean formulas`() {
        val snapshots = ArrayList<String>()
        val session = SmtLibSession({
            snapshots += it
            SmtSessionResult("sat")
        }, {})

        session.execute(SExprReader("(declare-const x Int) (check-sat-assuming ((> x 2) (or true false)))"))

        assertTrue("(assert (> x 2))" in snapshots.single())
        assertTrue("(assert (or true false))" in snapshots.single())
    }

    @Test
    fun `numeral session options store configured values and reset to zero`() {
        for (option in listOf(":random-seed", ":reproducible-resource-limit", ":verbosity")) {
            val replies = ArrayList<String>()
            val session = SmtLibSession({ SmtSessionResult("sat") }, replies::add)

            session.execute(SExprReader("(set-option $option 7) (get-option $option) (reset) (get-option $option)"))

            assertEquals(listOf("7", "0"), replies, option)
        }
    }

    @Test
    fun `random seed rejects changes after start mode`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({ SmtSessionResult("sat") }, replies::add)

        session.execute(SExprReader("""
            (set-option :random-seed 7)
            (declare-const p Bool)
            (set-option :random-seed 9)
            (get-option :random-seed)
        """.trimIndent()))

        assertTrue(replies[0].startsWith("(error "))
        assertEquals("7", replies[1])
        assertEquals(7L, session.randomSeed)
    }

    @Test
    fun `reproducible resource limit and verbosity accept updates after start mode`() {
        for (option in listOf(":reproducible-resource-limit", ":verbosity")) {
            val replies = ArrayList<String>()
            val session = SmtLibSession({ SmtSessionResult("sat") }, replies::add)

            session.execute(SExprReader("(declare-const p Bool) (set-option $option 5) (get-option $option)"))

            assertEquals(listOf("5"), replies, option)
        }
    }

    @Test
    fun `numeral session options reject non numeral values`() {
        for (option in listOf(":random-seed", ":reproducible-resource-limit", ":verbosity")) {
            val replies = ArrayList<String>()
            val session = SmtLibSession({ SmtSessionResult("sat") }, replies::add)

            session.execute(SExprReader("(set-option $option (- 1)) (set-option $option true) (get-option $option)"))

            assertTrue(replies[0].startsWith("(error "), option)
            assertTrue(replies[1].startsWith("(error "), option)
            assertEquals("0", replies[2], option)
        }
    }

    @Test
    fun `all statistics info formats statistics after a check`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({
            SmtSessionResult(
                status = "sat",
                statistics = listOf("nodes" to "12", "solveTime" to "0.25", "route" to "finite"),
            )
        }, replies::add)

        session.execute(SExprReader("(check-sat) (get-info :all-statistics)"))

        assertEquals(listOf("sat", "(:nodes 12 :solveTime 0.25 :route \"finite\")"), replies)
    }

    @Test
    fun `all statistics info reports an error outside an active query context`() {
        for (prefix in listOf("", "(check-sat) (push 1)")) {
            val replies = ArrayList<String>()
            val session = SmtLibSession({ SmtSessionResult("sat") }, replies::add)

            session.execute(SExprReader("$prefix (get-info :all-statistics)"))

            assertTrue(replies.last().startsWith("(error "), prefix)
        }
    }

    @Test
    fun `get objectives reports the active objective value`() {
        val replies = ArrayList<String>()
        val model = object : SmtSessionModel {
            override fun render(): String = "((define-fun x () Int 3))"
            override fun evaluate(term: SExpr): String = "3"
        }
        val session = SmtLibSession({ SmtSessionResult("sat", model) }, replies::add)

        session.execute(SExprReader("(declare-const x Int) (minimize (! x :named obj)) (check-sat) (get-objectives)"))

        assertEquals(listOf("sat", "(objectives ((! x :named obj) 3))"), replies)
    }

    @Test
    fun `get objectives returns an empty list when no objective is active`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({ SmtSessionResult("sat") }, replies::add)

        session.execute(SExprReader("(check-sat) (get-objectives)"))

        assertEquals(listOf("sat", "(objectives)"), replies)
    }

    @Test
    fun `get objectives reports an error without a sat check result`() {
        for ((script, status) in listOf("(get-objectives)" to "sat", "(check-sat) (get-objectives)" to "unsat")) {
            val replies = ArrayList<String>()
            val session = SmtLibSession({ SmtSessionResult(status) }, replies::add)

            session.execute(SExprReader(script))

            assertTrue(replies.last().startsWith("(error "), script)
        }
    }

    @Test
    fun `unsat core minimizes named stack assertions and preserves definitions`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({ snapshot ->
            val lines = snapshot.lines()
            val unsat = "(assert p)" in lines && "(assert (not a))" in lines
            SmtSessionResult(if (unsat) "unsat" else "sat")
        }, replies::add)

        session.execute(SExprReader("""
            (set-option :produce-unsat-cores true)
            (declare-const p Bool)
            (declare-const q Bool)
            (assert (! p :named a))
            (assert (! q :named extra))
            (assert (! (not a) :named b))
            (check-sat)
            (get-unsat-core)
        """.trimIndent()))

        assertEquals(listOf("unsat", "(a b)"), replies)
    }

    @Test
    fun `unsat core retains candidates conservatively when a subprobe is unknown`() {
        val replies = ArrayList<String>()
        var calls = 0
        val session = SmtLibSession({
            calls++
            SmtSessionResult(if (calls == 1) "unsat" else "unknown")
        }, replies::add)

        session.execute(SExprReader("""
            (set-option :produce-unsat-cores true)
            (declare-const p Bool)
            (assert (! p :named a))
            (assert (! (not p) :named b))
            (check-sat)
            (get-unsat-core)
        """.trimIndent()))

        assertEquals(listOf("unsat", "(a b)"), replies)
    }

    @Test
    fun `unsat core ignores nested names and popped assertions`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({ snapshot ->
            val lines = snapshot.lines()
            val unsat = "(assert p)" in lines && "(assert (not p))" in lines
            SmtSessionResult(if (unsat) "unsat" else "sat")
        }, replies::add)

        session.execute(SExprReader("""
            (set-option :global-declarations true)
            (set-option :produce-unsat-cores true)
            (declare-const p Bool)
            (declare-const q Bool)
            (push 1)
            (assert (! q :named popped))
            (pop 1)
            (assert (and (! p :named inner) true))
            (assert (! p :named keep_a))
            (assert (! (not p) :named keep_b))
            (check-sat)
            (get-unsat-core)
        """.trimIndent()))

        assertEquals(listOf("unsat", "(keep_a keep_b)"), replies)
    }

    @Test
    fun `unsat assumptions minimize conflicting query assumptions`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({ snapshot ->
            val lines = snapshot.lines()
            val unsat = "(assert p)" in lines && "(assert (not p))" in lines
            SmtSessionResult(if (unsat) "unsat" else "sat")
        }, replies::add)

        session.execute(SExprReader("""
            (set-option :produce-unsat-assumptions true)
            (declare-const p Bool)
            (declare-const q Bool)
            (assert p)
            (check-sat-assuming (q (not p) true))
            (get-unsat-assumptions)
        """.trimIndent()))

        assertEquals(listOf("unsat", "((not p))"), replies)
    }

    @Test
    fun `unsat assumptions return empty when stack assertions are already unsatisfiable`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({ snapshot ->
            val lines = snapshot.lines()
            val unsat = "(assert p)" in lines && "(assert (not p))" in lines
            SmtSessionResult(if (unsat) "unsat" else "sat")
        }, replies::add)

        session.execute(SExprReader("""
            (set-option :produce-unsat-assumptions true)
            (declare-const p Bool)
            (declare-const q Bool)
            (assert p)
            (assert (not p))
            (check-sat-assuming (q))
            (get-unsat-assumptions)
        """.trimIndent()))

        assertEquals(listOf("unsat", "()"), replies)
    }

    @Test
    fun `unsat assumptions report an error after plain check sat`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({ SmtSessionResult("unsat") }, replies::add)

        session.execute(SExprReader("""
            (set-option :produce-unsat-assumptions true)
            (declare-const p Bool)
            (assert p)
            (check-sat)
            (get-unsat-assumptions)
        """.trimIndent()))

        assertEquals("unsat", replies[0])
        assertTrue(replies[1].startsWith("(error "))
    }

    @Test
    fun `unsat core and assumption production reject late enables after start mode`() {
        for (option in listOf(":produce-unsat-cores", ":produce-unsat-assumptions")) {
            val replies = ArrayList<String>()
            val session = SmtLibSession({ SmtSessionResult("unsat") }, replies::add)

            session.execute(SExprReader("(declare-const p Bool) (set-option $option true) (get-option $option)"))

            assertTrue(replies[0].startsWith("(error "), option)
            assertEquals("false", replies[1], option)
        }
    }

    @Test
    fun `unsat core and assumption queries report errors when disabled`() {
        for (query in listOf("get-unsat-core", "get-unsat-assumptions")) {
            val replies = ArrayList<String>()
            val session = SmtLibSession({ SmtSessionResult("unsat") }, replies::add)

            session.execute(SExprReader("(declare-const p Bool) (check-sat-assuming (p)) ($query)"))

            assertEquals("unsat", replies[0], query)
            assertTrue(replies[1].startsWith("(error "), query)
        }
    }

    @Test
    fun `combined unsat core and unsat assumptions stay jointly unsatisfiable in either query order`() {
        for (queries in listOf(
            "(get-unsat-core) (get-unsat-assumptions)",
            "(get-unsat-assumptions) (get-unsat-core)",
        )) {
            val replies = ArrayList<String>()
            val session = SmtLibSession({ snapshot ->
                val lines = snapshot.lines()
                val unsat = ("(assert p)" in lines && "(assert (not p))" in lines) ||
                    ("(assert q)" in lines && "(assert (not q))" in lines)
                SmtSessionResult(if (unsat) "unsat" else "sat")
            }, replies::add)

            session.execute(SExprReader("""
                (set-option :produce-unsat-cores true)
                (set-option :produce-unsat-assumptions true)
                (declare-const p Bool)
                (declare-const q Bool)
                (assert (! p :named a))
                (assert (! q :named b))
                (check-sat-assuming ((not q) (not p)))
                $queries
            """.trimIndent()))

            assertEquals("unsat", replies[0], queries)
            val pair = replies.drop(1).toSet()
            assertTrue(pair == setOf("(a)", "((not p))") || pair == setOf("(b)", "((not q))"),
                "expected matching core and assumption pair, got $replies for $queries")
        }
    }
}
