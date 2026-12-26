package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.prepareSource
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
            val invocation = prepareSource(SourceAttachment(snapshot.parse(), ProblemSettings()))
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
    fun `an interrupted check should let the observer complete its answer`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession.forSnapshots(
            solve = { throw CancellationException("stopped") },
            respond = replies::add,
            checks = object : SmtCheckObserver {
                override fun answered(result: SmtSessionResult) = result.copy(observations = listOf("completed"))
            },
        )

        session.execute(SExprReader("(assert true) (check-sat)"))

        assertEquals(listOf("unknown", "; completed"), replies)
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
        val session = SmtLibSession({
            cancelled = true
            SmtSessionResult("sat", trueModel)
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
        val (replies, snapshots) = recordSession("""
            (set-option :print-success false)
            (declare-const p Bool)
            (assert p)
            (check-sat)
            (push 1)
            (assert (not p))
            (check-sat)
            (pop 1)
            (check-sat)
        """.trimIndent()) { SmtSessionResult("sat") }

        assertEquals(listOf("sat", "sat", "sat"), replies)
        assertTrue("(assert (not p))" in snapshots[1])
        assertEquals(snapshots[0], snapshots[2])
    }

    @Test
    fun `an objective in a parent scope prevents a second active objective`() {
        val (replies, snapshots) = recordSession("""
            (declare-const x Int)
            (assert (<= 0 x 2))
            (minimize x)
            (push 1)
            (maximize x)
            (check-sat)
        """.trimIndent()) { SmtSessionResult("sat") }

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
            val (replies, snapshots) = recordSession("$clear (maximize 2) (check-sat)") { SmtSessionResult("sat") }

            assertEquals(listOf("sat"), replies, clear)
            assertEquals(listOf("(maximize 2)", "(check-sat)"), snapshots.single().lines(), clear)
        }
    }

    @Test
    fun `assumptions apply to only their query`() {
        val snapshots = recordSession("""
            (declare-const p Bool)
            (check-sat-assuming ((not p)))
            (check-sat)
        """.trimIndent()) { SmtSessionResult("unsat") }.snapshots

        assertTrue("(assert (not p))" in snapshots[0])
        assertFalse("(assert (not p))" in snapshots[1])
    }

    @Test
    fun `popped declarations can be redeclared`() {
        val (replies, snapshots) = recordSession("""
            (set-option :print-success false)
            (push 1)
            (declare-const x Int)
            (pop 1)
            (declare-const x Bool)
            (check-sat)
        """.trimIndent()) { SmtSessionResult("sat") }

        assertEquals(listOf("sat"), replies)
        assertFalse("(declare-const x Int)" in snapshots.single())
        assertTrue("(declare-const x Bool)" in snapshots.single())
    }

    @Test
    fun `global declarations survive pop and reset assertions`() {
        val snapshots = recordSession("""
            (set-option :global-declarations true)
            (push 1)
            (declare-const p Bool)
            (assert p)
            (reset-assertions)
            (check-sat)
        """.trimIndent()) { SmtSessionResult("sat") }.snapshots

        assertTrue("(declare-const p Bool)" in snapshots.single())
        assertFalse("(assert p)" in snapshots.single())
    }

    @Test
    fun `global declarations preserve dependencies across nested pops`() {
        val (replies, snapshots) = recordSession("""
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
        """.trimIndent()) { SmtSessionResult("sat") }

        assertEquals(listOf("sat", "sat"), replies)
        assertTrue(snapshots.all { it.indexOf("declare-sort U") < it.indexOf("declare-const x") })
        assertTrue("(define-fun y () U x)" in snapshots.last())
    }

    @Test
    fun `model queries require enabled production and a current sat result`() {
        val replies = sessionReplies("""
            (set-option :print-success false)
            (set-option :produce-models true)
            (declare-const p Bool)
            (check-sat)
            (get-value (p (not p)))
            (push 1)
            (get-model)
        """.trimIndent()) { SmtSessionResult("sat", trueModel) }

        assertEquals("sat", replies[0])
        assertEquals("((p true) ((not p) true))", replies[1])
        assertTrue(replies[2].startsWith("(error "))
    }

    @Test
    fun `unsupported proof production is reported without enabling it`() {
        val replies = sessionReplies("""
            (set-option :print-success false)
            (set-option :produce-proofs true)
            (get-option :produce-proofs)
            (get-proof)
        """.trimIndent()) { SmtSessionResult("unsat") }

        assertEquals(listOf("unsupported", "false"), replies.take(2))
        assertTrue(replies[2].startsWith("(error "))
    }

    @Test
    fun `reset clears declarations options and query result`() {
        val replies = sessionReplies("""
            (set-option :print-success false)
            (declare-const p Bool)
            (reset)
            (declare-const p Int)
            (get-option :produce-models)
        """.trimIndent()) { SmtSessionResult("sat") }

        assertEquals(listOf("false"), replies)
    }

    @Test
    fun `exit stops reading later commands`() {
        val replies = sessionReplies("(set-option :print-success false) (exit) (check-sat)") {
            error("unexpected query")
        }

        assertTrue(replies.isEmpty())
    }

    @Test
    fun `sexpression rendering preserves quoted tokens`() {
        val text = "(echo \"a \"\"quote\"\"\") (declare-const |a (b)| Bool)"
        val commands = SExprReader(text).readAll()

        assertEquals(text, commands.joinToString(" ") { it.smtText() })
    }

    @Test
    fun `sexpression rendering should preserve shared term dags with let bindings`() {
        var expr: SExpr = SExpr.SList(listOf(SExpr.Atom("and"), SExpr.Atom("p"), SExpr.Atom("q")))
        repeat(32) {
            expr = SExpr.SList(listOf(SExpr.Atom("and"), expr, expr))
        }
        val command = SExpr.SList(listOf(SExpr.Atom("assert"), expr))

        val rendered = command.smtText()

        assertTrue(rendered.length < 4_000)
        val reparsed = SExprReader("(declare-const p Bool) (declare-const q Bool) $rendered").readAll()
        assertEquals(3, reparsed.size)
        val scope = SmtLibScope(ExecutionControl.Never)
        for (cmd in reparsed) assertTrue(scope.command(cmd))
    }

    @Test
    fun `sexpression rendering should keep named annotations closed when sharing dag nodes`() {
        val shared = SExpr.SList(listOf(SExpr.Atom("="), SExpr.Atom("x"), SExpr.Atom("1")))
        val named = SExpr.SList(listOf(SExpr.Atom("!"), shared, SExpr.Atom(":named"), SExpr.Atom("label")))
        val command = SExpr.SList(
            listOf(SExpr.Atom("assert"), SExpr.SList(listOf(SExpr.Atom("and"), named, shared))),
        )

        val rendered = command.smtText()

        val reparsed = SExprReader("(declare-const x Int) $rendered").readAll()
        val captured = captureSmtSource(reparsed, ExecutionControl.Never)
        assertTrue(captured.commands.isNotEmpty())
    }

    @Test
    fun `sexpression rendering should avoid shadowing qualified application heads when sharing dag nodes`() {
        val shared = SExpr.SList(listOf(SExpr.Atom("="), SExpr.Atom("x"), SExpr.Atom("1")))
        val qualifiedHead = SExpr.SList(listOf(SExpr.Atom("as"), SExpr.Atom("klause_let_0"), SExpr.Atom("Bool")))
        val app = SExpr.SList(listOf(qualifiedHead, SExpr.Atom("x")))
        val command = SExpr.SList(
            listOf(SExpr.Atom("assert"), SExpr.SList(listOf(SExpr.Atom("and"), shared, shared, app))),
        )

        val rendered = command.smtText()

        val reparsed = SExprReader("(declare-const x Int) (declare-fun klause_let_0 (Int) Bool) $rendered").readAll()
        val captured = captureSmtSource(reparsed, ExecutionControl.Never)
        assertTrue(captured.commands.isNotEmpty())
    }

    @Test
    fun `sexpression rendering should keep get-value commands at top level when sharing dag nodes`() {
        val shared = SExpr.SList(listOf(SExpr.Atom("+"), SExpr.Atom("x"), SExpr.Atom("1")))
        val command = SExpr.SList(
            listOf(SExpr.Atom("get-value"), SExpr.SList(listOf(SExpr.Atom("x"), shared, shared))),
        )

        val rendered = command.smtText()

        assertTrue(rendered.startsWith("(get-value "))
        assertEquals("(get-value (x (+ x 1) (+ x 1)))", rendered)
    }

    @Test
    fun `print success defaults to false and applies to its own command`() {
        val replies = sessionReplies("(declare-const p Bool) (set-option :print-success true) " +
            "(push 0) (set-option :print-success false)") { SmtSessionResult("sat") }

        assertEquals(listOf("success", "success"), replies)
    }

    @Test
    fun `reset assertions removes base declarations unless global`() {
        val snapshots = recordSession("(declare-const p Bool) (reset-assertions) (declare-const p Int) (check-sat)") {
            SmtSessionResult("sat")
        }.snapshots

        assertFalse("(declare-const p Bool)" in snapshots.single())
        assertTrue("(declare-const p Int)" in snapshots.single())
    }

    @Test
    fun `model production options reject changes after start mode`() {
        val replies = sessionReplies("(declare-const p Bool) (set-option :produce-models true) " +
            "(get-option :produce-models)") { SmtSessionResult("sat") }

        assertTrue(replies[0].startsWith("(error "))
        assertEquals("false", replies[1])
    }

    @Test
    fun `query assumptions preserve arbitrary Boolean formulas`() {
        val snapshots = recordSession("(declare-const x Int) (check-sat-assuming ((> x 2) (or true false)))") {
            SmtSessionResult("sat")
        }.snapshots

        assertTrue("(assert (> x 2))" in snapshots.single())
        assertTrue("(assert (or true false))" in snapshots.single())
    }

    @Test
    fun `numeral session options store configured values and reset to zero`() {
        for (option in listOf(":random-seed", ":reproducible-resource-limit", ":verbosity")) {
            val replies = sessionReplies("(set-option $option 7) (get-option $option) (reset) (get-option $option)") {
                SmtSessionResult("sat")
            }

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
            val replies = sessionReplies("(declare-const p Bool) (set-option $option 5) (get-option $option)") {
                SmtSessionResult("sat")
            }

            assertEquals(listOf("5"), replies, option)
        }
    }

    @Test
    fun `numeral session options reject non numeral values`() {
        for (option in listOf(":random-seed", ":reproducible-resource-limit", ":verbosity")) {
            val replies = sessionReplies("(set-option $option (- 1)) (set-option $option true) (get-option $option)") {
                SmtSessionResult("sat")
            }

            assertTrue(replies[0].startsWith("(error "), option)
            assertTrue(replies[1].startsWith("(error "), option)
            assertEquals("0", replies[2], option)
        }
    }

    @Test
    fun `all statistics info formats statistics after a check`() {
        val replies = sessionReplies("(check-sat) (get-info :all-statistics)") {
            SmtSessionResult(
                status = "sat",
                statistics = listOf("nodes" to "12", "solveTime" to "0.25", "route" to "finite"),
            )
        }

        assertEquals(listOf("sat", "(:nodes 12 :solveTime 0.25 :route \"finite\")"), replies)
    }

    @Test
    fun `all statistics info reports an error outside an active query context`() {
        for (prefix in listOf("", "(check-sat) (push 1)")) {
            val replies = sessionReplies("$prefix (get-info :all-statistics)") { SmtSessionResult("sat") }

            assertTrue(replies.last().startsWith("(error "), prefix)
        }
    }

    @Test
    fun `get objectives reports the active objective value`() {
        val model = object : SmtSessionModel {
            override fun render(): String = "((define-fun x () Int 3))"
            override fun evaluate(term: SExpr): String = "3"
        }
        val replies = sessionReplies("(declare-const x Int) (minimize (! x :named obj)) (check-sat) (get-objectives)") {
            SmtSessionResult("sat", model)
        }

        assertEquals(listOf("sat", "(objectives ((! x :named obj) 3))"), replies)
    }

    @Test
    fun `get objectives returns an empty list when no objective is active`() {
        val replies = sessionReplies("(check-sat) (get-objectives)") { SmtSessionResult("sat") }

        assertEquals(listOf("sat", "(objectives)"), replies)
    }

    @Test
    fun `get objectives reports an error without a sat check result`() {
        for ((script, status) in listOf("(get-objectives)" to "sat", "(check-sat) (get-objectives)" to "unsat")) {
            val replies = sessionReplies(script) { SmtSessionResult(status) }

            assertTrue(replies.last().startsWith("(error "), script)
        }
    }

    @Test
    fun `unsat core minimizes named stack assertions and preserves definitions`() {
        val replies = sessionReplies("""
            (set-option :produce-unsat-cores true)
            (declare-const p Bool)
            (declare-const q Bool)
            (assert (! p :named a))
            (assert (! q :named extra))
            (assert (! (not a) :named b))
            (check-sat)
            (get-unsat-core)
        """.trimIndent()) { snapshot ->
            val lines = snapshot.lines()
            val unsat = "(assert p)" in lines && "(assert (not a))" in lines
            SmtSessionResult(if (unsat) "unsat" else "sat")
        }

        assertEquals(listOf("unsat", "(a b)"), replies)
    }

    @Test
    fun `unsat core retains candidates conservatively when a subprobe is unknown`() {
        var calls = 0
        val replies = sessionReplies("""
            (set-option :produce-unsat-cores true)
            (declare-const p Bool)
            (assert (! p :named a))
            (assert (! (not p) :named b))
            (check-sat)
            (get-unsat-core)
        """.trimIndent()) {
            calls++
            SmtSessionResult(if (calls == 1) "unsat" else "unknown")
        }

        assertEquals(listOf("unsat", "(a b)"), replies)
    }

    @Test
    fun `unsat core ignores nested names and popped assertions`() {
        val replies = sessionReplies("""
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
        """.trimIndent()) { refuteOpposites(it) }

        assertEquals(listOf("unsat", "(keep_a keep_b)"), replies)
    }

    @Test
    fun `unsat assumptions minimize conflicting query assumptions`() {
        val replies = sessionReplies("""
            (set-option :produce-unsat-assumptions true)
            (declare-const p Bool)
            (declare-const q Bool)
            (assert p)
            (check-sat-assuming (q (not p) true))
            (get-unsat-assumptions)
        """.trimIndent()) { refuteOpposites(it) }

        assertEquals(listOf("unsat", "((not p))"), replies)
    }

    @Test
    fun `unsat assumptions return empty when stack assertions are already unsatisfiable`() {
        val replies = sessionReplies("""
            (set-option :produce-unsat-assumptions true)
            (declare-const p Bool)
            (declare-const q Bool)
            (assert p)
            (assert (not p))
            (check-sat-assuming (q))
            (get-unsat-assumptions)
        """.trimIndent()) { refuteOpposites(it) }

        assertEquals(listOf("unsat", "()"), replies)
    }

    @Test
    fun `unsat assumptions report an error after plain check sat`() {
        val replies = sessionReplies("""
            (set-option :produce-unsat-assumptions true)
            (declare-const p Bool)
            (assert p)
            (check-sat)
            (get-unsat-assumptions)
        """.trimIndent()) { SmtSessionResult("unsat") }

        assertEquals("unsat", replies[0])
        assertTrue(replies[1].startsWith("(error "))
    }

    @Test
    fun `unsat core and assumption production reject late enables after start mode`() {
        for (option in listOf(":produce-unsat-cores", ":produce-unsat-assumptions")) {
            val replies = sessionReplies("(declare-const p Bool) (set-option $option true) (get-option $option)") {
                SmtSessionResult("unsat")
            }

            assertTrue(replies[0].startsWith("(error "), option)
            assertEquals("false", replies[1], option)
        }
    }

    @Test
    fun `unsat core and assumption queries report errors when disabled`() {
        for (query in listOf("get-unsat-core", "get-unsat-assumptions")) {
            val replies = sessionReplies("(declare-const p Bool) (check-sat-assuming (p)) ($query)") {
                SmtSessionResult("unsat")
            }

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
            val replies = sessionReplies("""
                (set-option :produce-unsat-cores true)
                (set-option :produce-unsat-assumptions true)
                (declare-const p Bool)
                (declare-const q Bool)
                (assert (! p :named a))
                (assert (! q :named b))
                (check-sat-assuming ((not q) (not p)))
                $queries
            """.trimIndent()) { snapshot ->
                val lines = snapshot.lines()
                val unsat = ("(assert p)" in lines && "(assert (not p))" in lines) ||
                    ("(assert q)" in lines && "(assert (not q))" in lines)
                SmtSessionResult(if (unsat) "unsat" else "sat")
            }

            assertEquals("unsat", replies[0], queries)
            val pair = replies.drop(1).toSet()
            assertTrue(pair == setOf("(a)", "((not p))") || pair == setOf("(b)", "((not q))"),
                "expected matching core and assumption pair, got $replies for $queries")
        }
    }

    private fun refuteOpposites(snapshot: String): SmtSessionResult {
        val lines = snapshot.lines()
        val unsat = "(assert p)" in lines && "(assert (not p))" in lines
        return SmtSessionResult(if (unsat) "unsat" else "sat")
    }
}
