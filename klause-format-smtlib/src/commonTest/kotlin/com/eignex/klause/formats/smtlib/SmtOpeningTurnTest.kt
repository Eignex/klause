package com.eignex.klause.formats.smtlib

import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solution.rationalSample
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.resources.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceColumns
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.solver.source.SourcePool
import com.eignex.klause.theory.smt.SmtIncrementalQueryControls
import com.eignex.klause.theory.smt.SmtProbeLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class SmtOpeningTurnTest {
    // A share of these decisions is the one that settles no pigeon script.
    private val oneDecision = SmtIncrementalQueryControls(maxDecisions = 4L)

    @Test
    fun `a query the opening turn settles should not be handed on`() {
        val replies = repliesTo(
            "(set-option :produce-models true) (declare-const x Int) (assert (< 2 x 4)) (check-sat) (get-value (x))",
        ) { error("the session settles this query") }

        assertEquals(listOf("sat", "((x 3))"), replies)
    }

    @Test
    fun `a worker should go on from the decisions of the opening turn`() {
        val script = pigeonScript(pigeons = 4, holes = 3)
        val whole = refutedBySession(admitSmt(script))
        var resumed = 0.0

        val replies = repliesTo("$script (check-sat)", oneDecision) { snapshot ->
            resumed = refutedBySession(snapshot.parse().admit())
            SmtSessionResult("unsat")
        }

        assertEquals(listOf("unsat"), replies)
        assertTrue(0.0 < resumed && resumed < whole, "$resumed of $whole")
    }

    @Test
    fun `a model without a completion should still answer the script`() {
        for (failure in listOf(null, UnsupportedSmtException("no engine takes this source"))) {
            val replies = repliesTo("${pigeonScript(pigeons = 3, holes = 3)} (check-sat)", oneDecision) { snapshot ->
                val worker = snapshot.parse().admit().openSession()
                assertIs<SolveResult.Unknown>(worker.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
                assertTrue(assertNotNull(snapshot.settled)())
                if (failure != null) throw failure
                SmtSessionResult("unknown")
            }

            assertEquals(listOf("sat"), replies)
        }
    }

    @Test
    fun `a session should finish a script that nothing else can hold`() {
        val script = pigeonScript(pigeons = 4, holes = 3)
        val enough = SmtIncrementalQueryControls(maxDecisions = refutedBySession(admitSmt(script)).toLong() + 1L)

        val replies = repliesTo("$script (check-sat)", enough) {
            throw UnsupportedSmtException("no engine takes this source")
        }

        assertEquals(listOf("unsat"), replies)
    }

    @Test
    fun `a session without decisions left should leave a refused script open`() {
        val replies = repliesTo("${pigeonScript(pigeons = 4, holes = 3)} (check-sat)", oneDecision) {
            throw UnsupportedSmtException("no engine takes this source")
        }

        assertTrue(replies.none { it == "sat" || it == "unsat" })
    }

    @Test
    fun `a single query whose lowering declines wide words should hand back to the live session`() {
        val script = "(set-logic QF_BV) " +
            "(declare-const x (_ BitVec 512)) (declare-const y (_ BitVec 512)) " +
            "(declare-const a Bool) (declare-const b Bool) (declare-const c Bool) " +
            "(assert (or a b)) (assert (or (not a) c)) " +
            "(assert (or (= x (_ bv3 512)) (= x (_ bv7 512)))) " +
            "(assert (or (= y (_ bv5 512)) (= y (_ bv9 512)))) " +
            "(assert (= (bvmul x y) (_ bv15 512))) (check-sat)"
        var declinedLowering = false

        val replies = repliesTo(script, SmtIncrementalQueryControls(maxDecisions = 6L)) { snapshot ->
            val outcome = snapshot.parse().prepare(ProblemSettings())
            val declined = assertIs<DeferredSourceOutcome.Declined>(outcome)
            assertEquals(TerminationReason.RepresentationDeclined, declined.reason)
            declinedLowering = true
            SmtSessionResult("unknown", reasonUnknown = "required representation declined")
        }

        assertEquals(listOf("sat"), replies)
        assertTrue(declinedLowering)
    }

    @Test
    fun `a live session taking over after declined lowering should report its own unknown result`() {
        val pigeon = pigeonScript(pigeons = 4, holes = 3)
        val expected = SmtLiveSession(smtSessionScript(SExprReader(pigeon).readAll())).use { live ->
            live.takeOpeningTurn(oneDecision)
            assertTrue(live.runAlone(oneDecision))
            live.result()
        }

        val takeoverReplies = ArrayList<String>()
        var reportedIncremental = false
        SmtLibSession.forSingleQuery(
            solve = { SmtSessionResult("unknown", reasonUnknown = "lowered-side-decline") },
            respond = takeoverReplies::add,
            queryControls = { oneDecision },
            onIncrementalResult = { reportedIncremental = true },
        ).use { it.execute(SExprReader("$pigeon (check-sat) (get-info :reason-unknown)")) }

        assertTrue(reportedIncremental)
        assertEquals(
            listOf(expected.status, "(:reason-unknown \"${expected.reasonUnknown}\")"),
            takeoverReplies,
        )
        assertTrue(takeoverReplies.none { "lowered-side-decline" in it })
    }

    @Test
    fun `a failed lowering should close the paused session`() {
        var worker: ResumableSolve? = null

        repliesTo("${pigeonScript(pigeons = 4, holes = 3)} (check-sat)", oneDecision) { snapshot ->
            worker = snapshot.parse().admit().openSession()
            throw UnsupportedSmtException("no engine takes this source")
        }

        assertFailsWith<IllegalStateException> {
            assertNotNull(worker).runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)
        }
    }

    @Test
    fun `a session that cannot hold the script should leave the portfolio without it`() {
        val script = "(declare-sort-parameter A) (declare-const x Int) (assert (> x 5)) (check-sat)"

        val replies = repliesTo(script) { snapshot ->
            assertTrue(snapshot.parse().admit().source.solveArms.isEmpty())
            SmtSessionResult("sat")
        }

        assertEquals(listOf("sat"), replies)
    }

    @Test
    fun `a step that outlasts the opening turn should be left to the next one`() {
        val script = "(declare-const x Real) (declare-const y Real) (assert (>= (+ x y) 4)) " +
            "(assert (<= (+ x (* 2 y)) 3)) (assert (<= (+ (* 2 x) y) 4))"
        SmtLiveSession(smtSessionScript(SExprReader(script).readAll())).use { live ->
            live.takeOpeningTurn(SmtIncrementalQueryControls(), SmtProbeLimits(workLimit = 1L))
            assertTrue(live.isResumable)

            assertEquals(SmtLiveState.Over, live.advance(ExecutionControl.Never) { false })

            assertTrue(live.isRefuted)
        }
    }

    @Test
    fun `a paused session should settle its script beside a long lowering`() {
        val script = pigeonScript(pigeons = 4, holes = 3)
        SmtLiveSession(smtSessionScript(SExprReader(script).readAll())).use { live ->
            live.takeOpeningTurn(SmtIncrementalQueryControls(), SmtProbeLimits(maxDecisions = 1L))
            assertTrue(live.isResumable)

            val stopped = live.beside(ExecutionControl.workScheduled(), ExecutionControl.Never) { stop ->
                (1..10_000).any { stop.stoppedAfter(PROPAGATION_WORK_PER_NODE) }
            }

            assertTrue(stopped)
            assertTrue(live.isRefuted)
        }
    }

    @Test
    fun `a paused session should leave a short lowering most of the work`() {
        val script = pigeonScript(pigeons = 7, holes = 6)
        SmtLiveSession(smtSessionScript(SExprReader(script).readAll())).use { live ->
            live.takeOpeningTurn(SmtIncrementalQueryControls(), SmtProbeLimits(maxDecisions = 1L))

            val stopped = live.beside(ExecutionControl.workScheduled(), ExecutionControl.Never) { stop ->
                stop.stoppedAfter(live.work)
            }

            assertFalse(stopped)
            assertTrue(live.isResumable)
        }
    }

    @Test
    fun `a session without an opening turn should cut a step at its share and finish it in a later slice`() {
        val clock = TestTimeSource()
        var wait = 200.seconds
        val passing = ExecutionControl {
            clock += wait
            wait = 0.seconds
            false
        }
        val problem = admitSmt("(declare-const x Real) (declare-const y Real) (assert (>= (+ x y) 4)) " +
            "(assert (<= (+ x (* 2 y)) 3)) (assert (<= (+ (* 2 x) y) 4))")
        val limits = TheoryParams(cancellation = ExecutionControl.until(clock.markNow() + 1_000.seconds))
        val worker = problem.source.solveArms.single().open(limits, completing(SourceCompletion.Withheld))

        assertNull(worker.runSlice(passing, Long.MAX_VALUE, -1L))

        assertIs<SolveResult.Unsat>(worker.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
    }

    @Test
    fun `a worker should offer the incumbent of the opening turn without a decision`() {
        val live = descending("(or (>= x 5) (= x 3))")
        val problem = SmtLib.parseCommands(commandsOf("(or (>= x 5) (= x 3))"), SemanticOverrides(), live).admit()
        val sample = rationalSample(BooleanArray(0), listOf(bigIntOf(5)), emptyList())
        val pool = SourcePool(standing = { null }, costOf = { BigFraction.ofLong(5L) }, reportedValueOf = { 5.0 })
        val incumbents = ArrayList<Sample>()

        problem.source.solveArms.single()
            .minimize(TheoryParams(maxDecisions = 0L), completing(SourceCompletion.Completed(sample)), pool)
            .use { worker ->
                worker.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { incumbents += it.sample }
            }

        assertEquals(listOf(sample), incumbents)
    }

    @Test
    fun `an incumbent should outdo the dearer answer of a solve that ran out of time`() {
        var expired = false
        val model = admitSmt("(declare-const x Int) (assert (>= x 3)) (minimize x)").reconstructSessionModel(
            rationalSample(BooleanArray(0), listOf(bigIntOf(8)), emptyList()),
            ExecutionControl { expired },
        )
        expired = true

        assertTrue(descending("(= x 3)").outdoes(SmtSessionResult("sat", model)))
    }

    @Test
    fun `dividing the source should close the session on the whole script`() {
        val live = descending("(or (>= x 5) (= x 3))")
        val problem = SmtLib.parseCommands(commandsOf("(or (>= x 5) (= x 3))"), SemanticOverrides(), live).admit()

        problem.source.solveArms.single().restrictedTo(
            listOf(SourceColumns(IntArray(0), intArrayOf(problem.intVarNames.getValue("x")), IntArray(0))),
            ExecutionControl.Never,
        )

        assertTrue(live.isClosed)
    }

    @Test
    fun `the largest block should go on with the session on the whole script`() {
        val script = "${pigeonScript(pigeons = 4, holes = 3)} (declare-const q Bool) (assert q)"
        val commands = SExprReader(script).readAll()
        val live = SmtLiveSession(smtSessionScript(commands)).also { it.takeOpeningTurn(oneDecision) }
        val problem = SmtLib.parseCommands(commands, SemanticOverrides(), live).admit()
        val (small, large) = problem.boolVarNames.entries.partition { it.key == "q" }
            .toList().map { block -> SourceColumns(block.map { it.value }.toIntArray(), IntArray(0), IntArray(0)) }

        val arms = problem.source.solveArms.single().restrictedTo(listOf(small, large), ExecutionControl.Never)

        assertFalse(live.isSettled)
        assertNotNull(arms[1]).open(TheoryParams(), completing(SourceCompletion.Withheld)).use { worker ->
            assertIs<SolveResult.Unsat>(worker.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
        }
        assertTrue(live.isSettled)
    }

    @Test
    fun `opening turn should count lowering and propagation work against a shared node budget share`() {
        val budget = NodeBudget(100L)
        val live = SmtLiveSession(
            SmtSessionScript { stop ->
                stop.charge(10L * PROPAGATION_WORK_PER_NODE)
                SExprReader("(declare-const x Int) (assert (< 2 x 4))").readAll()
            },
            nodeBudget = budget,
        )

        live.use {
            it.takeOpeningTurn(SmtIncrementalQueryControls(nodeBudget = budget))

            assertTrue(it.isResumable)
            assertFalse(it.isSettled)
            assertEquals(0L, budget.spent)
        }
    }

    private fun repliesTo(
        script: String,
        controls: SmtIncrementalQueryControls = SmtIncrementalQueryControls(),
        solve: (SmtSessionSnapshot) -> SmtSessionResult,
    ): List<String> {
        val replies = ArrayList<String>()
        SmtLibSession.forSingleQuery(
            solve = solve,
            respond = replies::add,
            queryControls = { controls },
        ).use { it.execute(SExprReader(script)) }
        return replies
    }

    // The decisions the session of this problem still takes for a refutation.
    private fun refutedBySession(problem: SmtLibProblem): Double {
        val worker = problem.openSession()
        assertIs<SolveResult.Unsat>(worker.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
        return worker.stats.search.nodes.sum
    }

    private fun SmtLibProblem.openSession(): ResumableSolve =
        source.solveArms.single().open(TheoryParams(), completing(SourceCompletion.Withheld))

    private fun commandsOf(assertion: String): List<SExpr> =
        SExprReader("(declare-const x Int) (assert $assertion) (minimize x)").readAll()

    // A session that paused at its first model of the assertion, while it looks for the least x.
    private fun descending(assertion: String): SmtLiveSession =
        SmtLiveSession(smtSessionScript(commandsOf(assertion))).also {
            assertEquals(SmtLiveState.Paused, it.advance(ExecutionControl.Never) { false })
        }

    private fun completing(outcome: SourceCompletion) = object : SourcePointCompletion {
        override val work: Long get() = 0L
        override fun complete(point: SourcePoint, stop: ExecutionControl): SourceCompletion = outcome
        override fun close() = Unit
    }
}
