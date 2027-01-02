package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.resources.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.theory.smt.SmtCheckCounts
import com.eignex.klause.theory.smt.SmtDescentEnd
import com.eignex.klause.theory.smt.SmtIncrementalQueryControls
import com.eignex.klause.theory.smt.SmtObjectiveDescent
import com.eignex.klause.theory.smt.SmtProbeLimits
import com.eignex.klause.theory.smt.SmtSessionChecks
import com.eignex.klause.theory.smt.SmtTermCheckResult
import com.eignex.klause.theory.smt.SmtTermModel
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MutableExecutionControl
import com.eignex.klause.util.followStopControl
import com.eignex.klause.util.withBoundedPolling
import com.eignex.klause.util.work.counting
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.coroutines.cancellation.CancellationException

internal enum class SmtLiveState {
    Paused,

    // The question has its answer, or the session stopped for good.
    Over,

    // The session cannot hold the script.
    Declined,
}

// A script held in a session of its own and the one question it asks, advanced a turn at a time. Between turns the
// session keeps its terms, learned clauses, decision stack and theory states, so the next turn goes on where the last
// one paused, whoever gives it.
//
// Every model is checked against the script before it is handed out, so a mistake in lowering, search or model
// reconstruction cannot pass for an answer.
internal class SmtLiveSession(
    private val script: SmtSessionScript,
    private val nodeBudget: NodeBudget? = null,
    // Stops what is asked of a model while no turn runs.
    private val idle: ExecutionControl = ExecutionControl.Never,
    private val meterWork: Boolean = true,
) : AutoCloseable {
    private val turn = MutableExecutionControl(idle)
    private var pausing: () -> Boolean = { false }
    private var cutting = ExecutionControl.Never
    private val cut = followStopControl { cutting }.withBoundedPolling()

    // Counts the search of the session as well as its lowering.
    var work = 0L
        private set

    // What the session spent in the units of a portfolio, where a decision is one and other steps have the rate of
    // propagation.
    val nodeWork: Long get() = saturatedAdd(decisions, work / PROPAGATION_WORK_PER_NODE)
    private val sessionStop = (if (meterWork) turn.counting { work = saturatedAdd(work, it) } else turn)
        .withBoundedPolling()

    private var state = SmtLiveState.Paused
    private var interrupted = false
    private var remaining: Iterator<SExpr>? = null
    private val asserted = ArrayList<SExpr>()
    private val context = ArrayList<SExpr.SList>()
    private var session: SmtTermSession? = null
    private var probe: SmtProbeLimits = SmtProbeLimits.None
    private var admission: SmtModelAdmission? = null
    private var query: SmtSessionChecks.SmtTermCheck? = null
    private var checked: SmtTermCheckResult? = null

    // What is left of a closed session.
    private var answer: SmtSessionResult? = null
    private var spent: SmtCheckCounts? = null

    var backend: SmtLibIncrementalBackend? = null
        private set
    var descent: SmtObjectiveDescent? = null
        private set

    // The last model found, which is the cheapest one.
    var model: SmtTermModel? = null
        private set

    // The least cost known of a point from outside, below which the descent then looks.
    var standing: () -> BigFraction? = { null }

    val isClosed: Boolean get() = answer != null
    val isLowered: Boolean get() = session != null
    val isRefuted: Boolean
        get() = descent?.let { it.end == SmtDescentEnd.Infeasible } ?: (checked is SmtTermCheckResult.Unsatisfiable)

    val counts: SmtCheckCounts
        get() = spent ?: descent?.counts ?: session?.let { SmtCheckCounts(it) } ?: SmtCheckCounts()

    // As in [counts], read before every decision.
    val decisions: Long
        get() {
            spent?.let { return it.decisions }
            val running = descent
            return if (running != null) running.decisions else session?.checks?.decisions ?: 0L
        }

    // Runs until [pause] ends the turn, a cheaper model is found or the question is over. [pause] is asked before each
    // command of the script, each decision and each refinement of products. What follows a decision runs to its end
    // unless [cut] stops it. The next turn then keeps what the session learned and decides anew.
    fun advance(
        stop: ExecutionControl,
        cut: ExecutionControl = ExecutionControl.Never,
        pause: () -> Boolean,
    ): SmtLiveState {
        if (state != SmtLiveState.Paused) return state
        check(!isClosed) { "SMT session is closed" }
        turn.delegate = stop
        pausing = pause
        cutting = cut
        state = try {
            step()
        } catch (_: CancellationException) {
            interrupt()
        } catch (_: PolynomialSourceInterrupted) {
            interrupt()
        } catch (_: UnsupportedSmtException) {
            SmtLiveState.Declined
        } catch (_: PolynomialSourceRepresentationDeclined) {
            SmtLiveState.Declined
        } finally {
            turn.delegate = idle
            cutting = ExecutionControl.Never
        }
        return state
    }

    private fun interrupt(): SmtLiveState {
        interrupted = true
        return SmtLiveState.Over
    }

    private fun step(): SmtLiveState {
        val live = session ?: run {
            lower()?.let { return it }
            checkNotNull(session)
        }
        descent?.let { return if (it.advance()) SmtLiveState.Over else SmtLiveState.Paused }
        val running = query ?: live.openCheck(
            controls = controls(), minimizeCore = false, probe = probe, pauseBeforeDecision = { pausing() }, cut = cut,
        ).also { query = it }
        val verdict = running.next() ?: return SmtLiveState.Paused
        checked = verdict
        if (verdict is SmtTermCheckResult.Satisfiable) admit(verdict.model, cost = null)
        return SmtLiveState.Over
    }

    // Moves the script into the session a command at a time, so that a long one yields between turns, and asks its
    // question. Null once that is done.
    private fun lower(): SmtLiveState? {
        val held = backend ?: SmtLibIncrementalBackend(sessionStop).also { backend = it }
        val rest = remaining
            ?: script.commands(sessionStop)?.iterator()?.also { remaining = it }
            ?: return SmtLiveState.Declined
        while (true) {
            if (pausing()) return SmtLiveState.Paused
            if (!rest.hasNext()) break
            val command = rest.next()
            if (!held.onSourceCommand(command)) return SmtLiveState.Declined
            when (command.headText) {
                "assert" -> asserted.add((command as SExpr.SList).items[1])
                "minimize", "maximize" -> Unit
                else -> context.add(command as SExpr.SList)
            }
        }
        remaining = null
        val live = checkNotNull(held.activeSession)
        // Product-free nonlinear-logic scripts keep full relaxation and comparison branching.
        probe = if (held.isNonlinearLogic && !live.hasNonlinearProducts()) {
            SmtProbeLimits(maxRefinements = 0)
        } else {
            SmtProbeLimits.None
        }
        admission = SmtModelAdmission(held, { asserted }, emptyList(), { context }, ExecutionControl.Never)
        descent = held.objective?.let {
            SmtObjectiveDescent(
                live, it.cost, controls = controls(), probe = probe, pauseBeforeDecision = { pausing() }, cut = cut,
                standing = { standing() }, admits = ::admit,
            )
        }
        session = live
        return null
    }

    // The limits of a turn end it through its stop and its pause.
    private fun controls() = SmtIncrementalQueryControls(nodeBudget = nodeBudget)

    private fun admit(found: SmtTermModel, cost: BigFraction?): Boolean {
        if (!checkNotNull(admission).admits(found, cost)) return false
        model = found
        return true
    }

    // The answer so far, in which the cheapest model stands while the question is open.
    fun result(): SmtSessionResult {
        answer?.let { return it }
        val held = backend ?: return SmtSessionResult("unknown", reasonUnknown = unknownReason())
        val found = admission?.model
        val status = if (found != null) "sat" else if (isRefuted) "unsat" else "unknown"
        return held.resultOf(status, found, unknownReason().takeIf { status == "unknown" }, descent)
    }

    private fun unknownReason(): String {
        val verdict = descent?.verdict ?: checked
        if (verdict is SmtTermCheckResult.Unknown) return verdict.reason
        return if (interrupted) "interrupted" else admission?.refutation.orEmpty().ifEmpty { "incomplete" }
    }

    // Lets go of the session. Its answer and its counts stay.
    override fun close() {
        if (isClosed) return
        answer = result()
        spent = counts
        try {
            query?.close()
            descent?.close()
        } finally {
            val held = backend
            backend = null
            session = null
            admission = null
            query = null
            descent = null
            model = null
            checked = null
            remaining = null
            asserted.clear()
            pausing = { false }
            standing = { null }
            held?.close()
        }
    }
}
