package com.eignex.klause.theory.smt

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.BranchCell
import com.eignex.klause.lp.BranchOptimum
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import kotlin.coroutines.cancellation.CancellationException

@InternalKlauseApi
enum class SmtDescentEnd {
    Infeasible,
    Optimal,

    // Nothing costs less than [SmtObjectiveDescent.bound], a cost that a point from outside has. The session holds no
    // model of that cost.
    Exhausted,
    Unbounded,

    // Models come arbitrarily close to [SmtObjectiveDescent.bound], and none reaches it.
    Unattained,
    Stopped,
}

// Minimizes [cost] over the models of one query by asking for ever cheaper ones. A bound on the cost is an assumption
// of a single check, so the session keeps what it learns and no later query is constrained. The cell of each model
// says how far its own choices reach: a descending ray proves the cost unbounded, and any other value it names is
// asked of the session, so that every reported cost belongs to a model the session found and [admits] checked.
//
// Nothing caps the rounds. Every linear cell is left at its optimum and a query has finitely many of them, while an
// integral cost is halved in on between a refuted value and the best model. Over products a cost can fall forever,
// which only the limits of the query end.
//
// The descent pauses where its open check does, a cut included, and after each admitted model. The session takes
// nothing else while the descent is open.
@InternalKlauseApi
class SmtObjectiveDescent(
    private val session: SmtTermSession,
    private val cost: SmtTerm,
    private val assumptions: List<SmtTerm> = emptyList(),
    private var controls: SmtIncrementalQueryControls = SmtIncrementalQueryControls(),
    private var probe: SmtProbeLimits = SmtProbeLimits.None,
    private val minimizeCore: Boolean = false,
    private val pauseBeforeDecision: () -> Boolean = { false },
    private val cut: ExecutionControl = ExecutionControl.Never,
    // The least cost known of a point outside the session. The descent then looks for cheaper models only.
    private val standing: () -> BigFraction? = { null },
    private val admits: (SmtTermModel, BigFraction) -> Boolean,
) : AutoCloseable {
    private val integral = cost.sort == SmtTermSort.Int
    private val models = ArrayList<BigFraction>()
    private var outside: BigFraction? = null

    // A value that no model reaches or undercuts.
    private var refuted: BigFraction? = null
    private var stride = BigFraction.ONE
    private var open: SmtSessionChecks.SmtTermCheck? = null
    private var settled = SmtCheckCounts()

    // The cost of each admitted model, the best one last.
    val costs: List<BigFraction> get() = models
    var end = SmtDescentEnd.Stopped
        private set

    // The answer to the first check. Without a standing cost it is the verdict on the query itself.
    var verdict: SmtTermCheckResult? = null
        private set

    // No model costs less than this value, and only an optimum reaches it.
    val bound: BigFraction? get() = when (end) {
        SmtDescentEnd.Optimal, SmtDescentEnd.Exhausted -> best
        SmtDescentEnd.Unattained, SmtDescentEnd.Stopped -> refuted
        SmtDescentEnd.Infeasible, SmtDescentEnd.Unbounded -> null
    }

    val counts: SmtCheckCounts get() = if (open == null) settled else settled + SmtCheckCounts(session)

    // As in [counts], read before every decision.
    val decisions: Long get() = settled.decisions + if (open == null) 0L else session.checks.decisions
    val refinements: Int get() = settled.refinements + if (open == null) 0 else session.checks.refinements

    // The least cost a model or an outside point has.
    private val best: BigFraction?
        get() {
            val own = models.lastOrNull() ?: return outside
            return outside?.takeIf { it < own } ?: own
        }

    private val steps = iterator<Unit> { end = start() }

    // Runs until the next pause, and answers whether the descent is over.
    fun advance(): Boolean {
        if (!steps.hasNext()) return true
        steps.next()
        return false
    }

    // Runs to the end and answers the verdict on the query itself.
    fun run(): SmtTermCheckResult {
        do {
            val over = advance()
        } while (!over)
        return checkNotNull(verdict)
    }

    override fun close() {
        open?.close()
    }

    private suspend fun SequenceScope<Unit>.start(): SmtDescentEnd {
        readStanding()
        val within = outside?.let { listOf(costWithin(it, strict = true)) }.orEmpty()
        val first = check(assumptions + within, minimizeCore)
        verdict = first
        return when (first) {
            is SmtTermCheckResult.Unsatisfiable ->
                if (outside == null) SmtDescentEnd.Infeasible else SmtDescentEnd.Exhausted
            is SmtTermCheckResult.Unknown -> SmtDescentEnd.Stopped
            is SmtTermCheckResult.Satisfiable -> if (admit(first.model)) descend() else SmtDescentEnd.Stopped
        }
    }

    private suspend fun SequenceScope<Unit>.descend(): SmtDescentEnd {
        if (session.constantRationalOrNull(cost) != null) return SmtDescentEnd.Optimal
        while (true) {
            readStanding()
            val least = checkNotNull(best)
            val reach = session.checks.optimum
            if (reach?.best is BranchOptimum.Unbounded) return SmtDescentEnd.Unbounded
            val limit = (reach?.best as? BranchOptimum.Limit)?.bound
            val known = refuted
            if (limit != null && known != null && limit <= known) return SmtDescentEnd.Unattained
            val goal = goalWithin(reach, least)
            if (goal != null) {
                if (improve(goal, strict = false) ?: return SmtDescentEnd.Stopped) continue
                refuted = goal
                if (goal == limit) return SmtDescentEnd.Unattained
            }
            // After a refuted goal the least improvement is asked for, which ends the descent at an optimum.
            if (integral && refuted?.let { it >= least - BigFraction.ONE } == true) return endAt(least)
            if (!(improve(least, strict = true) ?: return SmtDescentEnd.Stopped)) return endAt(least)
        }
    }

    // The end when nothing costs less than [least].
    private fun endAt(least: BigFraction): SmtDescentEnd =
        if (models.last() == least) SmtDescentEnd.Optimal else SmtDescentEnd.Exhausted

    private fun readStanding() {
        val value = standing()?.let { if (integral) it.ceil() else it } ?: return
        if (outside.let { it == null || value < it }) outside = value
    }

    // A value to ask for next, or null when nothing suggests one below [best] and above the refuted value.
    private fun goalWithin(reach: BranchCell.Optimum?, best: BigFraction): BigFraction? {
        val low = refuted
        val within = when (val optimum = reach?.best) {
            is BranchOptimum.Attained -> optimum.objective
            is BranchOptimum.Limit -> optimum.bound
            else -> null
        }?.takeIf { it < best }
        val goal = within ?: if (low != null) middle(low, best) else beyond(reach?.floor, best)
        return goal?.takeIf { it < best && (low == null || it > low) }
    }

    private fun middle(low: BigFraction, high: BigFraction): BigFraction {
        val middle = (low + high) * HALF
        return if (integral) middle.floor() else middle
    }

    // The relaxed bound of the cell, or a stride that doubles when the cell has nothing cheaper.
    private fun beyond(floor: BigFraction?, best: BigFraction): BigFraction? {
        val bound = if (integral) floor?.ceil() else floor
        if (bound != null && bound < best) return bound
        if (!integral) return null
        val step = stride
        stride += step
        return if (step == BigFraction.ONE) null else best - step
    }

    private fun costWithin(bound: BigFraction, strict: Boolean): SmtTerm {
        val value = if (integral) session.intConst(bound.num) else session.realConst(bound)
        return if (strict) session.lt(cost, value) else session.le(cost, value)
    }

    // Whether a model within the bound exists and is admitted, or null when that stays open.
    private suspend fun SequenceScope<Unit>.improve(bound: BigFraction, strict: Boolean): Boolean? = try {
        if (pauseBeforeDecision()) yield(Unit)
        when (val verdict = check(assumptions + costWithin(bound, strict), minimizeCore = false)) {
            is SmtTermCheckResult.Satisfiable -> if (admit(verdict.model)) true else null
            is SmtTermCheckResult.Unsatisfiable -> false
            is SmtTermCheckResult.Unknown -> null
        }
    } catch (_: CancellationException) {
        // The best model so far still answers the query.
        null
    }

    private suspend fun SequenceScope<Unit>.admit(model: SmtTermModel): Boolean {
        val value = if (integral) BigFraction.of(model.intValue(cost), BIG_ONE) else model.realValue(cost)
        if (!admits(model, value)) return false
        models += value
        yield(Unit)
        return true
    }

    // The checks of one query share its limits.
    private suspend fun SequenceScope<Unit>.check(assumed: List<SmtTerm>, minimizeCore: Boolean): SmtTermCheckResult {
        val running = session.openCheck(assumed, controls, minimizeCore, probe, cost, pauseBeforeDecision, cut)
        open = running
        var verdict = running.next()
        while (verdict == null) {
            yield(Unit)
            verdict = running.next()
        }
        open = null
        settled += SmtCheckCounts(session)
        controls = controls.copy(
            maxDecisions = decisionsLeft(controls.maxDecisions, session.checks.decisions),
            workLimit = workLeft(controls.workLimit, session.checks.work),
        )
        probe = probe.afterCheck(session)
        return verdict
    }

    private companion object {
        val HALF = BigFraction.of(1L, 2L)
    }
}

// What the checks of one query did.
@InternalKlauseApi
class SmtCheckCounts(
    val decisions: Long = 0L,
    val conflicts: Long = 0L,
    val restarts: Long = 0L,
    val learned: Long = 0L,
    val refinements: Int = 0,
) {
    constructor(session: SmtTermSession) : this(
        session.checks.decisions, session.checks.conflicts, session.checks.restarts, session.checks.learned,
        session.checks.refinements,
    )

    operator fun plus(other: SmtCheckCounts): SmtCheckCounts = SmtCheckCounts(
        decisions + other.decisions, conflicts + other.conflicts, restarts + other.restarts, learned + other.learned,
        refinements + other.refinements,
    )

    operator fun minus(other: SmtCheckCounts): SmtCheckCounts = SmtCheckCounts(
        decisions - other.decisions, conflicts - other.conflicts, restarts - other.restarts, learned - other.learned,
        refinements - other.refinements,
    )
}
