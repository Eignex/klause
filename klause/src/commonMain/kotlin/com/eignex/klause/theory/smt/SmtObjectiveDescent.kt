package com.eignex.klause.theory.smt

import com.eignex.klause.lp.BranchCell
import com.eignex.klause.lp.BranchOptimum
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import kotlin.coroutines.cancellation.CancellationException

internal enum class SmtDescentEnd {
    Optimal,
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
internal class SmtObjectiveDescent(
    private val session: SmtTermSession,
    private val cost: SmtTerm,
    private val assumptions: List<SmtTerm>,
    private var controls: SmtIncrementalQueryControls,
    private var probe: SmtProbeLimits,
    private val admits: (SmtTermModel, BigFraction) -> Boolean,
) {
    private val integral = cost.sort == SmtTermSort.Int
    private val models = ArrayList<BigFraction>()

    // A value that no model reaches or undercuts.
    private var refuted: BigFraction? = null
    private var stride = BigFraction.ONE

    // The cost of each admitted model, the best one last.
    val costs: List<BigFraction> get() = models
    var end = SmtDescentEnd.Stopped
        private set

    // No model costs less than this value, and only an optimum reaches it.
    val bound: BigFraction? get() = when (end) {
        SmtDescentEnd.Optimal -> models.last()
        SmtDescentEnd.Unattained, SmtDescentEnd.Stopped -> refuted
        SmtDescentEnd.Unbounded -> null
    }
    var counts = SmtCheckCounts()
        private set

    // Answers the verdict on the query itself, which the cost has no part in.
    fun run(minimizeCore: Boolean): SmtTermCheckResult {
        val verdict = check(assumptions, minimizeCore)
        if (verdict is SmtTermCheckResult.Satisfiable && admit(verdict.model)) end = descend()
        return verdict
    }

    private fun descend(): SmtDescentEnd {
        if (session.constantRationalOrNull(cost) != null) return SmtDescentEnd.Optimal
        while (true) {
            val reach = session.lastCheckOptimum
            if (reach?.best == BranchOptimum.Unbounded) return SmtDescentEnd.Unbounded
            val limit = (reach?.best as? BranchOptimum.Limit)?.bound
            val known = refuted
            if (limit != null && known != null && limit <= known) return SmtDescentEnd.Unattained
            val goal = goalWithin(reach)
            if (goal != null) {
                if (improve(goal, strict = false) ?: return SmtDescentEnd.Stopped) continue
                refuted = goal
                if (goal == limit) return SmtDescentEnd.Unattained
            }
            // After a refuted goal the least improvement is asked for, which ends the descent at an optimum.
            val best = models.last()
            if (integral && refuted?.let { it >= best - BigFraction.ONE } == true) return SmtDescentEnd.Optimal
            if (!(improve(best, strict = true) ?: return SmtDescentEnd.Stopped)) return SmtDescentEnd.Optimal
        }
    }

    // A value to ask for next, or null when nothing suggests one below the best model and above the refuted value.
    private fun goalWithin(reach: BranchCell.Optimum?): BigFraction? {
        val best = models.last()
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

    // Whether a model within the bound exists and is admitted, or null when that stays open.
    private fun improve(bound: BigFraction, strict: Boolean): Boolean? = try {
        val value = if (integral) session.intConst(bound.num) else session.realConst(bound)
        val within = if (strict) session.lt(cost, value) else session.le(cost, value)
        when (val verdict = check(assumptions + within, minimizeCore = false)) {
            is SmtTermCheckResult.Satisfiable -> if (admit(verdict.model)) true else null
            is SmtTermCheckResult.Unsatisfiable -> false
            is SmtTermCheckResult.Unknown -> null
        }
    } catch (_: CancellationException) {
        // The best model so far still answers the query.
        null
    }

    private fun admit(model: SmtTermModel): Boolean {
        val value = if (integral) BigFraction.of(model.intValue(cost), BIG_ONE) else model.realValue(cost)
        if (!admits(model, value)) return false
        models += value
        return true
    }

    // The checks of one query share its limits.
    private fun check(assumed: List<SmtTerm>, minimizeCore: Boolean): SmtTermCheckResult {
        val verdict = session.checkSatWithProbe(assumed, controls, minimizeCore, probe, cost)
        counts += SmtCheckCounts(session)
        controls = controls.copy(
            maxDecisions = decisionsLeft(controls.maxDecisions, session.lastCheckDecisions),
            workLimit = workLeft(controls.workLimit, session.lastCheckWork),
        )
        probe = probe.afterCheck(session)
        return verdict
    }

    private companion object {
        val HALF = BigFraction.of(1L, 2L)
    }
}

// What the checks of one query did.
internal class SmtCheckCounts(
    val decisions: Long = 0L,
    val conflicts: Long = 0L,
    val restarts: Long = 0L,
    val learned: Long = 0L,
) {
    constructor(session: SmtTermSession) : this(
        session.lastCheckDecisions, session.lastCheckConflicts, session.lastCheckRestarts, session.lastCheckLearned,
    )

    operator fun plus(other: SmtCheckCounts): SmtCheckCounts = SmtCheckCounts(
        decisions + other.decisions, conflicts + other.conflicts, restarts + other.restarts, learned + other.learned,
    )
}
