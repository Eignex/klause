package com.eignex.klause.solver.search

import com.eignex.klause.util.lubyN
import kotlin.random.Random

/** Notified for each Boolean variable a retraction frees. */
fun interface SearchUnassignListener {
    /** [variable] is unassigned again. */
    fun onUnassign(variable: Int)

    /** [variable] is unassigned again after holding [value]. */
    fun onUnassign(variable: Int, value: Boolean) {
        onUnassign(variable)
    }
}

/**
 * Boolean branching driven by a substrate-neutral [VariableBranching], seeing the session only through
 * [BranchingState]. Conflicts are attributed from the asserting clause, which names every participating
 * variable, rather than only the failed decision. Polarity uses phase saving (Pipatsrisawat and Darwiche,
 * "A Lightweight Component Caching Scheme for Satisfiability Solvers", SAT 2007,
 * https://doi.org/10.1007/978-3-540-72788-0_28), defaulting to false-before-true for variables that have
 * not been retracted yet, as in [BooleanBranching.SourceOrder].
 */
class HeuristicBooleanBranching internal constructor(
    private val heuristic: VariableBranching<BranchingState>,
    numBoolVars: Int,
    private val rng: Random,
    private val savedPhase: ByteArray,
) : BooleanBranching,
    SearchRunObserver,
    SearchUnassignListener {
    /** Create heuristic Boolean branching over [numBoolVars] variables with fresh saved phases. */
    constructor(
        heuristic: VariableBranching<BranchingState>,
        numBoolVars: Int,
        rng: Random = Random(0),
    ) : this(heuristic, numBoolVars, rng, ByteArray(numBoolVars))

    private val state = SessionBranchingState(numBoolVars)

    // The decision whose conflict has not been attributed yet. A conflict that goes on to produce an
    // asserting clause is bumped from that clause instead, so each conflict decays the activity
    // increment exactly once however it was resolved.
    private var pendingConflict: SearchDecision? = null
    private var conflictPending = false

    override fun alternatives(context: SearchContext): List<SearchDecision>? {
        state.context = context
        val variable = when (val picked = heuristic.pick(state, rng)) {
            null -> return null
            is VarRef.Bool -> picked.varId
            is VarRef.IntVar -> error("Boolean branching was offered integer variable ${picked.varId}")
        }
        val first = if (variable in savedPhase.indices && savedPhase[variable] == PHASE_TRUE) {
            variable shl 1
        } else {
            (variable shl 1) or 1
        }
        return listOf(SearchDecision.Bool(first), SearchDecision.Bool(first xor 1))
    }

    override fun onConflict(decision: SearchDecision?) {
        flushPendingConflict()
        pendingConflict = decision
        conflictPending = true
    }

    override fun onLearnedConflict(conflict: SearchLearnedConflict) {
        val literals = conflict.guardLiterals
        val bools = IntArray(literals.size) { literals[it] ushr 1 }
        heuristic.onConflict(failedVariable(), BranchingConflict(bools))
        pendingConflict = null
        conflictPending = false
    }

    override fun onRestart(decisions: Long) {
        flushPendingConflict()
        heuristic.onRestart()
    }

    override fun onUnassign(variable: Int) {
        if (heuristic.tracksUnassign) heuristic.onUnassign(VarRef.Bool(variable))
    }

    override fun onUnassign(variable: Int, value: Boolean) {
        if (variable in savedPhase.indices) {
            savedPhase[variable] = if (value) PHASE_TRUE else PHASE_FALSE
        }
        onUnassign(variable)
    }

    // A conflict that produced no asserting clause is attributed to the decision that failed.
    private fun flushPendingConflict() {
        if (!conflictPending) return
        conflictPending = false
        val failed = failedVariable()
        pendingConflict = null
        if (failed != null) heuristic.onConflict(failed, BranchingConflict.Empty)
    }

    private fun failedVariable(): VarRef.Bool? =
        (pendingConflict as? SearchDecision.Bool)?.let { VarRef.Bool(it.literal ushr 1) }

    internal companion object {
        const val PHASE_FALSE: Byte = 1
        const val PHASE_TRUE: Byte = 2
    }
}

// Runs `lubyN(idx) * base` decisions per run (Luby, Sinclair and Zuckerman, "Optimal speedup of Las Vegas
// algorithms", Inf. Process. Lett. 47, 1993, https://doi.org/10.1016/0020-0190(93)90029-9).
internal class LubySearchRestart(private val base: Long) : SearchRestartPolicy {
    init {
        require(base > 0L) { "Luby restart base must be positive" }
    }

    private var lubyIdx = 1L
    private var perRunBudget = Long.MAX_VALUE

    override fun beginRun() {
        val limit = lubyN(lubyIdx)
        perRunBudget = if (limit > Long.MAX_VALUE / base) Long.MAX_VALUE else limit * base
    }

    override fun shouldRestart(decisionsThisRun: Long): Boolean = decisionsThisRun >= perRunBudget

    override fun onRestart() {
        lubyIdx++
    }
}

internal class ActivityRestartBooleanBranching(
    private val numBoolVars: Int,
    private val initialDecisions: Long,
    private val subsequentRestart: SearchRestartPolicy = SearchRestart.Never,
) : BooleanBranching, SearchRestartPolicy, SearchRunObserver, SearchUnassignListener {
    private val sourceOrder = BooleanBranching.SourceOrder(numBoolVars)
    private val savedPhase = ByteArray(numBoolVars)
    private var activity: HeuristicBooleanBranching? = null

    override fun alternatives(context: SearchContext): List<SearchDecision>? =
        (activity ?: sourceOrder).alternatives(context)

    override fun beginRun() {
        if (activity != null) subsequentRestart.beginRun()
    }

    override fun recordConflict(lbd: Int, trailSize: Int) {
        if (activity != null) subsequentRestart.recordConflict(lbd, trailSize)
    }

    override fun shouldRestart(decisionsThisRun: Long): Boolean = if (activity == null) {
        decisionsThisRun >= initialDecisions
    } else {
        subsequentRestart.shouldRestart(decisionsThisRun)
    }

    override fun onRestart() {
        if (activity == null) {
            activity = HeuristicBooleanBranching(Vsids(), numBoolVars, Random(0), savedPhase)
        } else {
            subsequentRestart.onRestart()
        }
    }

    override fun onRestart(decisions: Long) {
        activity?.onRestart(decisions)
    }

    override fun onSolution() {
        if (activity != null) subsequentRestart.onSolution()
    }

    override fun onConflict(decision: SearchDecision?) {
        activity?.onConflict(decision)
    }

    override fun onLearnedConflict(conflict: SearchLearnedConflict) {
        activity?.onLearnedConflict(conflict)
    }

    override fun onUnassign(variable: Int) {
        activity?.onUnassign(variable)
    }

    override fun onUnassign(variable: Int, value: Boolean) {
        val active = activity
        if (active != null) {
            active.onUnassign(variable, value)
        } else if (variable in savedPhase.indices) {
            savedPhase[variable] = if (value) {
                HeuristicBooleanBranching.PHASE_TRUE
            } else {
                HeuristicBooleanBranching.PHASE_FALSE
            }
        }
    }
}

// No integer columns are offered: an integer split stays with the component that owns its domain.
private class SessionBranchingState(override val numBoolVars: Int) : BranchingState {
    var context: SearchContext? = null

    override val numIntVars: Int get() = 0

    override fun needsBoolDecision(variable: Int): Boolean = checkNotNull(context).boolValue(variable) == null

    override fun needsIntDecision(variable: Int): Boolean = false
}
