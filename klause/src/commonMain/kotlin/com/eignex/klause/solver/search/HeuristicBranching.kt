package com.eignex.klause.solver.search

import com.eignex.util.numbers.LubyIterator
import kotlin.random.Random

/** Notified for each Boolean variable a retraction frees. */
fun interface SearchUnassignListener {
    /** [variable] is unassigned again. */
    fun onUnassign(variable: Int)
}

internal fun interface TrailUnassignListener {
    fun onUnassign(variable: Int, value: Boolean)
}

// Boolean-only heuristics can receive the trail id directly on every retraction.
internal interface BooleanVariableBranching : VariableBranching<BranchingState>, SearchUnassignListener {
    override val tracksUnassign: Boolean get() = true
    override fun onUnassign(varRef: VarRef) = onUnassign(varRef.varId)

    fun pickBool(state: BranchingState, rng: Random): Int = when (val picked = pick(state, rng)) {
        null -> -1
        is VarRef.Bool -> picked.varId
        is VarRef.IntVar -> error("Boolean branching was offered integer variable ${picked.varId}")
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
    savedPhase: ByteArray,
    private val atoms: SearchAtomRegistry? = null,
) : BooleanBranching,
    SearchRunObserver,
    SearchUnassignListener {
    /** Create heuristic Boolean branching over [numBoolVars] variables with fresh saved phases. */
    constructor(
        heuristic: VariableBranching<BranchingState>,
        numBoolVars: Int,
        rng: Random = Random(0),
    ) : this(heuristic, numBoolVars, rng, ByteArray(numBoolVars), null)

    /**
     * Create heuristic Boolean branching covering all source Booleans and dynamically registered atoms
     * in [atoms]. When [prioritizeSourceBools] is true, source Booleans are decided ahead of dynamic atoms.
     */
    constructor(
        atoms: SearchAtomRegistry,
        prioritizeSourceBools: Boolean = true,
        rng: Random = Random(0),
    ) : this(
        heuristic = if (prioritizeSourceBools) Vsids.tiered(atoms.sourceBooleanCount) else Vsids(),
        numBoolVars = atoms.booleanCount,
        rng = rng,
        savedPhase = ByteArray(atoms.booleanCount),
        atoms = atoms,
    )

    internal val tracksDynamicAtoms: Boolean get() = atoms != null

    private var savedPhase = savedPhase
    private val state = SessionBranchingState(numBoolVars, atoms)

    // The decision whose conflict has not been attributed yet. A conflict that goes on to produce an
    // asserting clause is bumped from that clause instead, so each conflict decays the activity
    // increment exactly once however it was resolved.
    private var pendingConflict: SearchDecision? = null
    private var pendingConflictBool: Int = -1
    private var conflictPending = false
    private var pendingTheoryAlternatives: List<SearchDecision>? = null

    internal fun nextBooleanLiteral(context: SearchContext): Int {
        state.bind(context)
        val variable = when (heuristic) {
            is Vsids -> heuristic.pickBool(state, rng)
            is BooleanVariableBranching -> heuristic.pickBool(state, rng)
            else -> when (val picked = heuristic.pick(state, rng)) {
                null -> -1
                is VarRef.Bool -> picked.varId
                is VarRef.IntVar -> error("Boolean branching was offered integer variable ${picked.varId}")
            }
        }
        if (variable < 0) return NO_BOOLEAN_LITERAL
        val first = if (variable in savedPhase.indices && savedPhase[variable] == PHASE_TRUE) {
            variable shl 1
        } else {
            (variable shl 1) or 1
        }
        val registry = atoms
        if (registry != null && registry.hasRegisteredTheoryAssertions) {
            val primary = registry.assertion(first)
            val secondary = registry.assertion(first xor 1)
            if (primary != null && secondary != null) {
                pendingTheoryAlternatives = listOf(SearchDecision.Theory(primary), SearchDecision.Theory(secondary))
                return FALLBACK_BOOLEAN_SPLIT
            }
        }
        return first
    }

    override fun alternatives(context: SearchContext): List<SearchDecision>? {
        pendingTheoryAlternatives?.let {
            pendingTheoryAlternatives = null
            return it
        }
        val literal = nextBooleanLiteral(context)
        if (literal == NO_BOOLEAN_LITERAL) return null
        if (literal == FALLBACK_BOOLEAN_SPLIT) {
            return pendingTheoryAlternatives.also { pendingTheoryAlternatives = null }
        }
        return BooleanAlternatives(literal)
    }

    override fun onCommitBoolean(literal: Int, decisionLevel: Int) = Unit

    override fun onConflict(decision: SearchDecision?) {
        flushPendingConflict()
        pendingConflict = decision
        pendingConflictBool = -1
        conflictPending = true
    }

    override fun onConflictBoolean(literal: Int) {
        flushPendingConflict()
        pendingConflict = null
        pendingConflictBool = literal ushr 1
        conflictPending = true
    }

    override fun onLearnedConflict(conflict: SearchLearnedConflict) {
        val literals = conflict.guardLiterals
        val bools = IntArray(literals.size) { literals[it] ushr 1 }
        heuristic.onConflict(failedVariable(), BranchingConflict(bools))
        pendingConflict = null
        pendingConflictBool = -1
        conflictPending = false
    }

    override fun onRestart(decisions: Long) {
        flushPendingConflict()
        pendingTheoryAlternatives = null
        heuristic.onRestart()
    }

    override fun onUnassign(variable: Int) {
        if (!heuristic.tracksUnassign) return
        when (heuristic) {
            is Vsids -> heuristic.onUnassignBool(variable)
            is BooleanVariableBranching -> heuristic.onUnassign(variable)
            else -> heuristic.onUnassign(VarRef.Bool(variable))
        }
    }

    internal fun onUnassignValue(variable: Int, value: Boolean) {
        if (variable >= 0) {
            if (atoms != null && variable >= savedPhase.size && variable < atoms.booleanCount) {
                savedPhase = savedPhase.copyOf(
                    maxOf(atoms.booleanCount, savedPhase.size * 2 + DYNAMIC_BOOL_GROWTH_SLACK),
                )
            }
            if (variable in savedPhase.indices) {
                savedPhase[variable] = if (value) PHASE_TRUE else PHASE_FALSE
            }
        }
        onUnassign(variable)
    }

    // A conflict that produced no asserting clause is attributed to the decision that failed.
    private fun flushPendingConflict() {
        if (!conflictPending) return
        conflictPending = false
        val failed = failedVariable()
        pendingConflict = null
        pendingConflictBool = -1
        if (failed != null) heuristic.onConflict(failed, BranchingConflict.Empty)
    }

    private fun failedVariable(): VarRef.Bool? {
        val boolVar = pendingConflictBool
        if (boolVar >= 0) return VarRef.Bool(boolVar)
        return when (val decision = pendingConflict) {
            is SearchDecision.Bool -> VarRef.Bool(decision.literal ushr 1)
            is SearchDecision.Theory -> (decision.decision as? RegisteredTheoryDecision)
                ?.let { VarRef.Bool(it.literal ushr 1) }
            else -> null
        }
    }

    internal companion object {
        const val PHASE_FALSE: Byte = 1
        const val PHASE_TRUE: Byte = 2
    }
}

// Runs `luby(i) * base` decisions per run (Luby, Sinclair and Zuckerman, "Optimal speedup of Las Vegas
// algorithms", Inf. Process. Lett. 47, 1993, https://doi.org/10.1016/0020-0190(93)90029-9).
internal class LubySearchRestart(private val base: Long) : SearchRestartPolicy {
    init {
        require(base > 0L) { "Luby restart base must be positive" }
    }

    private val luby = LubyIterator()
    private var perRunBudget = Long.MAX_VALUE

    override fun beginRun() {
        // Saturate instead of overflowing on a late run.
        val limit = luby.value
        perRunBudget = if (limit > Long.MAX_VALUE / base) Long.MAX_VALUE else limit * base
    }

    override fun shouldRestart(decisionsThisRun: Long): Boolean = decisionsThisRun >= perRunBudget

    override fun onRestart() {
        luby.advance()
    }
}

// LBD exponential-moving-average restart with trail blocking (Biere and Fröhlich, "Evaluating CDCL Restart
// Schemes", POS 2015, https://doi.org/10.29007/89dw). Restarts when recent learned LBD exceeds the slow
// average by [restartMargin] after [warmupConflicts], unless the current trail exceeds [blockingFactor] times
// its recent moving average (tracked at [trailAlpha] so a sustained deep unsat plateau adapts instead of
// suppressing restarts for thousands of conflicts).
internal class EmaSearchRestart(
    private val fastAlpha: Double = EMA_RESTART_FAST_ALPHA,
    private val slowAlpha: Double = EMA_RESTART_SLOW_ALPHA,
    private val trailAlpha: Double = EMA_RESTART_TRAIL_ALPHA,
    private val restartMargin: Double = EMA_RESTART_MARGIN,
    private val blockingFactor: Double = EMA_RESTART_BLOCKING_FACTOR,
    private val warmupConflicts: Int = EMA_RESTART_WARMUP_CONFLICTS,
) : SearchRestartPolicy {
    init {
        require(fastAlpha in 0.0..1.0 && fastAlpha > 0.0) { "fastAlpha must be in (0, 1], got $fastAlpha" }
        require(slowAlpha in 0.0..1.0 && slowAlpha > 0.0) { "slowAlpha must be in (0, 1], got $slowAlpha" }
        require(trailAlpha in 0.0..1.0 && trailAlpha > 0.0) { "trailAlpha must be in (0, 1], got $trailAlpha" }
        require(restartMargin > 0.0) { "restartMargin must be positive, got $restartMargin" }
        require(blockingFactor > 0.0) { "blockingFactor must be positive, got $blockingFactor" }
        require(warmupConflicts >= 0) { "warmupConflicts must be non-negative, got $warmupConflicts" }
    }

    // Biased moving sums paired with cumulative weights `1 - (1 - alpha)^n` so early conflicts are
    // debiased to their true weighted mean instead of letting conflict #1 dominate the averages.
    private var fastLbd = 0.0
    private var fastWeight = 0.0
    private var slowLbd = 0.0
    private var slowWeight = 0.0
    private var trailEma = 0.0
    private var trailWeight = 0.0
    private var totalConflicts = 0L
    private var conflictsSinceRestart = 0L
    private var restartRequested = false

    // Solve-wide conflict count seen by this policy.
    internal val conflictCount: Long
        get() = totalConflicts

    // True once solve-wide conflicts have reached [warmupConflicts].
    internal val warmedUp: Boolean
        get() = totalConflicts >= warmupConflicts

    // True once both the solve and the current run have enough conflicts for EMA to evaluate restarts.
    internal val activeThisRun: Boolean
        get() = warmedUp && conflictsSinceRestart >= warmupConflicts

    override fun beginRun() {
        restartRequested = false
    }

    override fun recordConflict(lbd: Int, trailSize: Int) {
        totalConflicts++
        conflictsSinceRestart++
        val lbdValue = maxOf(1, lbd).toDouble()
        val trailValue = trailSize.toDouble()
        fastLbd += fastAlpha * (lbdValue - fastLbd)
        fastWeight += fastAlpha * (1.0 - fastWeight)
        slowLbd += slowAlpha * (lbdValue - slowLbd)
        slowWeight += slowAlpha * (1.0 - slowWeight)
        trailEma += trailAlpha * (trailValue - trailEma)
        trailWeight += trailAlpha * (1.0 - trailWeight)
        if (!activeThisRun) return
        if (trailValue > blockingFactor * (trailEma / trailWeight)) {
            restartRequested = false
            return
        }
        restartRequested = (fastLbd / fastWeight) * restartMargin > (slowLbd / slowWeight)
    }

    override fun shouldRestart(decisionsThisRun: Long): Boolean = restartRequested

    override fun onRestart() {
        fastLbd = 0.0
        fastWeight = 0.0
        conflictsSinceRestart = 0L
        restartRequested = false
    }

    override fun onSolution() {
        restartRequested = false
    }
}

// No integer columns are offered: an integer split stays with the component that owns its domain.
private class SessionBranchingState(
    private val fixedBoolCount: Int,
    private val atoms: SearchAtomRegistry?,
) : BranchingState {
    private var context: SearchContext? = null
    private var trail: SearchTrail? = null

    fun bind(context: SearchContext) {
        if (this.context === context) return
        this.context = context
        this.trail = (context as? SearchSession)?.trail
    }

    override val numBoolVars: Int get() = atoms?.booleanCount ?: fixedBoolCount

    override val numIntVars: Int get() = 0

    override fun needsBoolDecision(variable: Int): Boolean {
        val boundTrail = trail
        return if (boundTrail != null) {
            boundTrail.rawBoolValue(variable) < 0
        } else {
            checkNotNull(context).boolValue(variable) == null
        }
    }

    override fun needsIntDecision(variable: Int): Boolean = false
}
