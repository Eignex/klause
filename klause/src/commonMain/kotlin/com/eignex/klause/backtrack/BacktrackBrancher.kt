package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainCompactDiffnEnds
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.IndomainRandom
import com.eignex.klause.backtrack.selector.RegressionVariableSelector
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.backtrack.selector.boundsMidpoint
import com.eignex.klause.backtrack.selector.needsConflictFactors
import com.eignex.klause.backtrack.selector.needsPropagationImplied
import com.eignex.klause.backtrack.selector.primitiveUnassignOrNull
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.LeafColumns
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.VariableUndoListener
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.stats.SolveStatsSink
import kotlin.random.Random

// Columns no factor declares and the objective gives no term, completed at leaves. Only CP factors declare what
// they read, while a componentFactory component may read any column through the shared trail, so a search with
// such components decides every column (null).
internal fun BacktrackParams.leafColumns(
    session: PropagationSession,
    objective: LinearObjective? = null,
): LeafColumns? {
    val unread = (if (componentFactory == null) session.projection.unreadColumns else null) ?: return null
    return if (objective == null) unread
    else unread.withoutTerms(objective.boolWeightValues, objective.intCoefficientValues)
}

internal interface TunableVariableSelector : VariableSelector {
    fun withTuning(tuning: BacktrackTuning): VariableSelector
}

internal fun VariableSelector.freshWithTuning(tuning: BacktrackTuning): VariableSelector = when (this) {
    is RegressionVariableSelector -> withTuning(tuning)
    is TunableVariableSelector -> withTuning(tuning)
    else -> fresh()
}

internal class BacktrackBrancher(
    private val session: PropagationSession,
    params: BacktrackParams,
    private var sink: SolveStatsSink?,
    private val branching: BacktrackBranching = BacktrackBranching.Selectors,
    private val nativeConflict: () -> PropagationResult.Unsat? = { null },
    leafColumns: LeafColumns? = null,
    preferCompactDiffnEnds: Boolean = false,
    tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
) : SearchBrancher,
    SearchBranchAttemptObserver {
    // Node count from which the next restart may count root fixings. The count visits every variable, so it runs
    // at most once per that many nodes: one visit per node, amortized.
    private var nextRootCount = 0L
    private val variables = params.variableSelector.freshWithTuning(tuning)
    private val values = if (!preferCompactDiffnEnds && params.valueSelector === IndomainCompactDiffnEnds) {
        IndomainRandom
    } else params.valueSelector.fresh()
    private val phase = PhaseSaving(session.numBoolVars, session.problem.numIntVars, params)
    private val rng = Random(params.randomSeed ?: Random.Default.nextLong())
    private var onEvent = params.onEvent
    private var branchObserver = params.branchObserver
    private var restartCount = 0L

    // A replayed point leads every value order, restarts included, until a decision it led conflicts.
    private var hint: Sample? = null
    private val hinted = HashSet<SearchDecision>()

    init {
        session.completeAtLeaves(leafColumns)
        variables.onSessionCreated(session)
        session.collectConflictFactors = variables.needsConflictFactors()
        if (params.phaseSaving || params.targetPhasing) {
            val densePhase = phase.denseBoolPhase
            if (session.problem.numIntVars == 0 && densePhase != null) {
                session.flatBoolPhaseSink = densePhase
            } else {
                session.retractingListener = VariableUndoListener { phase.capture(it, session) }
            }
        }
        if (variables.tracksUnassign) {
            val primitive = variables.primitiveUnassignOrNull()
            session.primitiveUnassignListener = if (primitive != null) {
                if (session.problem.numIntVars == 0) {
                    VariableUndoListener { primitive.onUnassignBool(it) }
                } else {
                    VariableUndoListener { encoded ->
                        val numBool = session.numBoolVars
                        if (encoded < numBool) {
                            primitive.onUnassignBool(encoded)
                        } else {
                            primitive.onUnassignInt(encoded - numBool)
                        }
                    }
                }
            } else {
                VariableUndoListener { encoded ->
                    val numBool = session.numBoolVars
                    variables.onUnassign(
                        if (encoded < numBool) VarRef.Bool(encoded) else VarRef.IntVar(encoded - numBool),
                    )
                }
            }
        }
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        val baseline = branching.pick(session)
            ?.takeIf(::isOpen)
            ?: variables.pick(session, rng)
            ?: return null
        val variable = if (hint == null) branching.refineVariable(session, baseline).takeIf(::isOpen) ?: baseline
        else baseline
        branching.onBranch(variable)
        if (variable is VarRef.Bool && branching === BacktrackBranching.Selectors && hint == null) {
            fastBoolAlternatives(variable.varId)?.let { return it }
        }
        val preferred = branching.orderValues(
            variable,
            phase.applyPhase(variable, values.values(session, variable, rng), rng),
        )
        val replayed = hint?.let { hintedValue(variable, it) }
        val ordered = if (replayed == null) preferred else sequenceOf(replayed) + preferred.filter { it != replayed }
        val alternatives = when (variable) {
            is VarRef.Bool -> ordered.map { value ->
                require(value == 0L || value == 1L) { "Boolean selector produced $value" }
                SearchDecision.Bool(Lit.make(variable.varId, value != 0L))
            }.toList()

            // A probing selector offers nothing once it has refuted every value, so the node is dead. Null
            // would claim every column is fixed and surface the open domains' minima as a model.
            is VarRef.IntVar -> ordered.firstOrNull()?.let { splitIntAlternatives(session, variable, it) }
                ?: emptyList()
        }
        if (replayed != null) alternatives.firstOrNull()?.let(hinted::add)
        if (session.probeCancelled) {
            session.probeCancelled = false
            context.requestCancellationPoll()
        }
        return if (replayed == null) branching.orderAlternatives(variable, alternatives) else alternatives
    }

    private fun fastBoolAlternatives(varId: Int): List<SearchDecision>? {
        if (values !== IndomainMax && values !== IndomainMin && values !== IndomainRandom) return null
        val first = phase.preferredBool(varId, rng) ?: when (values) {
            IndomainMax -> true
            IndomainMin -> false
            else -> rng.nextBoolean()
        }
        return listOf(
            SearchDecision.Bool(Lit.make(varId, first)),
            SearchDecision.Bool(Lit.make(varId, !first)),
        )
    }

    private fun isOpen(variable: VarRef): Boolean = when (variable) {
        is VarRef.Bool -> session.needsBoolDecision(variable.varId)
        is VarRef.IntVar -> session.needsIntDecision(variable.varId)
    }

    private fun hintedValue(variable: VarRef, point: Sample): Long? = when (variable) {
        is VarRef.Bool -> if (point.boolValue(variable.varId)) 1L else 0L
        is VarRef.IntVar -> point.intValue(variable.varId).takeIf { it in session.intDomain(variable.varId) }
    }

    private fun clearHint() {
        hint = null
        hinted.clear()
    }

    internal fun onBoolVarsGrown(newCount: Int) {
        phase.growBoolVars(newCount)
        if (session.flatBoolPhaseSink != null) session.flatBoolPhaseSink = phase.denseBoolPhase
        if (variables is RegressionVariableSelector) variables.growBoolVars(newCount)
    }

    internal fun resetForQuery(
        sink: SolveStatsSink?,
        onEvent: ((SearchEvent) -> Unit)?,
        branchObserver: SearchBranchAttemptObserver?,
    ) {
        this.sink = sink
        this.onEvent = onEvent
        this.branchObserver = branchObserver
        nextRootCount = 0L
        restartCount = 0L
        clearHint()
    }

    override fun onAttempt(decision: SearchDecision, context: SearchContext) {
        branchObserver?.onAttempt(decision, context)
        branchObserver.observeGuidance(PooledGuidanceKind.ATTEMPT) {
            PooledGuidanceObservation(PooledGuidanceKind.ATTEMPT, hint != null,
                decision = decision.guidanceText(), level = context.decisionLevel)
        }
    }

    override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
        branching.onCommit(decision, decisionLevel)
        branchObserver?.onCommit(decision, decisionLevel)
        branchObserver.observeGuidance(PooledGuidanceKind.COMMIT) {
            PooledGuidanceObservation(PooledGuidanceKind.COMMIT, hint != null,
                decision = decision.guidanceText(), level = decisionLevel)
        }
        val (variable, value) = decision.asSelectorDecision() ?: return
        variables.onCommit(variable)
        values.onCommit(variable, value)
        phase.capture(variable, session)
        sink?.search?.observeNode(decisionLevel)
    }

    override fun onConflict(decision: SearchDecision?) {
        sink?.search?.observeFail()
        // Snapshot the deepest conflict-free prefix once at the peak of a descent rather than on every commit.
        phase.captureTargetIfDeeper(session, session.assignedBoolCount)
        // A prune without a decision, or a refuted hinted decision, shows the replayed point cannot lead further.
        if (decision == null || decision in hinted) clearHint()
        val (variable, value) = decision?.asSelectorDecision() ?: return
        val conflict = nativeConflict()
        if (conflict == null) variables.onConflict(variable) else variables.onConflict(variable, conflict)
        values.onConflict(variable, value)
        phase.onConflictTick()
    }

    fun onCascadeConflict(conflict: PropagationResult.Unsat) {
        sink?.search?.observeFail()
        phase.captureTargetIfDeeper(session, session.assignedBoolCount)
        clearHint()
        variables.onConflict(null, BranchingConflict(conflict.conflictBools, conflict.conflictInts))
        phase.onConflictTick()
    }

    internal fun attachTo(cp: CpSearchComponent) {
        if (variables.needsPropagationImplied()) {
            cp.propagationObserver = ::onPropagation
        } else {
            cp.propagationCountObserver = ::onPropagationCount
        }
        cp.cascadeConflictObserver = ::onCascadeConflict
    }

    fun onPropagationCount(count: Int) {
        sink?.search?.observePropagation(count.toLong())
    }

    fun onPropagation(implied: PropagationResult.Implied) {
        variables.onPropagation(implied)
        val deductions = implied.deductions
        val count = implied.numBools + implied.numInts + deductions.intMinKeys.size + deductions.intMaxKeys.size +
            deductions.intHoleVarIds.size + deductions.intSetKeys.size
        sink?.search?.observePropagation(count.toLong())
    }

    override fun onLearnedConflict(conflict: com.eignex.klause.solver.search.SearchLearnedConflict) {
        sink?.search?.observeLearned(conflict.guardLiterals, conflict.lbd)
    }

    override fun onRestart(decisions: Long) {
        branching.onRestart()
        variables.onRestart()
        values.onRestart()
        sink?.search?.observeRestart()
        sink?.search?.let { search ->
            if (search.nodeCount >= nextRootCount) {
                search.observeRootFixed(session.fixedVariableCount())
                nextRootCount = search.nodeCount + session.numBoolVars + session.problem.numIntVars
            }
        }
        onEvent?.invoke(SearchEvent.Restart(++restartCount, decisions))
    }

    fun onSolution(sample: Sample) {
        branchObserver.observeGuidance(PooledGuidanceKind.LOCAL) {
            PooledGuidanceObservation(PooledGuidanceKind.LOCAL, hint != null)
        }
        clearHint()
        variables.onSolution(sample)
        values.onSolution(sample)
        phase.onSolution(sample)
    }

    fun importPooledSolution(sample: Sample, guideValues: Boolean = false, replay: Boolean = false) {
        if (guideValues && values is SolutionGuided) values.onSolution(sample)
        if (replay && sample.numBoolVars == session.numBoolVars &&
            sample.numIntVars == session.problem.numIntVars
        ) {
            hint = sample
            hinted.clear()
        }
        phase.onSolution(sample)
    }
}

internal fun splitIntAlternatives(
    session: PropagationSession,
    variable: VarRef.IntVar,
    preferred: Long,
): List<SearchDecision> {
    val domain = session.intDomain(variable.varId)
    check(domain.min < domain.max) { "selector chose fixed integer ${variable.varId}" }
    val split = when {
        (domain.spanOrNull() == null) && preferred > domain.min && preferred < domain.max -> preferred
        (domain.spanOrNull() == null) -> boundsMidpoint(domain)
        preferred >= domain.max -> domain.max - 1
        else -> maxOf(preferred, domain.min)
    }
    val lower = SearchDecision.IntAtMost(variable.varId, split)
    val upper = SearchDecision.IntAtLeast(variable.varId, split + 1)
    return if (preferred <= split) listOf(lower, upper) else listOf(upper, lower)
}

// Search-only branch guidance layered over the configured selectors.
internal interface BacktrackBranching {
    fun onBranch(variable: VarRef) {}

    fun onCommit(decision: SearchDecision, depth: Int) {}

    fun onRestart() {}

    fun pick(session: PropagationSession): VarRef? = null

    fun refineVariable(session: PropagationSession, baseline: VarRef): VarRef = baseline

    fun orderValues(variable: VarRef, values: Sequence<Long>): Sequence<Long> = values

    fun orderAlternatives(variable: VarRef, alternatives: List<SearchDecision>): List<SearchDecision> = alternatives

    data object Selectors : BacktrackBranching
}

private fun SearchDecision.asSelectorDecision(): Pair<VarRef, Long>? = when (this) {
    is SearchDecision.Bool -> VarRef.Bool(literal ushr 1) to if (literal and 1 == 0) 1L else 0L
    is SearchDecision.IntAtMost -> VarRef.IntVar(variable) to upper
    is SearchDecision.IntAtLeast -> VarRef.IntVar(variable) to lower
    is SearchDecision.IntEqual -> VarRef.IntVar(variable) to value
    is SearchDecision.Theory -> null
}
