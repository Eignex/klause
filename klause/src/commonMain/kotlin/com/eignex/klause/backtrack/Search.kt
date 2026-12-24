package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.bounding.hasDefaultNumericalSettings
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.ConflictAnalyzer
import com.eignex.klause.propagation.CpBranching
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.LeafColumns
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.RetainedBooleanClause
import com.eignex.klause.propagation.VarKind
import com.eignex.klause.propagation.baked
import com.eignex.klause.propagation.projectSeedCore
import com.eignex.klause.propagation.projectTreeCore
import com.eignex.klause.result.UnsatCore
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentSubscription
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.BooleanBranching
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.FiniteFactorEnforcer
import com.eignex.klause.solver.search.PreparingSearchComponent
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchDecisionBudget
import com.eignex.klause.solver.search.SearchExecutionAccounting
import com.eignex.klause.solver.search.SearchExecutionControlAdapter
import com.eignex.klause.solver.search.SearchInvocationResources
import com.eignex.klause.solver.search.SearchLearnedDbParams
import com.eignex.klause.solver.search.SearchModelContinuation
import com.eignex.klause.solver.search.SearchModelDisposition
import com.eignex.klause.solver.search.SearchModelPolicy
import com.eignex.klause.solver.search.SearchNodeDisposition
import com.eignex.klause.solver.search.SearchNodePolicy
import com.eignex.klause.solver.search.SearchRun
import com.eignex.klause.solver.search.SearchRunDisposition
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchRunLifecycle
import com.eignex.klause.solver.search.SearchRunObserver
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.search.SearchStopCause
import com.eignex.klause.solver.search.SearchTraversalPolicy
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.stats.ValueOrderingStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cancelledWhen
import com.eignex.klause.util.pollStop
import com.eignex.klause.util.runAll
import com.eignex.klause.util.workScheduled
import com.eignex.util.arrays.emptyIntArray

// Null when there is no assumption layer or no level was touched.
internal fun BacktrackSolver.projectTouchedToAssumptions(input: Assumptions, levels: IntArray): Assumptions? {
    if (input.isEmpty || levels.isEmpty()) return null
    return projectSeedConflictToAssumptions(input, levels)
}

// Seed order is bools first, one level each from 1 in `Assumptions.boolKeys` order, then ints from
// `numBools + 1`. Levels outside the seed range are dropped so the result stays a subset of the input.
internal fun projectSeedConflictToAssumptions(input: Assumptions, conflictLevels: IntArray): Assumptions {
    if (!input.deductions.isEmpty) return input
    val nb = input.boolKeys.size
    val ni = input.intKeys.size
    val boolHit = BooleanArray(nb)
    val intHit = BooleanArray(ni)
    for (lvl in conflictLevels) {
        val idx = lvl - 1
        if (idx in 0 until nb) {
            boolHit[idx] = true
        } else if (idx in nb until nb + ni) {
            intHit[idx - nb] = true
        }
    }
    var bc = 0
    for (h in boolHit) if (h) bc++
    var ic = 0
    for (h in intHit) if (h) ic++
    if (bc == 0 && ic == 0) {
        // No level maps to a seed assumption; the full input is still a sound core.
        return input
    }
    val bk = IntArray(bc)
    val bv = BooleanArray(bc)
    var w = 0
    for (i in 0 until nb) {
        if (boolHit[i]) {
            bk[w] = input.boolKeys[i]
            bv[w] = input.boolValues[i]
            w++
        }
    }
    val ik = IntArray(ic)
    val iv = LongArray(ic)
    w = 0
    for (i in 0 until ni) {
        if (intHit[i]) {
            ik[w] = input.intKeys[i]
            iv[w] = input.intValues[i]
            w++
        }
    }
    return Assumptions(bk, bv, ik, iv)
}

// A seed-only contradiction has no factor core, reported as absent rather than empty.
internal fun coreOf(unsat: PropagationResult.Unsat): UnsatCore? = if (unsat.conflictFactors.isEmpty()) {
    null
} else {
    UnsatCore.of(unsat.conflictFactors)
}

internal sealed interface SearchOutcome {
    data class Found(val sample: Sample) : SearchOutcome

    // core is non-null only when root propagation forced exhaustion. The assumption levels name jointly refuted
    // premises, with the applied seed prefix or full tree seed range as the certified fallback.
    data class Exhausted(
        val core: UnsatCore? = null,
        val touchedAssumptionLevels: IntArray = emptyIntArray(),
        // A leaf's continuous relaxation could not be certified either way, so the verdict is unknown, not UNSAT.
        val indeterminate: Boolean = false,
        val stopCause: SearchStopCause? = null,
    ) : SearchOutcome
    data class BudgetCapped(val stopCause: SearchStopCause? = null) : SearchOutcome
}

// How a pausable traversal meets its slice boundary: whether a fired cancellation ends the slice rather than the
// run, and the hook each node runs before it branches.
internal class TraversalSlice(
    val pauses: () -> Boolean,
    val beforeBranch: () -> Boolean,
    val remainingLpWork: () -> Long? = { null },
)

// Satisfaction search driven by the shared SearchRun, advanced one outcome at a time. With a slice, next() returns
// null where the slice fires and the following call resumes mid-tree. Root propagation polls
// propagationCancellation, since a fixpoint cut by a slice would leave the session under-propagated.
//
// A singleModel caller takes one model, so the leafColumns columns are completed at leaves rather than decided; an
// enumeration, a sampler or a counter tells models apart by those columns and keeps deciding them. A scored caller
// minimizes: only models its rules accept surface, and what the rules exclude holds for this traversal alone.
@Suppress("TooGenericExceptionCaught") // ownership boundaries must preserve arbitrary primary and cleanup failures
internal class CpSatisfactionTraversal(
    private val problem: BakedProblem,
    private val params: BacktrackParams,
    private val sink: SolveStatsSink?,
    solveContext: LpSolveContext,
    propagationCancellation: ExecutionControl = params.cancellation,
    private val slice: TraversalSlice? = null,
    projection: PropagationProblem = PropagationProblem(problem),
    private val deferredInitialization: Boolean = false,
    singleModel: Boolean = false,
    private val coreProjection: ExecutionControl? = null,
    preparedSession: PropagationSession? = null,
    preparedSeed: PropagationResult? = null,
    private val rebindable: Boolean = false,
    onPropagationWork: ((() -> Long) -> Unit)? = null,
    retainedRootClauses: List<RetainedBooleanClause> = emptyList(),
    private val onCompletedQuery: ((PropagationSession, Boolean) -> Unit)? = null,
    scored: ScoredModelRules? = null,
) : AutoCloseable {
    private val resources = SearchInvocationResources()
    private val lpResources = ArrayList<LpSearchResource>()
    private var activeSink: SolveStatsSink? = sink
    private var propagationWorkBase = 0L
    private var propagationNanosBase = 0L
    private var learningBase: Map<String, Long> = emptyMap()
    private var valueOrderingBase: ValueOrderingStats = ValueOrderingStats()
    private var rootInitializationInterrupted = false
    private val cp = CpSearchComponent(
        (preparedSession ?: PropagationSession(
            projection,
            propagationCancellation,
            params.propagationCancelFloor,
            nativeSat = params.nativeSat ?: true,
            pbLearning = params.pbLearning ?: (problem.numIntVars == 0),
            costAware = params.costAwarePropagation,
            cumulativeUnarySubsets = problem.numRealVars == 0 && params.useCumulativeUnarySubsets,
            onPropagationWork = onPropagationWork,
            retainedRootClauses = retainedRootClauses,
        )).also {
            if (params.effectiveIntegerRowLearning(problem)) it.enableIntegerRowLearning()
            it.configureArithmeticLearning(params.arithmeticLearningWork, params.arithmeticLearningAllocationBytes)
            it.configureIntegerRowAdmission(params.integerRowAdmission, params.integerRowReuse)
            it.configureScheduling(params.costAwarePropagation)
        },
        branching = CpBranching.None,
    ).also {
        resources.own(AutoCloseable { it.releaseRetainedState() })
        attachStatsSink(it, sink, isInitialQuery = true)
    }
    private val traversal = CpSatisfactionTraversalPolicy(
        cp,
        params,
        sink,
        slice,
        if (singleModel) params.leafColumns(cp.session) else null,
        rebindable,
        lp = { rootLp },
        scored = scored,
        sampleOf = { completion.sample(it, cp).withSourceSemantics(problem.semantics) },
    )
    private val completion: BacktrackCompletion
    private var run: SearchRun? = null
    private var sharedSession: SearchSession? = null
    private var learningSession: SearchSession? = null
    private val executionControls: SearchExecutionControlAdapter
    private var rootLp: LpFeasibilityComponent? = null
    private var rootPrepared = false
    private var initialization: Iterator<ComponentResult?>? = null
    private var deferredRoot = false
    private var bindingSharedTop = -1
    private var bindingNativeTop = -1

    // The verdict the root reached before any search, handed out by the first next().
    private var currentAssumptions = params.assumptions
    private val assumptionBinder = RepairAssumptionBinder()
    private var boundNativeLevel = 0
    private var baseRootOutcome: SearchOutcome? = null
    private var rootOutcome: SearchOutcome? = null
    private var seedConflict: PropagationResult.Unsat? = null
    val hasRootOutcome: Boolean get() = rootOutcome != null
    val preparationPending: Boolean get() = sharedSession != null && run == null && rootOutcome == null
    val isBaseRootUnsat: Boolean
        get() = (baseRootOutcome as? SearchOutcome.Exhausted)?.indeterminate == false || cp.session.isUnsatAtRoot
    private var closed = false

    private fun attachStatsSink(component: CpSearchComponent, statsSink: SolveStatsSink?, isInitialQuery: Boolean) {
        component.conflictStats = statsSink?.ca
        statsSink?.search?.let { search ->
            if (isInitialQuery) {
                search.noteInprocessing(
                    if (component.session.usesNativeSat) "propagationNativeSatSessions"
                    else "propagationGeneralSessions",
                    1L,
                )
            }
            val workBase = propagationWorkBase
            val nanosBase = propagationNanosBase
            val learnBase = learningBase
            val orderingBase = valueOrderingBase
            search.propagationWork = { (component.session.work - workBase).coerceAtLeast(0L) }
            search.learning = {
                deltaMap(component.session.learnedLifecycle() + component.session.preparationStatistics(), learnBase)
            }
            search.valueOrdering = { deltaValueOrdering(component.session.valueOrdering.snapshot(), orderingBase) }
            search.rootPropagationWork = { if (isInitialQuery) component.session.rootWork else 0L }
            search.propagationNanos = { (component.session.propagationNanos - nanosBase).coerceAtLeast(0L) }
            search.rootPropagationNanos = { if (isInitialQuery) component.session.rootPropagationNanos else 0L }
        }
    }

    private fun deltaValueOrdering(current: ValueOrderingStats, base: ValueOrderingStats): ValueOrderingStats =
        ValueOrderingStats(
            supportOrders = (current.supportOrders - base.supportOrders).coerceAtLeast(0L),
            probeOrders = (current.probeOrders - base.probeOrders).coerceAtLeast(0L),
            probes = (current.probes - base.probes).coerceAtLeast(0L),
            refutations = (current.refutations - base.refutations).coerceAtLeast(0L),
            probeWork = (current.probeWork - base.probeWork).coerceAtLeast(0L),
            cappedOrders = (current.cappedOrders - base.cappedOrders).coerceAtLeast(0L),
        )

    private fun deltaMap(current: Map<String, Long>, base: Map<String, Long>): Map<String, Long> {
        if (base.isEmpty()) return current
        val out = LinkedHashMap<String, Long>(current.size)
        for ((key, value) in current) {
            val delta = value - (base[key] ?: 0L)
            if (delta != 0L) out[key] = delta
        }
        return out
    }

    init {
        try {
            if (scored != null) {
                cp.session.withholdsExports = true
                cp.modelNogood = { model, sample -> scored.nogood(model, cp.session, sample) }
            }
            completion = BacktrackCompletion.of(problem, cp, params, sink, solveContext, propagationCancellation, slice)
            completion.lpResource?.let {
                resources.own(it)
                lpResources.add(it)
            }
            val lp = if (params.lpConfig != null || !params.lpPlan.hasDefaultNumericalSettings()) {
                LpFeasibilityComponent(problem, cp, params, sink, solveContext).also {
                    resources.own(it)
                    lpResources.add(it)
                    rootLp = it
                }
            } else {
                null
            }
            val components = ArrayList<SearchComponent>()
            components += cp
            completion.addTo(components)
            lp?.let { components += it.component }
            components += params.componentFactory?.invoke().orEmpty()
            components.forEach(resources::ownComponent)
            resources.own(AutoCloseable {
                try {
                    params.clauseExchange?.onSearchClose(cp.session)
                } finally {
                    cp.session.sharedLearningMemory = null
                    cp.session.sharedLearningPosition = null
                }
            })
            cp.useEnforcingPeers(components.filterIsInstance<FiniteFactorEnforcer>()
                .flatMap { it.enforcingFiniteFactors(problem) }.toSet())
            deferredRoot = deferredInitialization &&
                (preparedSession != null || components.any { it is PreparingSearchComponent })
            val sharedCancellation = if (deferredRoot) cancelledWhen({
                if (run == null) propagationCancellation.deadline() else params.cancellation.deadline()
            }, { params.cancellation.workScheduled() }, {
                if (run == null) propagationCancellation.stopPolling else params.cancellation.stopPolling
            }) {
                if (run == null) propagationCancellation() else params.cancellation()
            } else params.cancellation
            executionControls = SearchExecutionControlAdapter(sharedCancellation, traversal.executionAccounting)
            val session = SearchComponentSet(components, branchers = listOf(traversal.brancher)).session(
                cancellation = sharedCancellation,
                learnedDb = params.sharedLearnedDb(),
                atoms = if (params.effectiveIntegerRowLearning(problem) || (rebindable && problem.numIntVars > 0)) {
                    SearchAtomRegistry(problem.numBoolVars)
                } else {
                    null
                },
                executionControls = executionControls,
            )
            learningSession = session
            if (params.clauseExchange != null || params.learnedMemoryBytes != null) {
                cp.session.sharedLearningMemory = session::retainedLearningMemory
                cp.session.sharedLearningPosition = session::retainedLearningPosition
            }
            val seed = preparedSeed ?: cp.session.seed(params.assumptions)
            cp.rebase()
            rootOutcome = if (seed is PropagationResult.Unsat || cp.session.isUnsatAtRoot) {
                val core = (problem.baked as? PropagationResult.Unsat)?.let(::coreOf)
                if (coreProjection != null) seedConflict = seed as? PropagationResult.Unsat
                val touched = (seed as? PropagationResult.Unsat)?.conflictLevels ?: emptyIntArray()
                SearchOutcome.Exhausted(core, touched)
            } else {
                null
            }
            if (rootOutcome == null) {
                if (deferredRoot || lp?.preparesRoot == true) {
                    sharedSession = session
                } else {
                    rootOutcome = when (session.initialize()) {
                        ComponentResult.Consistent -> {
                            params.clauseExchange?.onSearchStart(cp.session)
                            null
                        }
                        is ComponentResult.Conflict -> SearchOutcome.Exhausted()
                        ComponentResult.Indeterminate -> {
                            val cause = session.executionControls.stopCause
                            if (isInterruptedStop(cause)) rootInitializationInterrupted = true
                            SearchOutcome.Exhausted(indeterminate = true, stopCause = cause)
                        }
                    }
                    if (rootOutcome == null) run = session.openRun(problem.numBoolVars, traversal)
                }
            }
            baseRootOutcome = rootOutcome
        } catch (failure: Throwable) {
            closeAfter(failure)
            throw failure
        }
    }

    // A fixed polling cadence makes a work-bounded slice pause on the same node every run.
    var fixedCancellationCadence: Boolean = false
        set(value) {
            field = value
            run?.fixedCancellationCadence = value
        }

    fun rootFixedVariableCount(): Int = cp.session.rootFixedVariableCount()

    fun lpWork(): Long = lpResources.sumOf { it.totalSolveWork() } + (activeSink?.lp?.standaloneWork ?: 0L)

    val initializationCancelled: Boolean get() = cp.session.fixpointCancelled || rootInitializationInterrupted

    fun propagationWork(): Long = cp.session.work

    fun splitLiteral(): Int? {
        check(rebindable && !closed)
        val (kind, variable) = cp.session.decisionAt(boundNativeLevel + 1) ?: return null
        if (kind != VarKind.Bool || variable in currentAssumptions.bools) return null
        return Lit.make(variable, cp.session.boolValue(variable) ?: return null)
    }

    fun retainPartition(literal: Int): Boolean {
        check(rebindable && !closed && run != null && sharedSession == null && rootOutcome == null)
        require(!traversal.retainedRoot && splitLiteral() == literal)
        if (!checkNotNull(run).retainBooleanRoot(literal)) return false
        traversal.retainedRoot = true
        return true
    }

    fun rebind(
        assumptions: Assumptions,
        queryParams: BacktrackParams? = null,
        querySink: SolveStatsSink? = activeSink,
    ) {
        check(rebindable && !closed)
        validateAssumptions(assumptions)
        applyQueryBindings(queryParams, querySink)
        if (!completePendingRootPreparation()) return
        val session = checkNotNull(learningSession)
        currentAssumptions = assumptions
        rootOutcome = when {
            baseRootOutcome != null || cp.session.isUnsatAtRoot -> rootUnsatOutcome()
            params.cancellation() -> SearchOutcome.BudgetCapped(executionControls.stopCause)
            else -> bindAssumptions(session, assumptions)
        }
        boundNativeLevel = cp.session.decisionLevel
        run?.resetAtCurrentLevel()
        if (run == null && rootOutcome == null) {
            run = session.openRun(problem.numBoolVars, traversal, session.decisionLevel).also {
                it.fixedCancellationCadence = fixedCancellationCadence
            }
        }
    }

    private fun applyQueryBindings(queryParams: BacktrackParams?, querySink: SolveStatsSink?) {
        if (querySink !== activeSink) {
            activeSink = querySink
            propagationWorkBase = cp.session.work
            propagationNanosBase = cp.session.propagationNanos
            learningBase = cp.session.learnedLifecycle() + cp.session.preparationStatistics()
            valueOrderingBase = cp.session.valueOrdering.snapshot()
            attachStatsSink(cp, querySink, isInitialQuery = false)
            rootLp?.updateSink(querySink)
            completion.updateSink(querySink)
        }
        executionControls.clearQueryStop()
        completion.resetQuery()
        rootLp?.engine?.resetRootBoundSearch()
        rootLp?.engine?.resetComponentFragmentEvidence()
        traversal.abandonRestartImports()
        traversal.resetScope(querySink, queryParams)
    }

    private fun completePendingRootPreparation(): Boolean {
        val pending = sharedSession ?: return true
        check(!deferredRoot) { "conditioned search requires completed root preparation" }
        if (!rootPrepared) {
            rootPrepared = true
            if (rootLp?.prepareRoot() == true) rootOutcome = SearchOutcome.Exhausted()
            cp.rebase()
        }
        if (rootOutcome == null) {
            if (isInterruptedStop(executionControls.stopCause)) {
                rootInitializationInterrupted = true
                rootOutcome = SearchOutcome.BudgetCapped(executionControls.stopCause)
                return false
            }
            rootOutcome = when (pending.initialize()) {
                ComponentResult.Consistent -> {
                    params.clauseExchange?.onSearchStart(cp.session)
                    null
                }
                is ComponentResult.Conflict -> SearchOutcome.Exhausted()
                ComponentResult.Indeterminate -> indeterminateOutcome()
            }
        }
        if (rootOutcome is SearchOutcome.BudgetCapped) {
            rootInitializationInterrupted = true
            return false
        }
        sharedSession = null
        baseRootOutcome = rootOutcome
        return true
    }

    private fun rootUnsatOutcome(): SearchOutcome =
        if ((baseRootOutcome as? SearchOutcome.Exhausted)?.indeterminate == true) {
            checkNotNull(baseRootOutcome)
        } else {
            SearchOutcome.Exhausted(core = (problem.baked as? PropagationResult.Unsat)?.let(::coreOf))
        }

    private fun isInterruptedStop(cause: SearchStopCause?): Boolean =
        params.cancellation() || cause == SearchStopCause.Cancelled || cause == SearchStopCause.Timeout

    private fun indeterminateOutcome(): SearchOutcome {
        val cause = executionControls.stopCause
        return if (isInterruptedStop(cause)) SearchOutcome.BudgetCapped(cause)
        else SearchOutcome.Exhausted(indeterminate = true, stopCause = cause)
    }

    private fun validateAssumptions(assumptions: Assumptions) {
        val deductions = assumptions.deductions
        require(assumptions.boolKeys.all { it in 0 until problem.numBoolVars }) {
            "assumption Boolean variable out of range"
        }
        require(assumptions.intKeys.all { it in 0 until problem.numIntVars }) {
            "assumption integer variable out of range"
        }
        require(
            deductions.intMinKeys.all { it in 0 until problem.numIntVars } &&
                deductions.intMaxKeys.all { it in 0 until problem.numIntVars } &&
                deductions.intHoleVarIds.all { it in 0 until problem.numIntVars } &&
                deductions.intSetKeys.all { it in 0 until problem.numIntVars },
        ) {
            "assumption restriction variable out of range"
        }
    }

    private fun bindingKeptLevel(): Int {
        if (bindingSharedTop < 0) return Int.MAX_VALUE
        var level = bindingSharedTop
        while (level > 0 && cp.nativeLevelOf(level) >= bindingNativeTop) level--
        return level
    }

    private fun beginBindingScope(session: SearchSession) {
        val sharedTop = session.decisionLevel
        if (sharedTop == 0) return
        val nativeTop = cp.nativeLevelOf(sharedTop)
        if (nativeTop <= cp.nativeLevelOf(0)) return
        bindingSharedTop = sharedTop
        bindingNativeTop = nativeTop
        cp.session.beginBindingScope(nativeTop)
        session.beginBindingScope()
        cp.session.withholdsExports = true
    }

    private fun endBindingScope(session: SearchSession) {
        if (bindingSharedTop < 0) return
        check(session.decisionLevel <= bindingKeptLevel())
        bindingSharedTop = -1
        bindingNativeTop = -1
        cp.session.endBindingScope()
        session.endBindingScope()
        rootLp?.engine?.lpNogoods?.drain()
        cp.session.withholdsExports = false
    }

    private fun propagateUnitsAtCurrentLevel(session: SearchSession): ComponentResult =
        when (val result = cp.session.propagatePendingUnits()) {
            is PropagationResult.Implied -> {
                if (cp.session.fixpointCancelled) ComponentResult.Indeterminate
                else cp.import(result, session)
            }
            is PropagationResult.Unsat -> ComponentResult.Conflict()
        }

    private fun prepareRootForBind(session: SearchSession, allTouched: IntArray): SearchOutcome? {
        if (cp.session.fixpointCancelled) return SearchOutcome.BudgetCapped(executionControls.stopCause)
        if (traversal.drainLpNogoods()) {
            return if (session.decisionLevel == 0) {
                SearchOutcome.Exhausted().also { baseRootOutcome = it }
            } else {
                SearchOutcome.Exhausted(touchedAssumptionLevels = allTouched)
            }
        }
        return if (session.decisionLevel == 0) {
            when (propagateUnitsAtCurrentLevel(session)) {
                ComponentResult.Consistent -> null
                is ComponentResult.Conflict -> SearchOutcome.Exhausted().also { baseRootOutcome = it }
                ComponentResult.Indeterminate -> indeterminateOutcome()
            }
        } else {
            null
        }
    }

    private fun bindAssumptions(session: SearchSession, assumptions: Assumptions): SearchOutcome? {
        val desired = assumptionsToDecisions(assumptions)
        val start = assumptionBinder.prepare(
            session, desired, forceReset = cp.session.fixpointCancelled, keptLevel = bindingKeptLevel(),
        )
        endBindingScope(session)
        val allTouched = IntArray(assumptions.numBools + assumptions.numInts) { it + 1 }
        prepareRootForBind(session, allTouched)?.let { return it }

        var status: ComponentResult = ComponentResult.Consistent
        var conflictIndex = -1
        var preConflictAtRoot = false
        for (index in start until desired.size) {
            if (params.cancellation()) return SearchOutcome.BudgetCapped(executionControls.stopCause)
            val decision = desired[index]
            preConflictAtRoot = decision is SearchDecision.Bool &&
                session.boolValue(decision.literal ushr 1) == (decision.literal and 1 != 0) &&
                session.levelOf(decision.literal) == 0
            status = assumptionBinder.pushOne(session, decision)
            if (status !is ComponentResult.Consistent) {
                conflictIndex = index
                break
            }
        }
        if (status is ComponentResult.Consistent) status = propagateUnitsAtCurrentLevel(session)
        if (status is ComponentResult.Consistent) status = session.propagate()
        return finalizeBindStatus(session, assumptions, status, conflictIndex, preConflictAtRoot, allTouched)
    }

    private fun finalizeBindStatus(
        session: SearchSession,
        assumptions: Assumptions,
        status: ComponentResult,
        conflictIndex: Int,
        preConflictAtRoot: Boolean,
        allTouched: IntArray,
    ): SearchOutcome? = when (status) {
        ComponentResult.Consistent -> {
            params.clauseExchange?.onSearchStart(cp.session)
            val deductions = assumptions.deductions
            if (deductions.intHoleVarIds.isNotEmpty() || deductions.intSetKeys.isNotEmpty()) {
                beginBindingScope(session)
            }
            null
        }
        is ComponentResult.Conflict -> {
            if (conflictIndex < 0 && session.decisionLevel == 0) {
                SearchOutcome.Exhausted().also { baseRootOutcome = it }
            } else if (conflictIndex >= 0 && assumptions.deductions.isEmpty &&
                conflictIndex < assumptions.numBools + assumptions.numInts
            ) {
                val touched = if (preConflictAtRoot) intArrayOf(conflictIndex + 1)
                else IntArray(conflictIndex + 1) { it + 1 }
                SearchOutcome.Exhausted(touchedAssumptionLevels = touched)
            } else {
                SearchOutcome.Exhausted(touchedAssumptionLevels = allTouched)
            }
        }
        ComponentResult.Indeterminate -> indeterminateOutcome()
    }

    // Null when a pausable traversal reached its slice boundary with search pending. Terminal outcomes close the LP
    // resources; a model releases their persistent solvers instead, since a lazy caller may abandon the traversal
    // after it. Rebindable Boolean queries retain the prepared state until their owner closes it.
    fun next(): SearchOutcome? {
        check(!closed) { "traversal is closed" }
        sharedSession?.let { session ->
            if (!rootPrepared) {
                rootPrepared = true
                if (rootLp?.prepareRoot() == true) rootOutcome = SearchOutcome.Exhausted()
                cp.rebase()
            }
            if (rootOutcome == null) {
                if (params.cancellation() && slice?.pauses() == true) return null
                val result = if (deferredRoot) {
                    val pending = initialization ?: session.prepareInitialization { component, context ->
                        when (component) {
                            is CpSearchComponent -> component.prepareInitialization(context)
                            is PreparingSearchComponent -> component.prepareInitialization(context)
                            else -> sequence { yield(component.initialize(context)) }.iterator()
                        }
                    }.also { initialization = it }
                    var initialized: ComponentResult? = null
                    while (initialized == null) {
                        if (params.cancellation() && slice?.pauses() == true) return null
                        initialized = pending.next()
                    }
                    initialization = null
                    initialized
                } else session.initialize()
                rootOutcome = when (result) {
                    ComponentResult.Consistent -> {
                        params.clauseExchange?.onSearchStart(cp.session)
                        null
                    }
                    is ComponentResult.Conflict -> SearchOutcome.Exhausted()
                    ComponentResult.Indeterminate -> SearchOutcome.Exhausted(
                        indeterminate = true, stopCause = session.executionControls.stopCause,
                    )
                }
                if (rootOutcome == null) {
                    run = session.openRun(problem.numBoolVars, traversal).also {
                        it.fixedCancellationCadence = fixedCancellationCadence
                    }
                }
            }
            sharedSession = null
            if (rootOutcome == null && params.cancellation() && slice?.pauses() == true) return null
        }
        rootOutcome?.let { outcome ->
            rootOutcome = null
            val seed = seedConflict
            seedConflict = null
            var result = outcome
            if (outcome is SearchOutcome.Exhausted && !outcome.indeterminate) {
                if (seed != null && coreProjection != null) {
                    val projected = cp.session.projectSeedCore(currentAssumptions, seed, coreProjection)
                    if (projected !== seed) {
                        noteCoreProjection("coreSeedPremisesRemoved", seed.conflictLevels.size,
                            projected.conflictLevels.size)
                        result = outcome.copy(touchedAssumptionLevels = projected.conflictLevels)
                    }
                }
                onCompletedQuery?.invoke(cp.session, true)
            }
            finishQuery()
            return result
        }
        traversal.clauseExchangeEnded = false
        return when (val event = checkNotNull(run).next()) {
            is SearchRunEvent.Satisfied -> {
                val sample = completion.sample(event.model, cp)
                traversal.brancher.onSolution(sample)
                onCompletedQuery?.invoke(cp.session, false)
                if (!rebindable) lpResources.runAll { it.releasePersistentSolvers() }
                SearchOutcome.Found(sample)
            }

            SearchRunEvent.Exhausted -> {
                val unconditioned = currentAssumptions.isEmpty && currentAssumptions.deductions.isEmpty
                val rootContradiction = bindingSharedTop < 0 && !traversal.retainedRoot && (
                    unconditioned ||
                        (cp.lastConflict?.learnedClause as? ConflictAnalyzer.AnalysisResult.LearnedConstraint)
                            ?.let { it.isContradiction && it.backjumpLevel == 0 } == true
                    )
                if (rootContradiction) {
                    onCompletedQuery?.invoke(cp.session, true)
                    finishQuery()
                    return SearchOutcome.Exhausted().also { baseRootOutcome = it }
                }
                val total = currentAssumptions.numBools + currentAssumptions.numInts +
                    (if (traversal.retainedRoot) 1 else 0)
                val projected = if (coreProjection == null || traversal.retainedRoot) null else {
                    cp.session.projectTreeCore(currentAssumptions, cp.lastConflict, coreProjection)
                }
                if (projected != null) noteCoreProjection("coreTreePremisesRemoved", total, projected.size)
                onCompletedQuery?.invoke(cp.session, true)
                finishQuery()
                // Chronological exhaustion has no single conflict clause over the query root.
                SearchOutcome.Exhausted(touchedAssumptionLevels = projected ?: IntArray(total) { it + 1 })
            }

            SearchRunEvent.Indeterminate.Component -> {
                val cause = run?.componentStop?.stopCause ?: learningSession?.executionControls?.stopCause
                finishQuery()
                SearchOutcome.Exhausted(indeterminate = true, stopCause = cause)
            }

            SearchRunEvent.Paused -> if (slice != null) {
                if (!traversal.clauseExchangeEnded) params.clauseExchange?.onSearchPause(cp.session)
                null
            } else {
                val cause = learningSession?.executionControls?.stopCause
                finishQuery()
                SearchOutcome.BudgetCapped(cause)
            }

            SearchRunEvent.Indeterminate.Budget,
            SearchRunEvent.Indeterminate.Cancelled,
            -> {
                val cause = learningSession?.executionControls?.stopCause
                finishQuery()
                SearchOutcome.BudgetCapped(cause)
            }
        }
    }

    private fun noteCoreProjection(metric: String, original: Int, projected: Int) {
        if (projected < original) activeSink?.search?.noteInprocessing(metric, (original - projected).toLong())
    }

    private fun finishQuery() {
        if (!rebindable) close()
    }

    override fun close() {
        if (closed) return
        closed = true
        seedConflict = null
        initialization = null
        run = null
        sharedSession = null
        try {
            resources.close()
        } finally {
            learningSession?.releaseLearning()
            learningSession = null
            traversal.releaseRetainedState()
        }
    }

    fun closeAfter(failure: Throwable) {
        if (closed) return
        closed = true
        seedConflict = null
        initialization = null
        run = null
        sharedSession = null
        try {
            resources.closeAfter(failure)
        } finally {
            learningSession?.releaseLearning()
            learningSession = null
            traversal.releaseRetainedState()
        }
    }
}

private class CpSatisfactionTraversalPolicy(
    private val cp: CpSearchComponent,
    private val params: BacktrackParams,
    private var sink: SolveStatsSink?,
    private val slice: TraversalSlice?,
    leafColumns: LeafColumns?,
    private val rebindable: Boolean,
    private val lp: () -> LpFeasibilityComponent?,
    private val scored: ScoredModelRules?,
    private val sampleOf: (AssembledSearchModel) -> Sample,
) : SearchTraversalPolicy,
    SearchRunLifecycle {
    private val restart = ConflictCountingRestart(RestartSchedule.from(params))
    var retainedRoot = false
    var clauseExchangeEnded = false
    private var activeMaxDecisions = minOf(params.maxDecisions, params.maxInstructions ?: Long.MAX_VALUE)
    private var activeNodeBudget = params.nodeBudget

    // Learned store maintenance reports its sweeps, so it takes the listener of the current query.
    private var maintenanceParams = params
    private var queryDecisions = 0L

    private val session: PropagationSession get() = cp.session
    val brancher = BacktrackBrancher(
        session, params, sink,
        nativeConflict = { cp.lastConflict },
        leafColumns = leafColumns,
    ).also {
        cp.propagationObserver = it::onPropagation
        cp.cascadeConflictObserver = it::onCascadeConflict
    }

    override val solveParams = SearchSolveParams(
        maxDecisions = if (rebindable) Long.MAX_VALUE else minOf(
            params.maxDecisions, params.maxInstructions ?: Long.MAX_VALUE,
            params.nodeBudget?.allowance?.decisionsLeft() ?: Long.MAX_VALUE,
        ),
        restart = restart,
    )
    override val booleanBranching = BooleanBranching.None
    val executionAccounting: SearchExecutionAccounting = if (rebindable) {
        object : SearchExecutionAccounting {
            override fun canCommitDecision(): Boolean =
                queryDecisions < activeMaxDecisions && activeNodeBudget?.exhausted() != true

            override fun recordDecision(decision: SearchDecision): Boolean {
                activeNodeBudget?.spend()
                queryDecisions++
                return true
            }

            override val stopCause: SearchStopCause? get() =
                if (queryDecisions >= activeMaxDecisions || activeNodeBudget?.exhausted() == true) {
                    SearchStopCause.DecisionAllowance
                } else {
                    null
                }
        }
    } else SearchExecutionAccounting.Unlimited
    override val decisionBudget = SearchDecisionBudget {
        activeNodeBudget?.allowance?.let { budget ->
            if (!rebindable) budget.spend()
            !budget.exhausted()
        } ?: true
    }
    override val observer: SearchRunObserver = brancher
    override val modelContinuation = if (rebindable) SearchModelContinuation.Chronological
    else SearchModelContinuation.BlockAtRoot
    override val modelPolicy: SearchModelPolicy = scored?.let { rules ->
        object : SearchModelPolicy {
            override fun onModel(model: AssembledSearchModel, context: SearchContext): SearchModelDisposition =
                if (rules.improves(model, sampleOf(model))) SearchModelDisposition.Surface
                else SearchModelDisposition.Continue
        }
    } ?: SearchModelPolicy.SurfaceAll
    override val pauseBeforeDecision: () -> Boolean = slice?.beforeBranch ?: { false }
    override val nodePolicy: SearchNodePolicy = object : SearchNodePolicy {
        override fun beforeBranch(context: SearchContext): SearchNodeDisposition {
            if (slice?.beforeBranch?.invoke() == true) return SearchNodeDisposition.Pause
            when (simplify(context, false)) {
                SearchRunDisposition.Continue -> Unit
                SearchRunDisposition.Exhausted -> return SearchNodeDisposition.Prune
                SearchRunDisposition.Pause -> return SearchNodeDisposition.Pause
                SearchRunDisposition.Indeterminate -> return SearchNodeDisposition.Indeterminate
            }
            if (scored?.prunes(session) == true) return SearchNodeDisposition.Prune
            val feasibility = lp() ?: return SearchNodeDisposition.Expand
            if (!feasibility.engine.pruneNode(session, Double.POSITIVE_INFINITY, -1, true)) {
                return SearchNodeDisposition.Expand
            }
            val learned = cp.mappedLearnedConstraint(feasibility.engine.lastBackjump())
            return if (learned != null &&
                learned.asserting &&
                !session.learnedConstraintSatisfied(learned)
            ) {
                sink?.lp?.observeBackjump()
                SearchNodeDisposition.Backjump(LpLearnedConflict(learned, cp))
            } else {
                SearchNodeDisposition.Prune
            }
        }
    }
    override val lifecycle: SearchRunLifecycle get() = this

    private val inprocessing = Inprocessing.from(params, sink?.search)
    private val learnedMemory = LearnedMemoryMaintenance()
    private val restartImports = RestartClauseImports(cp)

    init {
        session.retainedInprocessingMemory = inprocessing?.let { it::retainedMemory }
    }

    fun releaseRetainedState() {
        inprocessing?.reset()
        restartImports.release()
    }

    fun abandonRestartImports() = restartImports.abandon()

    fun resetScope(querySink: SolveStatsSink? = sink, queryParams: BacktrackParams? = null) {
        retainedRoot = false
        queryDecisions = 0L
        if (querySink !== sink) sink = querySink
        if (queryParams != null) {
            activeMaxDecisions = minOf(queryParams.maxDecisions, queryParams.maxInstructions ?: Long.MAX_VALUE)
            activeNodeBudget = queryParams.nodeBudget
            maintenanceParams = params.copy(onEvent = queryParams.onEvent)
            brancher.resetForQuery(querySink, queryParams.onEvent, queryParams.branchObserver)
        }
        inprocessing?.reset(sink?.search)
        learnedMemory.reset()
    }

    private val pooledIncumbents = params.pooledIncumbents?.let { IncumbentSubscription(it) }

    override fun onResume(context: SearchContext): SearchRunDisposition {
        if (restartImports.pending) return finishRestart(context)
        val cursor = session.nativeCapContinuationCursor
        val heap = session.nativeCapContinuationHeap
        val operation = session.nativeCapContinuationOperation
        if (context.decisionLevel == 0 && slice != null && session.nativeCapWindowPending) {
            forgetIfOverCap(session, maintenanceParams, inprocessing?.retainsPublication == true)
        }
        val simplified = simplify(context, false)
        return if (simplified == SearchRunDisposition.Continue) capContinuation(cursor, heap, operation) else simplified
    }

    // A pending window that advanced takes its next bounded attempt inside the same slice. Yielding the slice at
    // every restart would split the search into segments too short to earn their share of the schedule.
    private fun capContinuation(cursor: Long, heap: Long, operation: Long): SearchRunDisposition {
        var seenCursor = cursor
        var seenHeap = heap
        var seenOperation = operation
        while (session.nativeCapWindowPending && slice != null &&
            (session.nativeCapContinuationCursor != seenCursor || session.nativeCapContinuationHeap != seenHeap ||
                session.nativeCapContinuationOperation != seenOperation)
        ) {
            if (params.cancellation.pollStop()) {
                return if (slice.pauses()) SearchRunDisposition.Pause else SearchRunDisposition.Continue
            }
            seenCursor = session.nativeCapContinuationCursor
            seenHeap = session.nativeCapContinuationHeap
            seenOperation = session.nativeCapContinuationOperation
            forgetIfOverCap(session, maintenanceParams, inprocessing?.retainsPublication == true)
        }
        return SearchRunDisposition.Continue
    }

    private fun simplify(context: SearchContext, restart: Boolean): SearchRunDisposition {
        learnedMemory.run(session, maintenanceParams, inprocessing, sink?.search, this.restart.conflicts)
        if (context.decisionLevel != 0) return SearchRunDisposition.Continue
        val refresh = if (restart) inprocessing?.onRestart(session, params) else inprocessing?.onRoot(session, params)
        if (session.isUnsatAtRoot) return SearchRunDisposition.Exhausted
        if (refresh != true) return SearchRunDisposition.Continue
        val result = checkNotNull(inprocessing).refreshRoot(cp, context, params)
        if (result == null) {
            return if (slice != null) SearchRunDisposition.Pause else SearchRunDisposition.Indeterminate
        }
        if (result is ComponentResult.Conflict) return SearchRunDisposition.Exhausted
        if (result == ComponentResult.Indeterminate) {
            return if (slice?.pauses?.invoke() == true) {
                SearchRunDisposition.Pause
            } else {
                SearchRunDisposition.Indeterminate
            }
        }
        return SearchRunDisposition.Continue
    }

    internal fun drainLpNogoods(): Boolean {
        val lpNogoods = lp()?.engine?.lpNogoods ?: return false
        for (entry in lpNogoods.drain()) {
            val nogood = entry.literals
            if (!entry.registered) {
                val res = session.addLearnedClause(Clause(nogood), lbd = nogood.size, permanent = true)
                if (res is PropagationResult.Unsat) return true
            }
            if (!session.withholdsExports) {
                params.clauseExchange?.publishGlobal(session.asSharedClause(nogood, nogood.size))
            }
        }
        return false
    }

    override fun onRestart(context: SearchContext): SearchRunDisposition {
        if (drainLpNogoods()) return SearchRunDisposition.Exhausted
        params.clauseExchange?.let { restartImports.exchange(it, context) }
        return finishRestart(context)
    }

    private fun finishRestart(context: SearchContext): SearchRunDisposition {
        val imports = restartImports.advance(context)
        if (imports == SearchRunDisposition.Pause && slice?.pauses?.invoke() != true) {
            return SearchRunDisposition.Indeterminate
        }
        if (imports != SearchRunDisposition.Continue) return imports
        val cursor = session.nativeCapContinuationCursor
        val heap = session.nativeCapContinuationHeap
        val operation = session.nativeCapContinuationOperation
        forgetIfOverCap(session, maintenanceParams, inprocessing?.retainsPublication == true)
        val simplified = simplify(context, true)
        if (simplified != SearchRunDisposition.Continue) return simplified
        pooledIncumbents?.poll()?.let { brancher.importPooledSolution(it.assignment, replay = true) }
        return capContinuation(cursor, heap, operation)
    }

    override fun onCancellation(context: SearchContext): SearchRunDisposition {
        clauseExchangeEnded = true
        params.clauseExchange?.onSearchEnd(session)
        return if (slice?.pauses() == true) SearchRunDisposition.Pause else SearchRunDisposition.Indeterminate
    }
}

internal fun BacktrackParams.sharedLearnedDb(): SearchLearnedDbParams =
    SearchLearnedDbParams(maxClauses = maxLearnedClauses, glueLbd = lbdGlueThreshold,
        softLimitBytes = learnedMemoryBytes, reclamationWork = learnedMemoryWork,
        reclamationScratchBytes = learnedMemoryScratchBytes)
