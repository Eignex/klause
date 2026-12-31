package com.eignex.klause.theory.smt

import com.eignex.klause.lp.BranchCell
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.AssumptionQuery
import com.eignex.klause.solver.search.AssumptionSearchResult
import com.eignex.klause.solver.search.HeuristicBooleanBranching
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchDecisionBudget
import com.eignex.klause.solver.search.SearchLearnedConflict
import com.eignex.klause.solver.search.SearchRestartPolicy
import com.eignex.klause.solver.search.SearchRunObserver
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.unboundStopControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.toSortedIntArray
import kotlin.coroutines.cancellation.CancellationException
import kotlin.random.Random

internal class SmtSessionChecks(
    private val session: SmtTermSession,
    private val cancellation: ExecutionControl,
    private val lowConflictClauseGrowth: Int,
) : ExecutionControl() {
    private lateinit var search: SearchSession
    private lateinit var nonlinear: IncrementalNonlinearComponent
    private lateinit var relevant: SmtBranching
    private lateinit var focusedBranching: HeuristicBooleanBranching
    private lateinit var comparisonBranching: HeuristicBooleanBranching

    var decisions: Long = 0L
        private set
    var conflicts: Long = 0L
        private set
    var restarts: Long = 0L
        private set
    var learned: Long = 0L
        private set
    var probeExhausted: Boolean = false
        private set

    // Work is measured only under a work limit.
    var work: Long = 0L
        private set
    var settledRefinements: Int = 0
        private set

    // The refinements of the open check, or of the last one.
    val refinements: Int
        get() = if (hasOpenQuery) nonlinear.queryRefinements else settledRefinements

    // How far the cost of the last check falls among the points that keep the choices of its model.
    var optimum: BranchCell.Optimum? = null
        private set

    fun reset(
        search: SearchSession,
        nonlinear: IncrementalNonlinearComponent,
        relevant: SmtBranching,
        atoms: SearchAtomRegistry,
    ) {
        this.search = search
        this.nonlinear = nonlinear
        this.relevant = relevant
        focusedBranching = HeuristicBooleanBranching(relevant, 0, Random(0), ByteArray(0), atoms)
        comparisonBranching = HeuristicBooleanBranching(atoms = atoms, prioritizeSourceBools = false)
        scopes.clear()
        scopes.add(ScopeFrame(activationLit = -1))
        resetCounts()
    }

    private fun resetCounts() {
        decisions = 0L
        conflicts = 0L
        restarts = 0L
        learned = 0L
    }

    // Scope stack: index 0 is root (activationLit = -1); depth d >= 1 has a dedicated activation literal.
    private val scopes = ArrayList<ScopeFrame>()
    val scopeDepth: Int get() = scopes.size - 1

    fun push(levels: Int) {
        require(levels >= 0) { "push count must be non-negative" }
        repeat(levels) {
            scopes.add(ScopeFrame(activationLit = session.allocateBoolLit()))
        }
    }

    fun pop(levels: Int) {
        require(levels in 0..scopeDepth) { "pop $levels exceeds current scope depth $scopeDepth" }
        repeat(levels) {
            val frame = scopes.removeAt(scopes.lastIndex)
            session.addPermanentClause(intArrayOf(frame.activationLit xor 1))
            for (named in frame.namedAssertions) {
                session.addPermanentClause(intArrayOf(named.activationLit xor 1))
            }
        }
    }

    fun assertLiteral(lit: Int, name: String?) {
        val frame = scopes.last()
        val actLit = frame.activationLit
        val nameLit = name?.let {
            val literal = session.allocateBoolLit()
            frame.namedAssertions.add(NamedAssertion(it, literal))
            literal
        }
        val clause = when {
            actLit >= 0 && nameLit != null -> intArrayOf(actLit xor 1, nameLit xor 1, lit)
            actLit >= 0 -> intArrayOf(actLit xor 1, lit)
            nameLit != null -> intArrayOf(nameLit xor 1, lit)
            else -> intArrayOf(lit)
        }
        session.addPermanentClause(clause)
    }

    private data class NamedAssertion(val name: String, val activationLit: Int)
    private class ScopeFrame(
        val activationLit: Int,
        val namedAssertions: ArrayList<NamedAssertion> = ArrayList(),
    )

    private var queryStop: ExecutionControl = ExecutionControl.Never
    private var hasOpenQuery: Boolean = false
    private var hasQueryStop: Boolean = false
    private var hasDistinctQueryStop: Boolean = false
    private var hasQueryAccounting: Boolean = false
    private val hasParentAccounting: Boolean = cancellation.accounting != null
    private var queryWorkLimit: Long = 0L
    private var queryWorkUsed: Long = 0L

    private val workMeter = WorkMeter { units ->
        if (hasParentAccounting) cancellation.charge(units)
        if (hasQueryAccounting) queryStop.charge(units)
        if (queryWorkLimit > 0L) queryWorkUsed += units
    }

    override val accounting: WorkMeter?
        get() = if (hasParentAccounting || hasQueryAccounting || queryWorkLimit > 0L) workMeter else null

    override val workScheduled: Boolean
        get() = cancellation.workScheduled || (hasQueryStop && queryStop.workScheduled)

    override val stopPolling: StopPolling?
        get() {
            if (queryWorkLimit > 0L) return null
            if (hasQueryStop) {
                val queryPolling = queryStop.stopPolling ?: return null
                return if (cancellation === Never || cancellation.stopPolling != null) queryPolling else null
            }
            return cancellation.stopPolling
        }

    override fun isCancelled(): Boolean =
        (queryWorkLimit > 0L && queryWorkUsed >= queryWorkLimit) ||
            cancellation() ||
            (hasDistinctQueryStop && queryStop())

    private fun begin(controls: SmtIncrementalQueryControls, probe: SmtProbeLimits, cut: ExecutionControl) {
        check(!hasOpenQuery) { "another SMT check is open" }
        hasOpenQuery = true
        queryStop = controls.cancellation or cut
        hasQueryStop = queryStop !== ExecutionControl.Never
        hasDistinctQueryStop = hasQueryStop &&
            queryStop.unboundStopControl() !== cancellation.unboundStopControl()
        hasQueryAccounting = queryStop.accounting != null
        queryWorkLimit = when {
            controls.workLimit > 0L && probe.workLimit > 0L -> minOf(controls.workLimit, probe.workLimit)
            controls.workLimit > 0L -> controls.workLimit
            else -> probe.workLimit
        }
        queryWorkUsed = 0L
    }

    private fun finish() {
        hasOpenQuery = false
        work = queryWorkUsed
        settledRefinements = nonlinear.queryRefinements
        nonlinear.endQuery()
        queryStop = ExecutionControl.Never
        hasQueryStop = false
        hasDistinctQueryStop = false
        hasQueryAccounting = false
        queryWorkLimit = 0L
        queryWorkUsed = 0L
    }

    // One satisfiability check, advanced until it pauses or reaches a verdict.
    internal inner class SmtTermCheck(
        private val assumptions: List<SmtTerm>,
        private val controls: SmtIncrementalQueryControls,
        private val minimizeCore: Boolean,
        private val probe: SmtProbeLimits,
        private val cost: SmtTerm?,
        private val pauseBeforeDecision: () -> Boolean,
        private val cut: ExecutionControl,
    ) : AutoCloseable, SearchRunObserver {
        init {
            resetCounts()
            probeExhausted = false
            work = 0L
            settledRefinements = 0
            optimum = null
        }

        private val namedLitToName = HashMap<Int, String>()
        private val assumptionLitToIndex = MutableIntIntMap()
        private var capturedModel: SmtTermModel? = null
        private var capturedCell: BranchCell? = null
        private var query: AssumptionQuery? = null
        private var verdict: SmtTermCheckResult? = null
        private var closed = false

        // Product refinement depends on the relaxation point. Decide comparisons and check the full relaxation
        // along the trail before refining spurious points, including when a nonlinear logic selects a probe
        // before any product is registered.
        private val probingNonlinear = nonlinear.hasProducts || probe != SmtProbeLimits.None
        private val branching = if (probingNonlinear) comparisonBranching else focusedBranching
        private val decisionBudget = controls.nodeBudget?.let { budget ->
            SearchDecisionBudget {
                val available = !budget.allowance.exhausted()
                budget.allowance.spend()
                available
            }
        } ?: SearchDecisionBudget.Unlimited
        private val maxDecisions = minOf(
            controls.maxDecisions, controls.nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE, probe.maxDecisions,
        )

        override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
            decisions++
        }

        override fun onCommitBoolean(literal: Int, decisionLevel: Int) {
            decisions++
        }

        override fun onConflict(decision: SearchDecision?) {
            conflicts++
            branching.onConflict(decision)
        }

        override fun onConflictBoolean(literal: Int) {
            conflicts++
            branching.onConflictBoolean(literal)
        }

        override fun onLearnedConflict(conflict: SearchLearnedConflict) {
            learned++
            branching.onLearnedConflict(conflict)
        }

        override fun onRestart(decisions: Long) {
            restarts++
            branching.onRestart(decisions)
        }

        override fun onModel(model: AssembledSearchModel) {
            // An accepted leaf keeps its model even when the query is stopped now.
            val boolVals = session.completeAcceptedBooleans()
            // The snapshot may add arithmetic columns, which the point does not cover.
            capturedCell = cost?.let { session.captureCell(it, boolVals) }
            capturedModel = session.captureModelSnapshot(boolVals)
        }

        // Null when the check paused before a decision or a refinement of products, or was cut.
        fun next(): SmtTermCheckResult? {
            verdict?.let { return it }
            check(!closed) { "SMT check is closed" }
            var paused = false
            try {
                verdict = advanceUncut()
                paused = verdict == null
                return verdict
            } finally {
                if (!paused) close()
            }
        }

        override fun close() {
            if (closed) return
            closed = true
            release()
        }

        private fun advanceUncut(): SmtTermCheckResult? {
            val result = try {
                advance()
            } catch (stopped: CancellationException) {
                if (!wasCut()) throw stopped
                release()
                return null
            }
            if (result !is SmtTermCheckResult.Unknown || !wasCut()) return result
            release()
            return null
        }

        private fun wasCut(): Boolean = cut() && !cancellation() && !controls.cancellation()

        private fun release() {
            query?.close()
            query = null
            if (hasOpenQuery) finish()
        }

        private fun advance(): SmtTermCheckResult? {
            if (query == null) prepare()?.let { return it }
            return checkNotNull(query).next()?.let(::verdictOf)
        }

        private fun prepare(): SmtTermCheckResult? {
            if (session.isRootUnsat()) return SmtTermCheckResult.Unsatisfiable(emptyList(), emptyList())
            begin(controls, probe, cut)
            nonlinear.beginQuery(probe.maxRefinements, pauseBeforeDecision)
            if (!session.prepareCheck(probingNonlinear)) return unknown()
            if (session.isRootUnsat()) return SmtTermCheckResult.Unsatisfiable(emptyList(), emptyList())
            relevant.beginQuery()
            query = search.openAssumptionQuery(
                assumptions = activeLiterals(),
                numBoolVars = 0,
                params = SearchSolveParams(maxDecisions = maxDecisions, restart = createRestartPolicy()),
                booleanBranching = branching,
                observer = this,
                decisionBudget = decisionBudget,
                pauseBeforeDecision = pauseBeforeDecision,
            )
            return null
        }

        private fun activeLiterals(): IntArray {
            val activeLits = IntArrayList()
            for (frame in scopes) {
                if (frame.activationLit >= 0) activeLits.add(frame.activationLit)
                for (named in frame.namedAssertions) {
                    activeLits.add(named.activationLit)
                    namedLitToName[named.activationLit] = named.name
                }
            }
            for (idx in assumptions.indices) {
                val lit = session.boolLiteralOf(assumptions[idx])
                if (assumptionLitToIndex.getOrDefault(lit, -1) < 0) {
                    assumptionLitToIndex.put(lit, idx)
                    activeLits.add(lit)
                }
            }
            return activeLits.toIntArray()
        }

        private fun verdictOf(result: AssumptionSearchResult): SmtTermCheckResult = when (result) {
            is AssumptionSearchResult.Satisfied -> {
                if (session.hasPendingTheoryWork()) {
                    unknown()
                } else {
                    optimum = capturedCell?.optimum(this@SmtSessionChecks) { spent ->
                        charge(spent.preparationWork + spent.floatWork + spent.continuationWork)
                    }
                    SmtTermCheckResult.Satisfiable(
                        capturedModel ?: error("model observer did not capture satisfying leaf"),
                    )
                }
            }
            is AssumptionSearchResult.Unsatisfiable -> unsatVerdict(result.unsatCore)
            AssumptionSearchResult.Indeterminate -> unknown()
        }

        private fun unsatVerdict(initialCore: IntArray): SmtTermCheckResult.Unsatisfiable {
            val core = if (minimizeCore && !search.isRootRefuted) {
                minimizeAssumptionCore(initialCore)
            } else {
                initialCore
            }
            if (search.isRootRefuted) {
                session.refuteRoot()
                return SmtTermCheckResult.Unsatisfiable(emptyList(), emptyList())
            }
            return namedCore(core)
        }

        private fun namedCore(core: IntArray): SmtTermCheckResult.Unsatisfiable {
            val coreNames = LinkedHashSet<String>()
            val coreAssumptions = IntHashSet()
            for (lit in core) {
                namedLitToName[lit]?.let(coreNames::add)
                val index = assumptionLitToIndex.getOrDefault(lit, -1)
                if (index >= 0) coreAssumptions.add(index)
            }
            return SmtTermCheckResult.Unsatisfiable(coreNames.toList(), coreAssumptions.toSortedIntArray().asList())
        }

        fun unknown(): SmtTermCheckResult.Unknown {
            val callerStopped = cancellation() ||
                queryStop() ||
                controls.nodeBudget?.exhausted() == true ||
                (controls.workLimit > 0L && queryWorkUsed >= controls.workLimit) ||
                (controls.maxDecisions < Long.MAX_VALUE && decisions >= controls.maxDecisions)
            probeExhausted = !callerStopped && (
                nonlinear.stalled ||
                    (probe.workLimit > 0L && queryWorkUsed >= probe.workLimit) ||
                    (probe.maxDecisions < Long.MAX_VALUE &&
                        (search.decisionBudgetExhausted() || decisions >= probe.maxDecisions))
                )
            return SmtTermCheckResult.Unknown(indeterminateReason())
        }

        private fun indeterminateReason(): String = when {
            controls.nodeBudget?.exhausted() == true || search.decisionBudgetExhausted() -> "node limit"
            cancellation() || queryStop() -> "interrupted"
            controls.workLimit > 0L && queryWorkUsed >= controls.workLimit -> "resource limit"
            else -> "incomplete"
        }

        // Deletion-based minimization keeps active scope guards fixed.
        private fun minimizeAssumptionCore(initialCore: IntArray): IntArray {
            val scopeActivationLits = IntHashSet()
            for (frame in scopes) if (frame.activationLit >= 0) scopeActivationLits.add(frame.activationLit)
            val current = initialCore.toMutableList()
            if (current.count { it !in scopeActivationLits } <= 1) return initialCore

            var index = 0
            while (index < current.size && !isCancelled()) {
                val candidate = current[index]
                if (candidate in scopeActivationLits) {
                    index++
                    continue
                }
                val subset = IntArray(current.size - 1) { current[if (it < index) it else it + 1] }
                relevant.beginQuery()
                val result = search.solveWithAssumptions(
                    assumptions = subset,
                    numBoolVars = 0,
                    params = SearchSolveParams(maxDecisions = maxDecisions, restart = createRestartPolicy()),
                    booleanBranching = branching,
                    observer = branching,
                    decisionBudget = decisionBudget,
                )
                if (result is AssumptionSearchResult.Unsatisfiable) {
                    val kept = IntHashSet()
                    for (lit in result.unsatCore) kept.add(lit)
                    // Always retain scope guards needed by the returned sub-core.
                    current.retainAll { it in kept }
                    index = 0
                } else {
                    index++
                }
            }
            return current.toIntArray()
        }
    }

    private fun createRestartPolicy(): SearchRestartPolicy = SmtSearchRestart(
        decisionBase = SmtTuning.LOW_CONFLICT_RESTART_DECISIONS,
        clauseGrowthLimit = lowConflictClauseGrowth,
        clauseCount = { search.learnedClauseCount },
    )
}
