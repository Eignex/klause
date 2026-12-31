package com.eignex.klause.backtrack

import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.CpBranching
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.baked
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.FiniteFactorEnforcer
import com.eignex.klause.solver.search.MeteredSearchComponent
import com.eignex.klause.solver.search.PreparingSearchComponent
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchExecutionControlAdapter
import com.eignex.klause.solver.search.SearchExecutionControls
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.stats.ValueOrderingStats
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.saturatedAdd

// The finite layer below every traversal, whatever it searches for: the propagation component, the session it shares
// with its peers and the verdict their root reached. The owner decides which components take part, in what order they
// run and how much of the installation one call performs, since each of these moves the search or its charges.
internal class FiniteTraversal(
    private val problem: BakedProblem,
    private val params: BacktrackParams,
    propagation: PropagationSession,
) {
    val cp = CpSearchComponent(
        propagation.also { it.configureLearning(params, problem) },
        branching = CpBranching.None,
    )
    private var opened: SearchSession? = null
    private var meteredComponents: Array<MeteredSearchComponent>? = null
    val session: SearchSession get() = checkNotNull(opened) { "the finite session is not open" }
    val hasMeteredComponents: Boolean get() = meteredComponents != null

    fun componentWork(): Long {
        val components = meteredComponents ?: return 0L
        return sumComponentWork(components)
    }

    // The verdict the root reached before any search, null while search may go on. The base verdict is the one from
    // before any assumption was bound above the root, so it stands in every binding.
    var rootOutcome: SearchOutcome? = null
    var baseRootOutcome: SearchOutcome? = null
    val binder = RepairAssumptionBinder(this)

    // Counts into [sink] from here on. Only the first query a session serves reports the propagation of its root.
    fun reportTo(sink: SolveStatsSink?, firstQuery: Boolean) {
        cp.conflictStats = sink?.ca
        val search = sink?.search ?: return
        val state = cp.session
        val workBase = if (firstQuery) 0L else state.work
        val nanosBase = if (firstQuery) 0L else state.propagationNanos
        val learningBase: Map<String, Long> =
            if (firstQuery) emptyMap() else state.learnedLifecycle() + state.preparationStatistics()
        val orderingBase = if (firstQuery) ValueOrderingStats() else state.valueOrdering.snapshot()
        search.propagationWork = { (state.work - workBase).coerceAtLeast(0L) }
        search.learning = { deltaMap(state.learnedLifecycle() + state.preparationStatistics(), learningBase) }
        search.valueOrdering = { deltaValueOrdering(state.valueOrdering.snapshot(), orderingBase) }
        search.rootPropagationWork = { if (firstQuery) state.rootWork else 0L }
        search.propagationNanos = { (state.propagationNanos - nanosBase).coerceAtLeast(0L) }
        search.rootPropagationNanos = { if (firstQuery) state.rootPropagationNanos else 0L }
    }

    // [components] run in the order given.
    fun open(
        components: List<SearchComponent>,
        brancher: SearchBrancher,
        rebindable: Boolean,
        controls: SearchExecutionControls = SearchExecutionControlAdapter(params.cancellation),
    ): SearchSession {
        val enforcers = components.filterIsInstance<FiniteFactorEnforcer>()
        meteredComponents = collectMeteredComponents(components)
        cp.useEnforcingPeers(enforcers.flatMap { it.enforcingFiniteFactors(problem) }.toSet())
        val atoms = if (params.effectiveIntegerRowLearning(problem) || (rebindable && problem.numIntVars > 0)) {
            SearchAtomRegistry(problem.numBoolVars)
        } else null
        return SearchComponentSet(components, branchers = listOf(brancher)).session(
            cancellation = controls.cancellation,
            learnedDb = params.sharedLearnedDb(),
            atoms = atoms,
            executionControls = controls,
        ).also { opened = it }
    }

    // Makes the level [seed] left the root of the shared session.
    fun settleSeed(seed: PropagationResult) {
        cp.rebase()
        if (seed is PropagationResult.Unsat || cp.session.isUnsatAtRoot) {
            val levels = (seed as? PropagationResult.Unsat)?.conflictLevels ?: emptyIntArray()
            rootOutcome = bakedRefutation().copy(touchedAssumptionLevels = levels)
        }
    }

    fun bakedRefutation(): SearchOutcome.Exhausted =
        SearchOutcome.Exhausted((problem.baked as? PropagationResult.Unsat)?.let(::coreOf))

    // Each step ends where a component can pause its own initialization; the last one yields the result.
    fun prepareInitialization(): Iterator<ComponentResult?> = session.prepareInitialization { component, context ->
        when (component) {
            is CpSearchComponent -> component.prepareInitialization(context)
            is PreparingSearchComponent -> component.prepareInitialization(context)
            else -> sequence { yield(component.initialize(context)) }.iterator()
        }
    }

    // Takes what initializing the components, or binding assumptions above them, left of the root.
    fun settleRoot(
        result: ComponentResult,
        undecided: () -> SearchOutcome = { SearchOutcome.Exhausted(indeterminate = true) },
    ) {
        rootOutcome = when (result) {
            ComponentResult.Consistent -> {
                params.clauseExchange?.onSearchStart(cp.session)
                null
            }
            is ComponentResult.Conflict -> SearchOutcome.Exhausted()
            ComponentResult.Indeterminate -> undecided()
        }
    }

    fun releaseLearning() {
        opened?.releaseLearning()
        opened = null
    }
}

private fun collectMeteredComponents(components: List<SearchComponent>): Array<MeteredSearchComponent>? {
    var metered: ArrayList<MeteredSearchComponent>? = null
    for (i in components.indices) {
        val component = components[i]
        if (component is MeteredSearchComponent) {
            val list = metered ?: ArrayList<MeteredSearchComponent>(1).also { metered = it }
            list.add(component)
        }
    }
    return metered?.toTypedArray()
}

private fun sumComponentWork(components: Array<MeteredSearchComponent>): Long {
    if (components.size == 1) return components[0].nativeWork
    var total = 0L
    for (i in components.indices) {
        total = saturatedAdd(total, components[i].nativeWork)
    }
    return total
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
