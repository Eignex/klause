@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.IndexedPresolveClausePropagator
import com.eignex.klause.factor.bool.IndexedPseudoBooleanPropagator
import com.eignex.klause.factor.bool.isClausal
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.scheduling.DiffnPropagator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.selectedFactorProjections
import com.eignex.klause.solver.validation.DiscreteFloatRows
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.concurrent.Mutex
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi

/**
 * Propagation-engine projection of an immutable `Problem`. It owns the propagator table and shared
 * occurrence indexes, keeping those engine allocations out of the model object.
 */
class PropagationProblem private constructor(
    /** Immutable model data compiled by this projection. */
    val problem: Problem,
    private val preparedPropagators: Array<out Propagator>?,
    private val preparedIndexes: PropagationIndexes? = null,
    internal val selection: PreparedFactorProjections? = null,
    internal val mutablePresolve: Boolean = false,
    private val preparedLinkedDiffnBoxes: LinkedDiffnBoxes? = null,
    shareNativeWatchSeed: Boolean = false,
    internal val mixedClauseWatches: Boolean = false,
) {
    /** Construct a private propagation projection over [problem]. */
    constructor(problem: Problem) : this(problem, null, null, (problem as? BakedProblem)?.factorProjections)

    /** Open private mechanisms selected for [problem] during preparation. */
    constructor(problem: Problem, selection: PreparedFactorProjections) : this(problem, null, null, selection) {
        selection.requireSource(problem)
    }

    internal fun bakeRetainedView(view: Problem, factorIndices: IntArray,
        cancellation: ExecutionControl): BakedProblem? {
        require(view.numBoolVars == problem.numBoolVars && view.numIntVars == problem.numIntVars &&
            view.numRealVars == problem.numRealVars && factorIndices.size == view.numFactors &&
            factorIndices.indices.all { index ->
                val original = factorIndices[index]
                original in problem.factors.indices && view.factors[index] === problem.factors[original]
            }
        ) { "retained propagation view differs from its original coordinates or factors" }
        val captured = selection ?: problem.selectedFactorProjections()
        val checks = captured.projected(view, factorIndices).forOriginalPointCheck() ?: return null
        return view.bake(checks, cancellation)
    }

    /** Whether this projection can use the packed native-SAT propagation lane. */
    val isNativeSatEligible: Boolean = (selection?.nativePropagation != false) &&
        (preparedIndexes?.nativeEligible ?: problem.isClausal())

    internal val clausalPresolve: Boolean = mutablePresolve && isNativeSatEligible

    private val nativeWatchSeedLock = if (shareNativeWatchSeed) Mutex() else null
    private val sharedNativeWatchSeed = nativeWatchSeedLock?.let { AtomicReference<NativeWatchSeed?>(null) }

    internal fun nativeWatchSeed(): NativeWatchSeed {
        val lock = nativeWatchSeedLock ?: return buildNativeWatchSeed(false)
        val cache = checkNotNull(sharedNativeWatchSeed)
        return lock.withLock {
            cache.load() ?: buildNativeWatchSeed(true).also(cache::store)
        }
    }

    // A staged consumer can continue its own preparation without waiting for a sibling's builder.
    internal fun readyNativeWatchSeed(source: Problem): NativeWatchSeed? =
        if (source === problem) sharedNativeWatchSeed?.load() else null

    internal fun releaseNativeWatchSeed() {
        val lock = nativeWatchSeedLock ?: return
        lock.enter()
        try {
            sharedNativeWatchSeed?.store(null)
        } finally {
            lock.exit()
        }
    }

    private fun buildNativeWatchSeed(shared: Boolean): NativeWatchSeed =
        NativeWatchSeed(problem.factors, 2 * problem.numBoolVars, shared)

    private val compiled by lazy {
        val preparation = FactorProjectionPreparation(problem.takeUnless { mutablePresolve })
        val linkedDiffnBoxes = LinkedDiffnBoxes()
        val propagators = Array(problem.numFactors) { id ->
            val factor = problem.factors[id]
            if (mutablePresolve && factor is Clause && selection?.usesBuiltInPropagation(id) != false) {
                return@Array IndexedPresolveClausePropagator
            }
            val propagator = selection?.propagator(id, preparation) ?: factor.propagatorProjection(preparation)
            if (propagator is DiffnPropagator) {
                propagator.forEachLinkedEnd { variable, box -> linkedDiffnBoxes.add(variable, propagator, box) }
            }
            propagator
        }
        Compiled(propagators, linkedDiffnBoxes)
    }

    // Rows no propagator enforces; a leaf or point check reads them.
    internal val discreteFloatRows: DiscreteFloatRows by lazy { DiscreteFloatRows(problem) }

    internal val enginePropagators: Array<out Propagator> get() = preparedPropagators ?: compiled.propagators

    /**
     * Propagators in factor order. Pseudo-Boolean propagators carry their source row.
     * Cross-factor projections require the premises from this problem.
     */
    val propagators: Array<out Propagator> by lazy {
        val engine = enginePropagators
        if (engine.none { it === IndexedPseudoBooleanPropagator || it === IndexedPresolveClausePropagator }) {
            engine
        } else Array(engine.size) { index ->
            val propagator = engine[index]
            if (propagator === IndexedPseudoBooleanPropagator || propagator === IndexedPresolveClausePropagator) {
                problem.factors[index].propagatorProjection()
            } else propagator
        }
    }

    private val boolOccurrenceIndex = lazy {
        preparedIndexes?.boolOccurrences ?: run {
            if (isNativeSatEligible) {
                invert(problem.numBoolVars, { true }) { it.boolVars }
            } else {
                invert(problem.numBoolVars, { enginePropagators[it] !== NoPropagator }) { it.boolVars }
            }
        }
    }

    /** Borrowed read-only Boolean occurrences by variable. Rows may be shared with [nonBoolWatcherBoolOccurrences]. */
    val boolOccurrences: Array<IntArray> by boolOccurrenceIndex

    internal fun readyBoolOccurrences(variable: Int): IntArray? {
        val ready = preparedIndexes?.boolOccurrences ?: boolOccurrenceIndex.takeIf { it.isInitialized() }?.value
        return ready?.get(variable)
    }

    private val boolOccurrenceCountIndex = lazy {
        val ready = preparedIndexes?.boolOccurrences ?: boolOccurrenceIndex.takeIf { it.isInitialized() }?.value
        if (ready != null) {
            IntArray(problem.numBoolVars) { ready[it].size }
        } else {
            val counts = IntArray(problem.numBoolVars)
            val allIncluded = isNativeSatEligible
            for (fid in problem.factors.indices) {
                if (!allIncluded && enginePropagators[fid] === NoPropagator) continue
                val factor = problem.factors[fid]
                if (factor is Clause && !factor.tautological) {
                    for (lit in factor.literals) counts[Lit.variable(lit)]++
                } else {
                    for (v in factor.boolVars) counts[v]++
                }
            }
            counts
        }
    }

    internal fun boolOccurrenceCount(variable: Int): Int {
        val ready = preparedIndexes?.boolOccurrences ?: boolOccurrenceIndex.takeIf { it.isInitialized() }?.value
        return ready?.get(variable)?.size ?: boolOccurrenceCountIndex.value[variable]
    }

    /**
     * Borrowed read-only integer occurrences by variable.
     * Rows may be shared with [nonIntEventWatcherIntOccurrences].
     */
    val intOccurrences: Array<IntArray> by lazy {
        preparedIndexes?.intOccurrences ?: run {
            if (problem.numIntVars == 0) {
                emptyArray()
            } else {
                invert(problem.numIntVars, { enginePropagators[it] !== NoPropagator }) { it.intVars }
            }
        }
    }

    /** Borrowed read-only occurrences without literal watchers. Rows may be shared with [boolOccurrences]. */
    val nonBoolWatcherBoolOccurrences: Array<IntArray> by lazy {
        preparedIndexes?.nonBoolOccurrences ?: if (clausalPresolve) {
            Array(problem.numBoolVars) { emptyIntArray() }
        } else if (mutablePresolve) {
            val engine = enginePropagators
            invert(problem.numBoolVars, { id ->
                val propagator = engine[id]
                propagator !== IndexedPresolveClausePropagator && propagator !== NoPropagator &&
                    propagator.initialBoolWatchers == null
            }) { it.boolVars }
        } else {
            val watcherFid = BooleanArray(problem.numFactors)
            var any = false
            for (fid in enginePropagators.indices) {
                if (enginePropagators[fid].initialBoolWatchers != null) {
                    watcherFid[fid] = true
                    any = true
                }
            }
            if (!any) {
                boolOccurrences
            } else {
                Array(problem.numBoolVars) { v ->
                    retain(boolOccurrences[v]) { fid -> !watcherFid[fid] }
                }
            }
        }
    }

    /** Whether any propagator subscribes to typed integer-domain events. */
    val usesIntEventWatchers: Boolean by lazy {
        preparedIndexes?.intEvents ?: (!isNativeSatEligible &&
            enginePropagators.any { it.initialIntEventWatches != null })
    }

    /** Whether any propagator consumes its dirty integer-variable delta. */
    val usesIntEventDeltaConsumers: Boolean by lazy {
        preparedIndexes?.intDeltas ?: (!isNativeSatEligible && enginePropagators.any { it.consumesIntEventDelta })
    }

    /**
     * Borrowed read-only occurrences without a typed event subscription for the variable.
     * Rows may be shared with [intOccurrences].
     */
    val nonIntEventWatcherIntOccurrences: Array<IntArray> by lazy {
        preparedIndexes?.nonIntOccurrences ?: run {
            if (!usesIntEventWatchers) {
                intOccurrences
            } else {
                val watchedVarsByFactor = arrayOfNulls<IntHashSet>(problem.numFactors)
                for (fid in enginePropagators.indices) {
                    val watches = enginePropagators[fid].initialIntEventWatches ?: continue
                    val watched = IntHashSet(watches.size)
                    for (watch in watches) watched.add(IntEvent.intVarOf(watch))
                    watchedVarsByFactor[fid] = watched
                }
                Array(problem.numIntVars) { v ->
                    retain(intOccurrences[v]) { fid -> watchedVarsByFactor[fid]?.contains(v) != true }
                }
            }
        }
    }

    internal val unreadColumns: LeafColumns? by lazy { unreadColumnsOf(problem) }

    private class Compiled(val propagators: Array<Propagator>, val linkedDiffnBoxes: LinkedDiffnBoxes)

    private class LinkedDiffnBoxes {
        private class Box(val propagator: DiffnPropagator, val index: Int)

        private var byEnd: MutableIntObjectMap<MutableList<Box>>? = null

        fun add(variable: Int, propagator: DiffnPropagator, box: Int) {
            val index = byEnd ?: MutableIntObjectMap<MutableList<Box>>().also { byEnd = it }
            val boxes = index[variable] ?: ArrayList<Box>().also { index.put(variable, it) }
            boxes.add(Box(propagator, box))
        }

        fun hasPositiveArea(state: PropagationState, variable: Int): Boolean =
            byEnd?.get(variable)?.any { it.propagator.hasPositiveArea(state, it.index) } == true
    }

    internal fun hasPositiveLinkedDiffnEnd(state: PropagationState, variable: Int): Boolean =
        (preparedLinkedDiffnBoxes ?: compiled.linkedDiffnBoxes).hasPositiveArea(state, variable)

    internal companion object {
        fun forNativeWorkers(problem: BakedProblem): PropagationProblem? =
            PropagationProblem(problem, null, selection = problem.factorProjections, shareNativeWatchSeed = true)
                .takeIf { it.isNativeSatEligible }

        fun forMutablePresolve(problem: BakedProblem): PropagationProblem =
            PropagationProblem(problem, null, selection = problem.factorProjections, mutablePresolve = true)

        fun preparation(
            problem: Problem,
            selection: PreparedFactorProjections? = (problem as? BakedProblem)?.factorProjections,
            sharedIndexes: SharedPropagationIndexes? = null,
            mixedClauses: MixedClausePreparation? = null,
        ): Iterator<PropagationProblem?> = sequence {
            selection?.requireSource(problem)
            var mixedClauseWatches = false
            if (mixedClauses != null && selection?.nativePropagation != false &&
                problem.numIntVars == 0 && problem.numRealVars == 0
            ) {
                var hasWatchedClause = false
                var compatible = true
                for (fid in problem.factors.indices) {
                    when (val factor = problem.factors[fid]) {
                        is Clause -> hasWatchedClause = hasWatchedClause || factor.literals.size >= 2
                        is Cardinality, is ReifiedCardinality -> Unit
                        else -> compatible = false
                    }
                    if (mixedClauses.visit()) yield(null)
                    if (!compatible) break
                }
                mixedClauseWatches = compatible && hasWatchedClause
            }
            val preparation = FactorProjectionPreparation(problem)
            val propagators = arrayOfNulls<Propagator>(problem.numFactors)
            val linkedDiffnBoxes = LinkedDiffnBoxes()
            yield(null)
            for (fid in propagators.indices) {
                val factor = problem.factors[fid]
                if (factor is Diffn && factor.varSize) {
                    for (step in preparation.prepareDiffnEndIndex()) yield(null)
                }
                val propagator = if (mixedClauseWatches && factor is Clause && factor.literals.size >= 2) {
                    IndexedPresolveClausePropagator
                } else selection?.propagator(fid, preparation)
                    ?: factor.propagatorProjection(preparation)
                propagators[fid] = propagator
                if (propagator is DiffnPropagator) {
                    propagator.forEachLinkedEnd { variable, box ->
                        linkedDiffnBoxes.add(variable, propagator, box)
                    }
                }
                if ((fid + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            @Suppress("UNCHECKED_CAST")
            val ready = propagators as Array<Propagator>
            val shared = sharedIndexes?.takeIf { !mixedClauseWatches && it.problem === problem }
            val privateSteps = if (shared == null) PropagationIndexes.preparation(problem, ready).iterator() else null
            var indexes: PropagationIndexes? = null
            while (indexes == null) {
                indexes = if (shared == null) checkNotNull(privateSteps).next() else shared.advance(ready)
                yield(null)
            }
            yield(PropagationProblem(problem, ready, indexes, selection,
                preparedLinkedDiffnBoxes = linkedDiffnBoxes, mixedClauseWatches = mixedClauseWatches))
        }.iterator()
    }

    private inline fun retain(src: IntArray, keep: (Int) -> Boolean): IntArray {
        var kept = 0
        for (fid in src) if (keep(fid)) kept++
        if (kept == 0) return emptyIntArray()
        val out = IntArray(kept)
        var k = 0
        for (fid in src) if (keep(fid)) out[k++] = fid
        return out
    }

    private inline fun invert(slots: Int, include: (Int) -> Boolean, vars: (Factor) -> IntArray): Array<IntArray> {
        val counts = IntArray(slots)
        problem.factors.forEachIndexed { fid, factor -> if (include(fid)) for (v in vars(factor)) counts[v]++ }
        val out = Array(slots) { if (counts[it] == 0) emptyIntArray() else IntArray(counts[it]) }
        val cursor = IntArray(slots)
        problem.factors.forEachIndexed { fid, factor ->
            if (include(fid)) for (v in vars(factor)) out[v][cursor[v]++] = fid
        }
        return out
    }
}
