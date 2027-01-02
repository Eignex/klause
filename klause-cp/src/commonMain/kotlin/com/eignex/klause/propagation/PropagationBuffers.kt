package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BooleanAssignments.Companion.prepareAssignments
import com.eignex.klause.propagation.BooleanReasons.Companion.prepareReasons
import com.eignex.klause.propagation.BoundHistory.Companion.prepareBoundHistory
import com.eignex.klause.propagation.IntEventMachinery.Companion.prepareEvents
import com.eignex.klause.propagation.PropagationQueue.Companion.prepareQueue
import com.eignex.klause.util.work.paused
import com.eignex.util.collections.IntArrayDeque

internal class PropagationBuffers(
    val assignments: BooleanAssignments,
    val rootDomains: Array<IntDomain>,
    val rootDomainsRefuted: Boolean,
    val intDomains: Array<IntDomain>,
    val dirtyBools: IntArrayDeque,
    val dirtyInts: IntArrayDeque,
    val intEvents: IntEventMachinery,
    val factorQueue: PropagationQueue,
    val booleanReasons: BooleanReasons,
    val intLevel: IntArray,
    val intMinLevel: IntArray,
    val intMaxLevel: IntArray,
    val intMinReason: IntArray,
    val intMaxReason: IntArray,
    val boundHistory: BoundHistory,
    val intMinAntecedents: Array<IntArray?>,
    val intMaxAntecedents: Array<IntArray?>,
    val atoms: AtomStore,
    val watches: BoolWatcherIndex,
    val refPayloadStore: ArrayList<Any?>,
    val binaryClauseCount: Int,
)

internal suspend fun <T> SequenceScope<T?>.prepareBuffers(projection: PropagationProblem): PropagationBuffers {
    val problem = projection.problem
    val pins = prepareAssignments(problem.numBoolVars, projection.mixedClauseWatches)
    val baked = problem as? BakedProblem
    val folded = baked?.foldedIntDomains
    val reader = if (folded == null) RootIntDomainReader(problem) else null
    val rootDomains = if (folded != null) paused(folded) else {
        val source = checkNotNull(reader)
        prepareDomains(problem.numIntVars) { source.domain(it) }
    }
    return paused(PropagationBuffers(
        assignments = pins,
        rootDomains = rootDomains,
        intDomains = prepareDomains(problem.numIntVars) { rootDomains[it] },
        dirtyBools = paused(propagationDeque(problem.numBoolVars, projection.mixedClauseWatches)),
        dirtyInts = paused(propagationDeque(problem.numIntVars)),
        intEvents = prepareEvents(projection),
        factorQueue = prepareQueue(projection),
        booleanReasons = prepareReasons(pins, problem.numBoolVars),
        intLevel = prepareAbsentColumn(problem.numIntVars),
        intMinLevel = prepareAbsentColumn(problem.numIntVars),
        intMaxLevel = prepareAbsentColumn(problem.numIntVars),
        intMinReason = prepareAbsentColumn(problem.numIntVars),
        intMaxReason = prepareAbsentColumn(problem.numIntVars),
        boundHistory = prepareBoundHistory(problem.numIntVars),
        intMinAntecedents = paused(arrayOfNulls(problem.numIntVars)),
        intMaxAntecedents = paused(arrayOfNulls(problem.numIntVars)),
        atoms = paused(AtomStore(problem.numIntVars)),
        watches = prepareWatches(problem),
        refPayloadStore = preparePayloads(problem.numFactors),
        binaryClauseCount = countBinaries(problem),
        rootDomainsRefuted = baked?.rootDomainsRefuted ?: (reader?.refuted == true || problem.hasEmptyRealDomain()),
    ))
}

private suspend inline fun <T> SequenceScope<T?>.prepareDomains(size: Int, read: (Int) -> IntDomain): Array<IntDomain> {
    val domains = paused(arrayOfNulls<IntDomain>(size))
    for (v in domains.indices) {
        domains[v] = read(v)
        if ((v + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
    }
    @Suppress("UNCHECKED_CAST")
    return domains as Array<IntDomain>
}

private suspend fun <T> SequenceScope<T?>.prepareWatches(problem: Problem): BoolWatcherIndex {
    yield(null)
    return paused(BoolWatcherIndex(problem.numBoolVars, baseFactorCount = problem.numFactors, staged = true))
}

private suspend fun <T> SequenceScope<T?>.preparePayloads(size: Int): ArrayList<Any?> {
    val payloads = paused(ArrayList<Any?>(size))
    repeat(size) { fid ->
        payloads.add(null)
        if ((fid + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
    }
    return payloads
}

private suspend fun <T> SequenceScope<T?>.countBinaries(problem: Problem): Int {
    var count = 0
    for (fid in problem.factors.indices) {
        val factor = problem.factors[fid]
        if (factor is Clause && factor.literals.size == 2) count++
        if ((fid + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
    }
    return count
}
