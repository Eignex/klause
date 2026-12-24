package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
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
) {
    companion object {
        fun preparation(projection: PropagationProblem): Sequence<PropagationBuffers?> = sequence {
            val problem = projection.problem
            val pins = prepared(BooleanAssignments.preparation(problem.numBoolVars, projection.mixedClauseWatches))
            val baked = problem as? BakedProblem
            val folded = baked?.foldedIntDomains
            val roots = if (folded == null) arrayOfNulls<IntDomain>(problem.numIntVars) else null
            val reader = if (roots != null) RootIntDomainReader(problem) else null
            yield(null)
            if (roots != null && reader != null) {
                for (v in roots.indices) {
                    roots[v] = reader.domain(v)
                    if ((v + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                }
            }
            @Suppress("UNCHECKED_CAST")
            val rootDomains = folded ?: (roots as Array<IntDomain>)
            val domains = arrayOfNulls<IntDomain>(problem.numIntVars)
            yield(null)
            for (v in domains.indices) {
                domains[v] = rootDomains[v]
                if ((v + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            @Suppress("UNCHECKED_CAST")
            val intDomains = domains as Array<IntDomain>
            val dirtyBools = propagationDeque(problem.numBoolVars, projection.mixedClauseWatches)
            yield(null)
            val dirtyInts = propagationDeque(problem.numIntVars)
            yield(null)
            val intEvents = prepared(IntEventMachinery.preparation(projection))
            val factorQueue = prepared(PropagationQueue.preparation(projection))
            val booleanReasons = prepared(BooleanReasons.preparation(pins, problem.numBoolVars))
            val intLevel = prepareAbsentColumn(problem.numIntVars)
            val intMinLevel = prepareAbsentColumn(problem.numIntVars)
            val intMaxLevel = prepareAbsentColumn(problem.numIntVars)
            val intMinReason = prepareAbsentColumn(problem.numIntVars)
            val intMaxReason = prepareAbsentColumn(problem.numIntVars)
            val boundHistory = prepared(BoundHistory.preparation(problem.numIntVars))
            val intMinAntecedents = arrayOfNulls<IntArray>(problem.numIntVars)
            yield(null)
            val intMaxAntecedents = arrayOfNulls<IntArray>(problem.numIntVars)
            yield(null)
            val atoms = AtomStore(problem.numIntVars)
            yield(null)
            val watches = prepared(BoolWatcherIndex.preparation(problem.numBoolVars, problem.numFactors))
            val refPayloadStore = ArrayList<Any?>(problem.numFactors)
            yield(null)
            repeat(problem.numFactors) { fid ->
                refPayloadStore.add(null)
                if ((fid + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            var binaryClauseCount = 0
            for (fid in problem.factors.indices) {
                val factor = problem.factors[fid]
                if (factor is Clause && factor.literals.size == 2) binaryClauseCount++
                if ((fid + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            yield(PropagationBuffers(
                pins,
                rootDomains,
                baked?.rootDomainsRefuted ?: (reader?.refuted == true),
                intDomains,
                dirtyBools,
                dirtyInts,
                intEvents,
                factorQueue,
                booleanReasons,
                intLevel,
                intMinLevel,
                intMaxLevel,
                intMinReason,
                intMaxReason,
                boundHistory,
                intMinAntecedents,
                intMaxAntecedents,
                atoms,
                watches,
                refPayloadStore,
                binaryClauseCount,
            ))
        }
    }
}
