package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap

internal class PropagationBuffers(
    val assignments: BooleanAssignments,
    val rootDomains: Array<IntDomain>,
    val rootDomainsRefuted: Boolean,
    val intDomains: Array<IntDomain>,
    val dirtyBools: IntArrayDeque,
    val dirtyInts: IntArrayDeque,
    val intEvents: IntEventMachinery,
    val propQueue: IntArrayDeque,
    val propStamp: IntArray,
    val boolLevel: IntArray,
    val intLevel: IntArray,
    val intMinLevel: IntArray,
    val intMaxLevel: IntArray,
    val boolReason: IntArray,
    val intMinReason: IntArray,
    val intMaxReason: IntArray,
    val holeHistAnt: Array<ArrayList<IntArray?>?>,
    val boundMoves: Array<IntArrayList?>,
    val boundMovePriorMin: Array<LongArrayList?>,
    val boundMovePriorMax: Array<LongArrayList?>,
    val holeHistVal: Array<LongArrayList?>,
    val holeHistIndex: Array<MutableLongIntMap?>,
    val holeHistLvl: Array<IntArrayList?>,
    val holeHistPos: Array<IntArrayList?>,
    val rootHoleHist: Array<RootHoleHistory?>,
    val boolAntecedents: Array<IntArray?>,
    val intMinAntecedents: Array<IntArray?>,
    val intMaxAntecedents: Array<IntArray?>,
    val boolPinPos: IntArray,
    val atoms: AtomStore,
    val watches: BoolWatcherIndex,
    val refPayloadStore: ArrayList<Any?>,
    val binaryClauseCount: Int,
) {
    companion object {
        fun preparation(projection: PropagationProblem): Sequence<PropagationBuffers?> = sequence {
            val problem = projection.problem
            var assignments: BooleanAssignments? = null
            for (next in BooleanAssignments.preparation(problem.numBoolVars, projection.mixedClauseWatches)) {
                if (next != null) assignments = next
                yield(null)
            }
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
            val dirtyBoolCapacity = if (projection.mixedClauseWatches) 8 else problem.numBoolVars.coerceAtLeast(8)
            val dirtyBools = IntArrayDeque(initialCapacity = dirtyBoolCapacity)
            yield(null)
            val dirtyInts = IntArrayDeque(initialCapacity = problem.numIntVars.coerceAtLeast(8))
            yield(null)
            var events: IntEventMachinery? = null
            for (next in IntEventMachinery.preparation(projection)) {
                if (next != null) events = next
                yield(null)
            }
            val intEvents = checkNotNull(events)
            // The native sweep does not enqueue its base clauses in the general queue.
            val propQueueCapacity = if (projection.mixedClauseWatches) 8 else problem.numFactors.coerceAtLeast(8)
            val propQueue = IntArrayDeque(initialCapacity = propQueueCapacity)
            yield(null)
            val propStamp = IntArray(problem.numFactors.coerceAtLeast(8))
            yield(null)
            val boolLevel = IntArray(problem.numBoolVars)
            yield(null)
            for (v in boolLevel.indices) {
                boolLevel[v] = -1
                if ((v + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            val intLevel = IntArray(problem.numIntVars)
            yield(null)
            for (v in intLevel.indices) {
                intLevel[v] = -1
                if ((v + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            val intMinLevel = IntArray(problem.numIntVars)
            yield(null)
            for (v in intMinLevel.indices) {
                intMinLevel[v] = -1
                if ((v + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            val intMaxLevel = IntArray(problem.numIntVars)
            yield(null)
            for (v in intMaxLevel.indices) {
                intMaxLevel[v] = -1
                if ((v + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            val boolReason = IntArray(problem.numBoolVars)
            yield(null)
            for (v in boolReason.indices) {
                boolReason[v] = -1
                if ((v + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            val intMinReason = IntArray(problem.numIntVars)
            yield(null)
            for (v in intMinReason.indices) {
                intMinReason[v] = -1
                if ((v + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            val intMaxReason = IntArray(problem.numIntVars)
            yield(null)
            for (v in intMaxReason.indices) {
                intMaxReason[v] = -1
                if ((v + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            val holeHistAnt = arrayOfNulls<ArrayList<IntArray?>>(problem.numIntVars)
            yield(null)
            val boundMoves = arrayOfNulls<IntArrayList>(problem.numIntVars)
            yield(null)
            val boundMovePriorMin = arrayOfNulls<LongArrayList>(problem.numIntVars)
            yield(null)
            val boundMovePriorMax = arrayOfNulls<LongArrayList>(problem.numIntVars)
            yield(null)
            val holeHistVal = arrayOfNulls<LongArrayList>(problem.numIntVars)
            yield(null)
            val holeHistIndex = arrayOfNulls<MutableLongIntMap>(problem.numIntVars)
            yield(null)
            val holeHistLvl = arrayOfNulls<IntArrayList>(problem.numIntVars)
            yield(null)
            val holeHistPos = arrayOfNulls<IntArrayList>(problem.numIntVars)
            yield(null)
            val rootHoleHist = arrayOfNulls<RootHoleHistory>(problem.numIntVars)
            yield(null)
            val boolAntecedents = arrayOfNulls<IntArray>(problem.numBoolVars)
            yield(null)
            val intMinAntecedents = arrayOfNulls<IntArray>(problem.numIntVars)
            yield(null)
            val intMaxAntecedents = arrayOfNulls<IntArray>(problem.numIntVars)
            yield(null)
            val boolPinPos = IntArray(problem.numBoolVars)
            yield(null)
            val atoms = AtomStore(problem.numIntVars)
            yield(null)
            var watcherIndex: BoolWatcherIndex? = null
            for (next in BoolWatcherIndex.preparation(problem.numBoolVars, problem.numFactors)) {
                if (next != null) watcherIndex = next
                yield(null)
            }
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
                checkNotNull(assignments),
                rootDomains,
                baked?.rootDomainsRefuted ?: (reader?.refuted == true),
                intDomains,
                dirtyBools,
                dirtyInts,
                intEvents,
                propQueue,
                propStamp,
                boolLevel,
                intLevel,
                intMinLevel,
                intMaxLevel,
                boolReason,
                intMinReason,
                intMaxReason,
                holeHistAnt,
                boundMoves,
                boundMovePriorMin,
                boundMovePriorMax,
                holeHistVal,
                holeHistIndex,
                holeHistLvl,
                holeHistPos,
                rootHoleHist,
                boolAntecedents,
                intMinAntecedents,
                intMaxAntecedents,
                boolPinPos,
                atoms,
                checkNotNull(watcherIndex),
                refPayloadStore,
                binaryClauseCount,
            ))
        }
    }
}
