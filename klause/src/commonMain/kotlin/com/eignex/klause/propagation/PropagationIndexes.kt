package com.eignex.klause.propagation

import com.eignex.klause.ir.Problem
import com.eignex.klause.portfolio.SheepOwner
import com.eignex.klause.portfolio.sheepCensus
import com.eignex.klause.portfolio.sheepHeapCheckpoint
import com.eignex.klause.portfolio.sheepWidths
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntHashSet

internal class PropagationIndexes(
    val boolOccurrences: Array<IntArray>,
    val intOccurrences: Array<IntArray>,
    val nonBoolOccurrences: Array<IntArray>,
    val nonIntOccurrences: Array<IntArray>,
    val intEvents: Boolean,
    val intDeltas: Boolean,
    val nativeEligible: Boolean,
) {
    companion object {
        fun preparation(problem: Problem, propagators: Array<Propagator>): Sequence<PropagationIndexes?> = sequence {
            val owner = if (sheepCensus) SheepOwner("cp-index") else null
            owner?.report("cp-index-start")
            val boolCounts = IntArray(problem.numBoolVars)
            yield(null)
            val intCounts = IntArray(problem.numIntVars)
            yield(null)
            val nonBoolCounts = IntArray(problem.numBoolVars)
            yield(null)
            val nonIntCounts = IntArray(problem.numIntVars)
            yield(null)
            val watched = arrayOfNulls<IntHashSet>(problem.numFactors)
            yield(null)
            var clausal = problem.numIntVars == 0 && problem.numRealVars == 0 &&
                problem.numBoolVars > 0 && problem.factors.isNotEmpty()
            var events = false
            var deltas = false
            var visits = 0
            for (fid in propagators.indices) {
                clausal = clausal && problem.factors[fid] is com.eignex.klause.factor.bool.Clause
                val prop = propagators[fid]
                val watches = prop.initialIntEventWatches
                if (watches != null) {
                    events = true
                    val vars = IntHashSet(watches.size)
                    for (watch in watches) {
                        vars.add(IntEvent.intVarOf(watch))
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                    }
                    watched[fid] = vars
                }
                deltas = deltas || prop.consumesIntEventDelta
                if (prop !== NoPropagator) {
                    for (v in problem.factors[fid].boolVars) {
                        boolCounts[v]++
                        if (prop.initialBoolWatchers == null) nonBoolCounts[v]++
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                    }
                    for (v in problem.factors[fid].intVars) {
                        intCounts[v]++
                        if (watched[fid]?.contains(v) != true) nonIntCounts[v]++
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                    }
                }
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            if (owner != null) sheepHeapCheckpoint("cp-equal-widths", "id=${owner.id} bool=${boolCounts.contentEquals(nonBoolCounts)} int=${intCounts.contentEquals(nonIntCounts)}")
            sheepWidths(owner, "cp-bool-full", boolCounts)
            sheepWidths(owner, "cp-bool-wakeup", nonBoolCounts)
            sheepWidths(owner, "cp-int-full", intCounts)
            sheepWidths(owner, "cp-int-wakeup", nonIntCounts)
            val bools = arrayOfNulls<IntArray>(boolCounts.size)
            yield(null)
            val ints = arrayOfNulls<IntArray>(intCounts.size)
            yield(null)
            val nonBools = arrayOfNulls<IntArray>(boolCounts.size)
            yield(null)
            val nonInts = arrayOfNulls<IntArray>(intCounts.size)
            owner?.array(bools)
            owner?.array(nonBools)
            owner?.array(ints)
            owner?.array(nonInts)
            owner?.array(boolCounts, temporary = true)
            owner?.array(nonBoolCounts, temporary = true)
            owner?.array(intCounts, temporary = true)
            owner?.array(nonIntCounts, temporary = true)
            owner?.array(watched, temporary = true)
            owner?.report("cp-row-tables")
            yield(null)
            for (v in bools.indices) {
                bools[v] = if (boolCounts[v] == 0) emptyIntArray() else IntArray(boolCounts[v])
                nonBools[v] = if (nonBoolCounts[v] == 0) emptyIntArray() else IntArray(nonBoolCounts[v])
                if (boolCounts[v] != 0) owner?.row(bools[v], wakeup = false)
                if (nonBoolCounts[v] != 0) owner?.row(nonBools[v], wakeup = true)
                if (v % 262144 == 0) owner?.report("cp-row-prefix-$v")
                boolCounts[v] = 0
                nonBoolCounts[v] = 0
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            for (v in ints.indices) {
                ints[v] = if (intCounts[v] == 0) emptyIntArray() else IntArray(intCounts[v])
                nonInts[v] = if (nonIntCounts[v] == 0) emptyIntArray() else IntArray(nonIntCounts[v])
                if (intCounts[v] != 0) owner?.row(ints[v], wakeup = false)
                if (nonIntCounts[v] != 0) owner?.row(nonInts[v], wakeup = true)
                intCounts[v] = 0
                nonIntCounts[v] = 0
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            for (fid in propagators.indices) {
                val prop = propagators[fid]
                if (prop !== NoPropagator) {
                    for (v in problem.factors[fid].boolVars) {
                        checkNotNull(bools[v])[boolCounts[v]++] = fid
                        if (prop.initialBoolWatchers == null) checkNotNull(nonBools[v])[nonBoolCounts[v]++] = fid
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                    }
                    for (v in problem.factors[fid].intVars) {
                        checkNotNull(ints[v])[intCounts[v]++] = fid
                        if (watched[fid]?.contains(v) != true) checkNotNull(nonInts[v])[nonIntCounts[v]++] = fid
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                    }
                }
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            owner?.report("cp-index-ready")
            @Suppress("UNCHECKED_CAST")
            yield(PropagationIndexes(
                bools as Array<IntArray>, ints as Array<IntArray>,
                nonBools as Array<IntArray>, nonInts as Array<IntArray>, events, deltas, clausal,
            ))
        }
    }
}
