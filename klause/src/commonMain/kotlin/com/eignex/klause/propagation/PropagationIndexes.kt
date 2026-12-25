package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.IndexedPresolveClausePropagator
import com.eignex.klause.factor.bool.IndexedPseudoBooleanPropagator
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.paused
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
    val basePbCatalog: BasePbCatalog? = null,
) {
    companion object {
        fun preparation(problem: Problem, propagators: Array<Propagator>): Sequence<PropagationIndexes?> = sequence {
            val boolCounts = paused(IntArray(problem.numBoolVars))
            val intCounts = paused(IntArray(problem.numIntVars))
            val nonBoolCounts = paused(IntArray(problem.numBoolVars))
            val nonIntCounts = paused(IntArray(problem.numIntVars))
            var watched: Array<IntHashSet?>? = null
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
                    if (watched == null) {
                        watched = arrayOfNulls<IntHashSet>(problem.numFactors)
                        yield(null)
                    }
                    val vars = IntHashSet(watches.size)
                    for (watch in watches) {
                        vars.add(IntEvent.intVarOf(watch))
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                    }
                    watched[fid] = vars
                }
                deltas = deltas || prop.consumesIntEventDelta
                if (prop !== NoPropagator) {
                    val wakesOnBool = prop.initialBoolWatchers == null &&
                        prop !== IndexedPresolveClausePropagator &&
                        prop !== IndexedPseudoBooleanPropagator
                    for (v in problem.factors[fid].boolVars) {
                        boolCounts[v]++
                        if (wakesOnBool) nonBoolCounts[v]++
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                    }
                    for (v in problem.factors[fid].intVars) {
                        intCounts[v]++
                        if (watched?.get(fid)?.contains(v) != true) nonIntCounts[v]++
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                    }
                }
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            val bools = paused(arrayOfNulls<IntArray>(boolCounts.size))
            val ints = paused(arrayOfNulls<IntArray>(intCounts.size))
            val nonBools = paused(arrayOfNulls<IntArray>(boolCounts.size))
            val nonInts = paused(arrayOfNulls<IntArray>(intCounts.size))
            // A wakeup row is an ordered subset of the full row. Equal counts allow one shared backing array.
            for (v in bools.indices) {
                val count = boolCounts[v]
                val wakeCount = nonBoolCounts[v]
                val row = occurrenceRow(count)
                bools[v] = row
                nonBools[v] = when (wakeCount) {
                    count -> row
                    1 -> null // A filtered singleton can borrow the sole waking factor's row during filling.
                    else -> occurrenceRow(wakeCount)
                }
                boolCounts[v] = 0
                nonBoolCounts[v] = 0
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            for (v in ints.indices) {
                val count = intCounts[v]
                val wakeCount = nonIntCounts[v]
                val row = occurrenceRow(count)
                ints[v] = row
                nonInts[v] = if (wakeCount == count) row else occurrenceRow(wakeCount)
                intCounts[v] = 0
                nonIntCounts[v] = 0
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            for (fid in propagators.indices) {
                val prop = propagators[fid]
                if (prop !== NoPropagator) {
                    val wakesOnBool = prop.initialBoolWatchers == null &&
                        prop !== IndexedPresolveClausePropagator &&
                        prop !== IndexedPseudoBooleanPropagator
                    val watchedInts = watched?.get(fid)
                    var singletonWake: IntArray? = null
                    for (v in problem.factors[fid].boolVars) {
                        val row = checkNotNull(bools[v])
                        val wake = nonBools[v]
                        row[boolCounts[v]++] = fid
                        if (wake !== row && wakesOnBool) {
                            if (wake == null) {
                                nonBools[v] = singletonWake ?: intArrayOf(fid).also { singletonWake = it }
                            } else wake[nonBoolCounts[v]++] = fid
                        }
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                    }
                    for (v in problem.factors[fid].intVars) {
                        val row = checkNotNull(ints[v])
                        val wake = checkNotNull(nonInts[v])
                        row[intCounts[v]++] = fid
                        if (wake !== row && watchedInts?.contains(v) != true) wake[nonIntCounts[v]++] = fid
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                    }
                }
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            val basePbCatalog = if (clausal) null else {
                var catalog: BasePbCatalog? = null
                for (step in BasePbCatalog.preparation(problem, propagators)) {
                    if (step != null) catalog = step
                    yield(null)
                }
                catalog
            }
            @Suppress("UNCHECKED_CAST")
            yield(PropagationIndexes(
                bools as Array<IntArray>, ints as Array<IntArray>,
                nonBools as Array<IntArray>, nonInts as Array<IntArray>, events, deltas, clausal, basePbCatalog,
            ))
        }

        private fun occurrenceRow(count: Int): IntArray = if (count == 0) emptyIntArray() else IntArray(count)
    }
}
