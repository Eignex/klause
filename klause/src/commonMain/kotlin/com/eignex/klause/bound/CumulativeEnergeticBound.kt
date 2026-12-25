package com.eignex.klause.bound

import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact

// Energetic reasoning (Baptiste, Le Pape and Nuijten, "Satisfiability tests and time-bound adjustments for
// cumulative scheduling problems", Annals of Operations Research 1999, https://doi.org/10.1023/A:1018995000688,
// after Lopez, Erschler and Esquirol 1992): a window `[t1, t2)` whose summed mandatory energy exceeds
// `capacity·(t2 − t1)` prunes the node. Required energy uses minimum demands and durations of definitely-present
// tasks and capacity its maximum, so a reported overflow is always real.
internal class CumulativeEnergeticBound(
    problem: Problem,
    private val factors: List<Cumulative> = problem.factors.filterIsInstance<Cumulative>(),
) : SchedulingFeasibilityBound {

    val applicable: Boolean get() = factors.isNotEmpty()

    // The nogood negates the bound atoms that pin each contributing task's mandatory overlap and the max
    // capacity. It follows from the constraint alone, so it is global and can be registered lazily at a restart.
    override fun check(
        session: PropagationSession,
        cancellation: ExecutionControl,
        workBudget: Long,
    ): SchedulingCheckResult {
        val meter = BoundWorkMeter(cancellation, workBudget)
        var completed = true
        for (c in factors) {
            val window = overloadedWindow(c, session, meter)
            if (window != null) {
                return SchedulingCheckResult(
                    infeasible = true,
                    completed = true,
                    workSpent = meter.spent,
                    explanation = { windowClause(c, session, window) },
                )
            }
            if (meter.stopped) {
                completed = false
                break
            }
        }
        return SchedulingCheckResult(infeasible = false, completed = completed, workSpent = meter.spent)
    }

    // An overflow must not wrap into a spurious "infeasible", so it reports "cannot prove infeasible".
    private fun overloadedWindow(
        c: Cumulative,
        session: PropagationSession,
        meter: BoundWorkMeter,
    ): OverloadedWindow? = try {
        findOverloadedWindow(c, session, meter)
    } catch (_: CheckedLongOverflowException) {
        null
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "LongMethod", "ReturnCount")
    private fun findOverloadedWindow(
        c: Cumulative,
        session: PropagationSession,
        meter: BoundWorkMeter,
    ): OverloadedWindow? {
        val n = c.starts.size
        if (n == 0) return null
        val capacity = if (c.capacityVar >= 0) session.intDomain(c.capacityVar).max else c.capacity

        val est = LongArray(n)
        val lst = LongArray(n)
        val dur = LongArray(n)
        val dem = LongArray(n)
        val taskIdx = IntArray(n)
        var activeCount = 0
        val startSet = LongHashSet()
        val endSet = LongHashSet()
        for (i in 0 until n) {
            if (!meter.charge(1L)) return null
            if (c.presents.isNotEmpty() && session.litTruth(c.presents[i]) != true) continue
            val sd = session.intDomain(c.starts[i])
            val taskEst = sd.min
            val taskLst = sd.max
            val taskDur = minOrConst(session, c.durationVars, i, c.durations[i])
            val taskDem = minOrConst(session, c.resourceVars, i, c.resources[i])
            if (taskDur <= 0L || taskDem <= 0L) continue
            val slot = activeCount++
            est[slot] = taskEst
            lst[slot] = taskLst
            dur[slot] = taskDur
            dem[slot] = taskDem
            taskIdx[slot] = i
            startSet.add(taskEst)
            endSet.add(addExact(taskLst, taskDur))
        }
        if (activeCount == 0) return null

        val starts = startSet.toLongArray().also { it.sort() }
        val ends = endSet.toLongArray().also { it.sort() }

        // A subset of the energetic windows: left edges from earliest starts, right edges from latest completions.
        var firstEnd = 0
        for (a in starts.indices) {
            val t1 = starts[a]
            while (firstEnd < ends.size && ends[firstEnd] <= t1) firstEnd++
            for (b in firstEnd until ends.size) {
                val t2 = ends[b]
                if (!meter.charge(activeCount.toLong())) return null
                val width = subExact(t2, t1)
                var required = 0L
                for (i in 0 until activeCount) {
                    if ((i and 0xFFF) == 0 && i > 0 && meter.pollCancelled()) return null
                    val overlap = mandatoryOverlap(est[i], lst[i], dur[i], t1, t2)
                    if (overlap > 0L) required = addExact(required, mulExact(dem[i], overlap))
                }
                if (required > mulExact(capacity, width)) {
                    val contributes = BooleanArray(activeCount) {
                        mandatoryOverlap(est[it], lst[it], dur[it], t1, t2) > 0L
                    }
                    return OverloadedWindow(activeCount, taskIdx, est, lst, dur, dem, contributes, capacity)
                }
            }
        }
        return null
    }

    private fun windowClause(c: Cumulative, session: PropagationSession, window: OverloadedWindow): IntArray {
        val lits = IntArrayList()
        fun geNot(v: Int, k: Long) = lits.add(session.boundGeLit(v, k, positive = false))
        for (slot in 0 until window.activeCount) {
            if (!window.contributes[slot]) continue
            val i = window.taskIdx[slot]
            if (c.presents.isNotEmpty()) lits.add(Lit.negate(c.presents[i]))
            geNot(c.starts[i], window.est[slot])
            lits.add(session.boundLeLit(c.starts[i], window.lst[slot], positive = false))
            if (c.durationVars.isNotEmpty()) geNot(c.durationVars[i], window.dur[slot])
            if (c.resourceVars.isNotEmpty()) geNot(c.resourceVars[i], window.dem[slot])
        }
        if (c.capacityVar >= 0) lits.add(session.boundLeLit(c.capacityVar, window.capacity, positive = false))
        return lits.toIntArray()
    }

    private fun minOrConst(session: PropagationSession, vars: IntArray, i: Int, const: Long): Long =
        if (vars.isNotEmpty()) session.intDomain(vars[i]).min else const

    private fun mandatoryOverlap(est: Long, lst: Long, dur: Long, t1: Long, t2: Long): Long {
        val left = subExact(addExact(est, dur), t1)
        val right = subExact(t2, lst)
        val m = minOf(minOf(dur, subExact(t2, t1)), minOf(left, right))
        return if (m > 0L) m else 0L
    }
}

// A window whose mandatory energy exceeds its capacity, with the bounds that place each contributing task in it.
@Suppress("LongParameterList")
private class OverloadedWindow(
    val activeCount: Int,
    val taskIdx: IntArray,
    val est: LongArray,
    val lst: LongArray,
    val dur: LongArray,
    val dem: LongArray,
    val contributes: BooleanArray,
    val capacity: Long,
)
