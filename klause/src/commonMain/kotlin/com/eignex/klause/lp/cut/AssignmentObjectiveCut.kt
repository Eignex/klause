package com.eignex.klause.lp.cut

import com.eignex.klause.ir.values
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MinCostAssignment
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.mulExact

// `Σ_{i∈V} c_i·x_i ≥ assignmentMin` over an all-different group, where the bound is the exact min-cost
// assignment of the objective coefficients to distinct values. Stronger than the Hall sum cut when the `c_i`
// differ; adjusting LP multipliers alone would buy nothing by strong duality.
internal class AssignmentObjectiveCut(private val intCoef: LongArray) : CutSeparator {
    override val family: CutFamily = CutFamily.ASSIGNMENT_OBJECTIVE

    override fun separate(ctx: CutContext): List<Cut> {
        if (ctx.workLimit <= 0L || ctx.cancellation()) return emptyList()
        val work = AssignmentCutWork(ctx.cancellation, ctx.onWork, ctx.workLimit)
        val cuts = ArrayList<Cut>()
        try {
            for (vars in allDifferentGroups(ctx.problem)) {
                if (!work.checkpoint()) break
                if (vars.size < 2) continue
                if (vars.any { ctx.relaxation.intColOf[it] < 0 }) continue
                if (vars.none { intCoef.getOrElse(it) { 0L } != 0L }) continue

                val assignmentMin = assignmentMin(vars, ctx.session, ctx.tuning.maxAssignmentValues, work)
                if (work.stopped) break
                if (assignmentMin == null) continue
                // Cut is over the nonzero-cost columns; zero-cost variables only shaped the assignment.
                val cols = IntArrayList()
                val coeffs = LongArrayList()
                var lpLhs = 0.0
                for (v in vars) {
                    val c = intCoef.getOrElse(v) { 0L }
                    if (c == 0L) continue
                    val col = ctx.relaxation.intColOf[v]
                    cols.add(col)
                    coeffs.add(c)
                    lpLhs += c.toDouble() * ctx.primalOf(col)
                }
                if (lpLhs < assignmentMin - cutViolationTolerance(ctx.feasibilityTolerance)) {
                    // The assignment enumerated the live value sets hole-aware, so globality needs full
                    // domain equality with the declared sets, not just matching intervals.
                    val global = liveDomainsAreDeclared(ctx, vars)
                    cuts.add(
                        Cut(
                            SparseLongRow.take(cols.toIntArray(), coeffs.toLongArray()),
                            Relation.GE,
                            assignmentMin,
                            global,
                        ),
                    )
                }
            }
        } finally {
            work.flush()
        }
        return cuts
    }

    private fun assignmentMin(
        vars: IntArray,
        session: PropagationSession,
        maxAssignmentValues: Int,
        work: AssignmentCutWork,
    ): Long? {
        val valueIndex = MutableLongIntMap()
        val optionCount = indexDomainValues(vars, session, maxAssignmentValues, valueIndex, work)
        if (optionCount < 0 || !work.admit(vars.size.toLong() + valueIndex.size.toLong())) return null
        return solveAssignment(vars, session, valueIndex, optionCount, work)
    }

    private fun indexDomainValues(
        vars: IntArray,
        session: PropagationSession,
        maxAssignmentValues: Int,
        valueIndex: MutableLongIntMap,
        work: AssignmentCutWork,
    ): Int {
        var optionCount = 0
        for (v in vars) {
            // Abort before enumerating a domain wider than the cap.
            val span = session.intDomain(v).spanOrNull(maxAssignmentValues.toLong()) ?: return -1
            if (!work.admit(span.size.toLong())) return -1
            optionCount += span.size
            span.forEach { value ->
                if (!valueIndex.containsKey(value)) {
                    valueIndex.put(value, valueIndex.size)
                }
            }
        }
        return if (valueIndex.size in vars.size..maxAssignmentValues) optionCount else -1
    }

    private fun solveAssignment(
        vars: IntArray,
        session: PropagationSession,
        valueIndex: MutableLongIntMap,
        optionCount: Int,
        work: AssignmentCutWork,
    ): Long? = try {
        val assign = MinCostAssignment(vars.size, valueIndex.size, optionCount)
        var built = true
        for (i in vars.indices) {
            val domain = session.intDomain(vars[i])
            if (!work.admit(domain.valueCount)) {
                built = false
                break
            }
            val c = intCoef.getOrElse(vars[i]) { 0L }
            domain.values.forEach { value ->
                assign.addOption(i, valueIndex.getOrDefault(value, -1), mulExact(c, value))
            }
        }
        if (built) {
            val r = assign.solve(work::admit)
            if (!r.stopped && r.feasible) r.cost else null
        } else {
            null
        }
    } catch (_: CheckedLongOverflowException) {
        null
    }
}

private class AssignmentCutWork(
    private val cancellation: ExecutionControl,
    private val onWork: (Long) -> Unit,
    workLimit: Long,
) {
    private var remaining = workLimit.coerceAtLeast(0L)
    private var pending = 0L
    var stopped = false
        private set

    fun admit(units: Long): Boolean {
        if (stopped) return false
        val charge = units.coerceAtLeast(1L)
        if (charge > remaining) {
            flush()
            stopped = true
            return false
        }
        remaining -= charge
        pending += charge
        if (pending >= SEPARATOR_POLL_BATCH) return checkpoint()
        return true
    }

    fun checkpoint(): Boolean {
        if (stopped) return false
        flush()
        if (cancellation()) {
            stopped = true
            return false
        }
        return true
    }

    fun flush() {
        if (pending == 0L) return
        val units = pending
        pending = 0L
        cancellation.charge(units)
        onWork(units)
    }
}
