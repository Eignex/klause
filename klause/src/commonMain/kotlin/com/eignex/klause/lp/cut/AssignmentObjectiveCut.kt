package com.eignex.klause.lp.cut

import com.eignex.klause.ir.values
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.propagation.PropagationSession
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
        val work = SeparationWork(ctx)
        val cuts = ArrayList<Cut>()
        try {
            for (vars in allDifferentGroups(ctx.problem)) {
                work.checkpoint()
                if (vars.size < 2) continue
                if (vars.any { ctx.relaxation.intColOf[it] < 0 }) continue
                if (vars.none { intCoef.getOrElse(it) { 0L } != 0L }) continue

                val assignmentMin = assignmentMin(vars, ctx.session, ctx.tuning.maxAssignmentValues, work) ?: continue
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
        } catch (_: SeparationStopped) {
            // Only cuts from finished assignments are kept.
        } finally {
            work.flush()
        }
        return cuts
    }

    private fun assignmentMin(
        vars: IntArray,
        session: PropagationSession,
        maxAssignmentValues: Int,
        work: SeparationWork,
    ): Long? {
        val valueIndex = MutableLongIntMap()
        val optionCount = indexDomainValues(vars, session, maxAssignmentValues, valueIndex, work)
        if (optionCount < 0) return null
        work.visit(vars.size.toLong() + valueIndex.size.toLong())
        return solveAssignment(vars, session, valueIndex, optionCount, work)
    }

    private fun indexDomainValues(
        vars: IntArray,
        session: PropagationSession,
        maxAssignmentValues: Int,
        valueIndex: MutableLongIntMap,
        work: SeparationWork,
    ): Int {
        var optionCount = 0
        for (v in vars) {
            // Abort before enumerating a domain wider than the cap.
            val span = session.intDomain(v).spanOrNull(maxAssignmentValues.toLong()) ?: return -1
            work.visit(span.size)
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
        work: SeparationWork,
    ): Long? = try {
        val assign = MinCostAssignment(vars.size, valueIndex.size, optionCount)
        for (i in vars.indices) {
            val domain = session.intDomain(vars[i])
            work.visit(domain.valueCount)
            val c = intCoef.getOrElse(vars[i]) { 0L }
            domain.values.forEach { value ->
                assign.addOption(i, valueIndex.getOrDefault(value, -1), mulExact(c, value))
            }
        }
        val r = assign.solve { units ->
            work.visit(units)
            true
        }
        if (r.feasible) r.cost else null
    } catch (_: CheckedLongOverflowException) {
        null
    }
}
