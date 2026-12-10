package com.eignex.klause.backtrack.lp

import com.eignex.klause.factor.arithmetic.internals.ceilDivLong
import com.eignex.klause.factor.arithmetic.internals.floorDivLong
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.ceil

internal class LpIncidentRowForecast(
    session: PropagationSession,
    private val objective: LinearObjective,
    private val charge: (Long) -> Unit = {},
) {
    private val boolCount = session.problem.numBoolVars
    private val size = boolCount + session.problem.numIntVars
    private val lower = LongArray(size) { id ->
        if (id < boolCount) {
            if (session.boolValue(id) == true) 1L else 0L
        } else session.intDomain(id - boolCount).min
    }
    private val upper = LongArray(size) { id ->
        if (id < boolCount) {
            if (session.boolValue(id) == false) 0L else 1L
        } else session.intDomain(id - boolCount).max
    }
    private val factors = session.problem.factors

    init {
        charge(2L * size)
    }

    fun order(
        first: SearchDecision,
        second: SearchDecision,
        cutoff: Double,
        cancelled: () -> Boolean = { false },
    ): Pair<Boolean, Boolean>? {
        if (!cutoff.isFinite() || kotlin.math.abs(cutoff) >= EXACT_LONG_DOUBLE ||
            objective.realCoefficientValues.any { it != 0.0 }
        ) return null
        val firstFloor = floor(first, cancelled) ?: return null
        val secondFloor = floor(second, cancelled) ?: return null
        val target = ceil(cutoff).toLong()
        return (firstFloor >= target) to (secondFloor >= target)
    }

    private fun floor(decision: SearchDecision, cancelled: () -> Boolean): Long? {
        val branch = when (decision) {
            is SearchDecision.Bool -> Lit.variable(decision.literal)
            is SearchDecision.IntAtLeast -> boolCount + decision.variable
            is SearchDecision.IntAtMost -> boolCount + decision.variable
            else -> return null
        }
        if (cancelled()) return null
        charge(2L * size)
        val lo = lower.copyOf()
        val hi = upper.copyOf()
        when (decision) {
            is SearchDecision.Bool -> if (Lit.isPositive(decision.literal)) lo[branch] = 1L else hi[branch] = 0L
            is SearchDecision.IntAtLeast -> lo[branch] = maxOf(lo[branch], decision.lower)
            is SearchDecision.IntAtMost -> hi[branch] = minOf(hi[branch], decision.upper)
            else -> return null
        }
        if (lo[branch] > hi[branch]) return null
        charge(2L * size)
        val childLo = lo.copyOf()
        val childHi = hi.copyOf()
        for (factor in factors) {
            if (cancelled()) return null
            charge(1L)
            val conjunction = factor.linearForm as? LinearForm.Conjunction ?: continue
            for (row in conjunction.rows) {
                charge(row.size.toLong())
                val rowBranch = (0 until row.size).any { variable(row.ref(it)) == branch }
                if (!rowBranch || !row.isLongUnconditional || row.relation == LinearOp.NE) continue
                project(row, lo, hi, childLo, childHi)
            }
        }
        charge(size.toLong())
        return try {
            var floor = objective.constant
            for (id in 0 until size) {
                if (childLo[id] > childHi[id]) return null
                val weight = if (id < boolCount) objective.boolWeightValues.getOrElse(id) { 0L }
                else objective.intCoefficientValues.getOrElse(id - boolCount) { 0L }
                floor = addExact(floor, mulExact(weight, if (weight >= 0L) childLo[id] else childHi[id]))
            }
            floor
        } catch (_: CheckedLongOverflowException) {
            null
        }
    }

    private fun project(row: LinearRow, lo: LongArray, hi: LongArray, childLo: LongArray, childHi: LongArray) {
        charge(2L * row.size)
        val ids = IntArray(row.size)
        val weights = LongArray(row.size)
        val distinct = IntHashSet(row.size)
        val bound = try {
            var normalizedBound = row.bound
            for (i in ids.indices) {
                val ref = row.ref(i)
                val id = variable(ref)
                if (id !in 0 until size || !distinct.add(id)) return
                var weight = row.coeff(i)
                if (Term.isBool(ref) && !Lit.isPositive(Term.lit(ref))) {
                    normalizedBound = subExact(normalizedBound, weight)
                    weight = subExact(0L, weight)
                }
                ids[i] = id
                weights[i] = weight
            }
            normalizedBound
        } catch (_: CheckedLongOverflowException) {
            return
        }
        if (row.relation != LinearOp.GE) projectUpper(ids, weights, bound, 1L, lo, hi, childLo, childHi)
        if (row.relation != LinearOp.LE) projectUpper(ids, weights, bound, -1L, lo, hi, childLo, childHi)
    }

    @Suppress("LongParameterList")
    private fun projectUpper(
        ids: IntArray,
        weights: LongArray,
        bound: Long,
        direction: Long,
        lo: LongArray,
        hi: LongArray,
        childLo: LongArray,
        childHi: LongArray,
    ) {
        charge(2L * ids.size)
        try {
            val extrema = LongArray(ids.size)
            var activity = 0L
            val rhs = mulExact(direction, bound)
            for (i in ids.indices) {
                val weight = mulExact(direction, weights[i])
                val id = ids[i]
                extrema[i] = mulExact(weight, if (weight >= 0L) lo[id] else hi[id])
                activity = addExact(activity, extrema[i])
            }
            val slack = subExact(rhs, activity)
            if (slack < 0L) return
            // Each row uses only the split box. Bounds inferred from another row cannot feed this pass.
            for (i in ids.indices) {
                val weight = mulExact(direction, weights[i])
                val id = ids[i]
                val remaining = addExact(slack, extrema[i])
                when {
                    weight > 0L -> childHi[id] = minOf(childHi[id], floorDivLong(remaining, weight))
                    weight < 0L && (weight != -1L || remaining != Long.MIN_VALUE) ->
                        childLo[id] = maxOf(childLo[id], ceilDivLong(remaining, weight))
                }
            }
        } catch (_: CheckedLongOverflowException) {
            // Contributions already inferred before an overflow remain valid independently.
        }
    }

    private fun variable(ref: Int): Int = when {
        Term.isInt(ref) -> boolCount + Term.intVar(ref)
        Term.isBool(ref) -> Lit.variable(Term.lit(ref))
        else -> -1
    }
}
