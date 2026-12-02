package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpCertificationGrant
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.monotonicNanos
import com.eignex.klause.util.pollStop
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.roundToLong

// The compact model supplies a point proposal. Full source authority remains with the owning system.
internal class UnitMarginPointProposal(private val stop: ExecutionControl) : AutoCloseable {
    private class Layout(
        val revision: Long,
        val destination: IntArray,
        val offset: Array<BigFraction>,
        val base: ExactLpModel,
        val owner: LpScopedSolver,
    )

    private var layout: Layout? = null

    fun propose(
        source: LpExactState,
        margin: Int,
        termAt: (Int) -> Map<Int, BigFraction>?,
        accepts: (List<BigFraction>, ExecutionControl) -> Boolean,
        observe: (String, Long) -> Unit,
    ): List<BigFraction>? {
        if (source.conflict != null || margin <= 0 || margin != source.model.n - 1) return null
        val limit = minOf(1_000_000L, stop.admission?.quotaRemaining?.div(4) ?: Long.MAX_VALUE)
        if (limit <= 0L || stop()) return null
        val budget = ArithmeticBudget(stop, limit)
        val numericalStop = object : ExecutionControl(budget) {
            override val accounting: WorkMeter? get() = null
            override val admission: ArithmeticWorkSource? get() = null
        }
        observe("ATTEMPTS", 1L)
        val start = monotonicNanos()
        var accepted = false
        var stage = "LAYOUT"
        try {
            val current = layout?.takeIf {
                it.revision == source.matrixRevision && it.destination.size == source.model.m
            } ?: makeLayout(source, margin, termAt, budget)?.also {
                layout?.owner?.close()
                layout = it
                observe("LAYOUTS", 1L)
            } ?: return null
            stage = "BOUNDS"
            val columns = projectedBounds(source, current, margin, budget) ?: return null
            val projected = LpExactState(current.base.withBoundColumns(columns))
            if (budget()) return null
            stage = "PREPARATION"
            val owner = current.owner
            val preparedBefore = owner.metrics.preparationWork
            val ready = try {
                owner.resetRoot(projected, numericalStop) &&
                    owner.prepare(numericalStop, limit - budget.spent)
            } finally {
                val preparation = (owner.metrics.preparationWork - preparedBefore).coerceAtLeast(0L)
                observe("PREPARATION_WORK", preparation)
                budget.charge(preparation)
            }
            if (!ready || budget()) return null
            stage = "NUMERICAL"
            val result = try {
                owner.solveFloat(
                    token = numericalStop,
                    allowance = LpFloatAllowance(limit - budget.spent, iterations = 256),
                )?.second
            } finally {
                budget.charge(saturatedAdd(owner.lastMetrics.workOps, owner.lastMetrics.preparationOps))
            }
            observe("FLOAT_" + (owner.lastFloatTermination?.name ?: "NONE"), 1L)
            if (result == null) return null
            stage = "CANDIDATE"
            if (budget() || result.primal.size != margin) return null
            val point = ArrayList<BigFraction>(margin + 1)
            for (value in result.primal) {
                budget.charge(1L)
                if (budget.pollStop() || !value.isFinite() || value !in -EXACT_INTEGER_LIMIT..EXACT_INTEGER_LIMIT) {
                    return null
                }
                point += BigFraction.ofLong(value.roundToLong())
            }
            point += BigFraction.ONE
            stage = "EXACT_CHECK"
            if (!accepts(point, budget) || budget()) return null
            accepted = true
            return point
        } finally {
            observe(if (accepted) "HITS" else "FALLBACKS", 1L)
            if (!accepted) {
                observe("DECLINE_" + stage, 1L)
                if (budget.limitReached) observe("LIMIT_" + stage, 1L)
            }
            observe(if (accepted) "HIT_NANOS" else "FALLBACK_NANOS", monotonicNanos() - start)
            observe("WORK", budget.spent)
        }
    }

    private fun makeLayout(
        source: LpExactState,
        margin: Int,
        termAt: (Int) -> Map<Int, BigFraction>?,
        budget: ArithmeticBudget,
    ): Layout? {
        val rows = source.model.m
        budget.charge(4L * rows + margin)
        if (budget()) return null
        val destination = IntArray(rows)
        val offsets = Array(rows) { BigFraction.ZERO }
        val terms = LinkedHashMap<Map<Int, BigFraction>, Int>()
        for (row in 0 until rows) {
            val term = termAt(margin + 1 + row) ?: return null
            budget.charge(term.size.toLong() * 4L + 1L)
            if (budget.pollStop() || source.model.column(margin + 1 + row).origin.value != BigFraction.ZERO) {
                return null
            }
            offsets[row] = term[margin] ?: BigFraction.ZERO
            val coefficients = if (margin in term) term - margin else term
            destination[row] = margin + terms.getOrPut(coefficients) { terms.size }
        }
        val entries = List(margin) { ArrayList<ExactLpEntry>() }
        for ((term, row) in terms) {
            for ((column, coefficient) in term) {
                if (column !in entries.indices) return null
                entries[column] += ExactLpEntry(row, ExactLpNumber.of(coefficient.negated()))
            }
        }
        val columns = List(margin) { source.model.column(it).copy(bounds = ExactLpBounds()) } +
            List(terms.size) { ExactLpColumn(ExactLpBounds(), integral = false) }
        val zero = ExactLpNumber.of(0L)
        val base = ExactLpModel(
            entries, List(terms.size) { zero }, columns, List(terms.size) { ExactLpRow() },
            ExactLpObjective(List(columns.size) { zero }),
        )
        if (budget()) return null
        val owner = LpScopedSolver(LpExactState(base), cancellation = stop)
        owner.restrictPreparation(LpCertificationGrant(4_000_000L, 16L * 1024 * 1024))
        return Layout(source.matrixRevision, destination, offsets, base, owner)
    }

    private fun projectedBounds(
        source: LpExactState,
        layout: Layout,
        margin: Int,
        budget: ArithmeticBudget,
    ): List<ExactLpColumn>? {
        budget.charge(3L * layout.base.numVars)
        if (budget()) return null
        val lower = arrayOfNulls<ExactLpSide>(layout.base.numVars)
        val upper = arrayOfNulls<ExactLpSide>(layout.base.numVars)
        for (column in 0 until source.model.numVars) {
            budget.charge(1L)
            if (budget.pollStop()) return null
            if (column == margin) continue
            val row = column - margin - 1
            if (row >= 0 && !source.rows.row(row).active) continue
            val bounds = source.model.column(column).bounds
            if (bounds.lower == null && bounds.upper == null) continue
            val target = if (row < 0) column else layout.destination[row]
            val offset = if (row < 0) BigFraction.ZERO else layout.offset[row]
            mergeBound(lower, target, bounds.lower, offset, upper = false)
            mergeBound(upper, target, bounds.upper, offset, upper = true)
        }
        val columns = ArrayList<ExactLpColumn>(layout.base.numVars)
        for (index in lower.indices) {
            val bounds = ExactLpBounds(lower[index], upper[index])
            if (!bounds.consistent) return null
            columns += layout.base.column(index).copy(bounds = bounds)
        }
        return columns
    }

    private fun mergeBound(
        bounds: Array<ExactLpSide?>,
        column: Int,
        side: ExactLpSide?,
        offset: BigFraction,
        upper: Boolean,
    ) {
        if (side == null) return
        val next = if (offset.isZero) side.number else ExactLpNumber.of(side.number.value - offset)
        val previous = bounds[column]?.number?.value
        if (previous == null || if (upper) next.value < previous else next.value > previous) {
            bounds[column] = ExactLpSide(next)
        }
    }

    override fun close() {
        val previous = layout
        layout = null
        previous?.owner?.close()
    }
}

private const val EXACT_INTEGER_LIMIT = 4_503_599_627_370_496.0
