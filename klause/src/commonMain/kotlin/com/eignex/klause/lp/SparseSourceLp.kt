package com.eignex.klause.lp

import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal data class SparseSourceLpLimits(
    val work: Long = Long.MAX_VALUE,
    val allocation: Long = Long.MAX_VALUE,
    val scalarBits: Int? = null,
) {
    init {
        require(work >= 0L && allocation >= 0L && (scalarBits == null || scalarBits > 0))
    }
}

// JVM arrays cannot be allocated at or near Int.MAX_VALUE; reject before reserving or allocating column arrays.
private const val MAX_SPARSE_DIMENSION: Long = Int.MAX_VALUE - 8L

internal enum class SparseSourceLpDecline { CANCELLED, SHAPE, SCALAR_WIDTH, WORK, ALLOCATION, CALLER_ALLOCATION }

internal enum class SparseSourceLpRowPolicy { IDENTITY, UNCONDITIONAL_EQUALITIES }

internal data class SparseSourceLpMetrics(
    val inputEntries: Long,
    val emittedEntries: Long,
    val scalarBits: Long,
    val work: Long,
    val allocation: Long,
)

internal data class SparseSourceLpPreparation(
    val prepared: SparseSourceLp?,
    val decline: SparseSourceLpDecline?,
    val metrics: SparseSourceLpMetrics,
)

// Preparation admits sparse authority, independently of exact-primal reconstruction and basis fill.
internal class SparseSourceLp private constructor(
    val model: ExactLpModel,
    val pointMarginColumn: Int?,
    private val rowSupport: List<IntArray>,
    private val columnSupport: List<IntArray>,
    val sourceRowCount: Int,
    private val primaryRows: IntArray,
    private val oppositeRows: IntArray,
) {
    val emittedRowCount: Int get() = model.m
    fun rowColumns(row: Int): IntArray = rowSupport[row].copyOf()
    fun columnRows(column: Int): IntArray = columnSupport[column].copyOf()
    fun rowSources(row: Int): IntArray = oppositeRows[row].takeIf { it >= 0 }?.let {
        intArrayOf(primaryRows[row], it)
    } ?: intArrayOf(primaryRows[row])

    fun emittedInactiveRows(
        inactive: Set<Int>, cancellation: ExecutionControl,
        onCost: (Long, Long) -> Boolean,
    ): Set<Int>? {
        if (cancellation()) return null
        if (inactive.isEmpty()) return emptySet()
        if (sourceRowCount == emittedRowCount) {
            for (row in inactive) {
                if (!onCost(1L, 0L) || cancellation() || row !in 0 until sourceRowCount) return null
            }
            return inactive
        }
        if (!onCost(1L, 128L + inactive.size * 64L) || cancellation()) return null
        val emitted = HashSet<Int>()
        for (source in inactive) {
            var lower = 0
            var upper = primaryRows.lastIndex
            while (lower <= upper) {
                if (!onCost(1L, 0L) || cancellation()) return null
                val middle = (lower + upper) ushr 1
                if (primaryRows[middle] <= source) lower = middle + 1 else upper = middle - 1
            }
            if (!onCost(3L, 0L) || cancellation() || upper < 0) return null
            val primary = primaryRows[upper]
            val opposite = oppositeRows[upper]
            if (source != primary && source != opposite) return null
            if (opposite >= 0 && (primary !in inactive || opposite !in inactive)) return null
            emitted += upper
        }
        return emitted
    }

    fun sourceRowWeights(
        weights: List<BigFraction>,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): List<BigFraction>? {
        if (weights.size != emittedRowCount || cancellation()) return null
        val expanded = MutableList(sourceRowCount) { BigFraction.ZERO }
        for (row in weights.indices) {
            if (cancellation()) return null
            val weight = weights[row]
            cancellation.charge(1L + (weight.maxBitLength() / 64L))
            if (weight < BigFraction.ZERO) {
                val opposite = oppositeRows[row]
                if (opposite < 0) return null
                expanded[opposite] = weight.negated()
            } else {
                expanded[primaryRows[row]] = weight
            }
        }
        return expanded.takeUnless { cancellation() }
    }

    companion object {
        fun prepare(
            rows: List<ExactRationalInequality>,
            columns: List<ExactLpColumn>,
            costs: List<BigFraction>,
            constant: BigFraction,
            limits: SparseSourceLpLimits,
            cancellation: ExecutionControl = ExecutionControl.Never,
            rowPolicy: SparseSourceLpRowPolicy = SparseSourceLpRowPolicy.IDENTITY,
            pointMargin: Boolean = false,
        ): SparseSourceLpPreparation {
            val meter = SparsePreparationMeter(limits, cancellation)
            var inputEntries = 0L
            var emittedEntries = 0L
            fun result(prepared: SparseSourceLp? = null) = SparseSourceLpPreparation(
                prepared, meter.decline,
                SparseSourceLpMetrics(inputEntries, emittedEntries, meter.bits, meter.work, meter.allocation),
            )
            if (!meter.reserve(1L, 0L)) return result()
            var strict = false
            if (pointMargin) for (row in rows) {
                if (!meter.reserve(1L, 0L)) return result()
                if (row.strict) {
                    strict = true
                    break
                }
            }
            val marginColumn = columns.size.takeIf { strict }
            val structuralColumns = columns.size.toLong() + if (marginColumn == null) 0L else 1L
            if (columns.size != costs.size || structuralColumns + rows.size > MAX_SPARSE_DIMENSION) {
                meter.decline = SparseSourceLpDecline.SHAPE
                return result()
            }
            // Includes the owned CSC, adjacency, vector and constructor-copy reservations. Exact payload is
            // reserved per scalar below; this is modeled preparation storage, not measured JVM allocation.
            val dimension = structuralColumns + rows.size
            if (!meter.reserve(dimension * 8L + 1L, dimension * 256L + 1024L) ||
                !meter.number(constant)
            ) return result()
            if (pointMargin && !constant.isZero) {
                meter.decline = SparseSourceLpDecline.SHAPE
                return result()
            }
            for (column in columns.indices) {
                val descriptor = columns[column]
                if (!meter.number(costs[column]) || !meter.number(descriptor.origin.value) ||
                    descriptor.bounds.lower?.let { !meter.side(it) } == true ||
                    descriptor.bounds.upper?.let { !meter.side(it) } == true
                ) return result()
                if (pointMargin && !costs[column].isZero) {
                    meter.decline = SparseSourceLpDecline.SHAPE
                    return result()
                }
            }
            if (marginColumn != null &&
                (!meter.number(BigFraction.ONE) || !meter.number(BigFraction.MINUS_ONE))
            ) return result()
            for (row in rows) {
                if (!meter.number(row.rhs)) return result()
                for (entry in row.columns.indices) {
                    if (!meter.reserve(1L, 0L)) return result()
                    inputEntries++
                    if (row.columns[entry] !in columns.indices) {
                        meter.decline = SparseSourceLpDecline.SHAPE
                        return result()
                    }
                    val value = row.coefficients[entry]
                    if (!meter.number(value)) return result()
                }
            }
            val primaryRows = ArrayList<Int>(rows.size)
            val oppositeRows = ArrayList<Int>(rows.size)
            var sourceRow = 0
            while (sourceRow < rows.size) {
                if (!meter.reserve(1L, 0L)) return result()
                primaryRows += sourceRow
                val paired = rowPolicy == SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES &&
                    sourceRow + 1 < rows.size && meter.opposite(rows[sourceRow], rows[sourceRow + 1])
                if (!meter.poll()) return result()
                oppositeRows += if (paired) sourceRow + 1 else -1
                sourceRow += if (paired) 2 else 1
            }
            val emittedRows = primaryRows.map { rows[it] }
            val matrix = List(structuralColumns.toInt()) { ArrayList<ExactLpEntry>() }
            val rowSupport = ArrayList<IntArray>(emittedRows.size)
            val rhs = ArrayList<ExactLpNumber>(emittedRows.size)
            val zero = ExactLpNumber.of(0L)
            val one = ExactLpNumber.of(1L)
            for (id in emittedRows.indices) {
                if (!meter.poll()) return result()
                val row = emittedRows[id]
                val support = ArrayList<Int>()
                for (entry in row.columns.indices) {
                    if (!meter.poll()) return result()
                    val coefficient = row.coefficients[entry]
                    if (coefficient.isZero) continue
                    if (!meter.reserve(4L, 192L)) return result()
                    emittedEntries++
                    val column = row.columns[entry]
                    matrix[column].add(ExactLpEntry(id, ExactLpNumber.of(coefficient)))
                    support += column
                }
                if (marginColumn != null && row.strict) {
                    if (!meter.reserve(4L, 192L)) return result()
                    emittedEntries++
                    matrix[marginColumn].add(ExactLpEntry(id, one))
                    support += marginColumn
                }
                rowSupport += support.toIntArray()
                rhs += ExactLpNumber.of(row.rhs)
            }
            val model = ExactLpModel(
                matrix, rhs,
                columns + (if (marginColumn == null) emptyList() else listOf(
                    ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(one)), integral = false),
                )) + emittedRows.mapIndexed { id, row ->
                    // Opposing closed inequalities share a fixed logical column; either multiplier sign
                    // lifts to one of the original source rows.
                    ExactLpColumn(ExactLpBounds(ExactLpSide(zero, row.strict && marginColumn == null),
                        ExactLpSide(zero).takeIf { oppositeRows[id] >= 0 }), integral = false)
                },
                emittedRows.map { ExactLpRow(strict = it.strict && marginColumn == null) },
                ExactLpObjective(costs.map(ExactLpNumber::of) +
                    (if (marginColumn == null) emptyList() else listOf(ExactLpNumber.of(-1L))) +
                    List(emittedRows.size) { zero },
                    ExactLpNumber.of(constant)),
            )
            if (!meter.poll()) return result()
            val adjacency = matrix.map { column ->
                column.map { it.row }.toIntArray()
            }
            if (!meter.poll()) return result()
            return result(SparseSourceLp(model, marginColumn, rowSupport, adjacency, rows.size,
                primaryRows.toIntArray(), oppositeRows.toIntArray()))
        }

        fun prepare(
            rows: List<ExactRationalInequality>,
            columns: List<ExactLpColumn>,
            costs: List<BigFraction>,
            constant: BigFraction,
            policy: SparseSourceLpPolicy,
            cancellation: ExecutionControl = ExecutionControl.Never,
            pointMargin: Boolean = false,
            funding: SourceLpFunding? = null,
        ): SparseSourceLpPreparation {
            val safety = policy.preparation
            val work = minOf(safety.work, funding?.remainingWork ?: Long.MAX_VALUE)
            val bytes = minOf(safety.allocation, funding?.remainingAllocation ?: Long.MAX_VALUE)
            val limits = if (work == safety.work && bytes == safety.allocation) safety
            else safety.copy(work = work, allocation = bytes)
            val result = prepare(rows, columns, costs, constant, limits, cancellation, policy.rowPolicy, pointMargin)
            return if (result.decline == SparseSourceLpDecline.ALLOCATION && bytes < safety.allocation) {
                result.copy(decline = SparseSourceLpDecline.CALLER_ALLOCATION)
            } else result
        }
    }
}

private class SparsePreparationMeter(private val limits: SparseSourceLpLimits,
    private val cancellation: ExecutionControl) {
    var decline: SparseSourceLpDecline? = null
    var work = 0L
        private set
    var allocation = 0L
        private set
    var bits = 0L
        private set

    fun poll(): Boolean {
        if (decline == null && cancellation()) decline = SparseSourceLpDecline.CANCELLED
        return decline == null
    }

    fun reserve(operations: Long, bytes: Long): Boolean {
        if (!poll()) return false
        decline = when {
            operations > limits.work - work -> SparseSourceLpDecline.WORK
            bytes > limits.allocation - allocation -> SparseSourceLpDecline.ALLOCATION
            else -> null
        }
        if (decline != null) return false
        work += operations
        allocation += bytes
        cancellation.charge(operations)
        return poll()
    }

    fun number(value: BigFraction): Boolean {
        if (!reserve(1L, 0L)) return false
        val numerator = value.numeratorBitLength()
        val denominator = value.denominatorBitLength()
        if (limits.scalarBits != null && maxOf(numerator, denominator) > limits.scalarBits) {
            decline = SparseSourceLpDecline.SCALAR_WIDTH
            return false
        }
        val width = numerator.toLong() + denominator
        if (!reserve((width + 63L) / 64L, (width + 7L) / 8L * 4L)) return false
        bits += width
        return true
    }

    fun side(side: ExactLpSide): Boolean {
        if (!number(side.number.value)) return false
        val premises = side.premises ?: return true
        if (!reserve(premises.size, premises.size * 32L)) return false
        return premises.boundEntries().all { number(it.threshold.value) }
    }

    fun opposite(left: ExactRationalInequality, right: ExactRationalInequality): Boolean {
        if (!reserve(1L, 0L)) return false
        if (left.strict || right.strict || left.columns.isEmpty() || left.columns.size != right.columns.size ||
            !opposite(left.rhs, right.rhs)
        ) return false
        var nonzero = false
        for (entry in left.columns.indices) {
            if (!reserve(1L, 0L) || left.columns[entry] != right.columns[entry] ||
                !opposite(left.coefficients[entry], right.coefficients[entry])
            ) return false
            nonzero = nonzero || !left.coefficients[entry].isZero
        }
        return nonzero
    }

    private fun opposite(left: BigFraction, right: BigFraction): Boolean {
        val bits = right.numeratorBitLength().toLong() + right.denominatorBitLength()
        if (!reserve(1L + (bits + 63L) / 64L, 64L + (bits + 7L) / 8L)) return false
        return left == right.negated()
    }
}
