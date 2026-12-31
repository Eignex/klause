package com.eignex.klause.lp

import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.util.numbers.BigFraction

// JVM arrays cannot be allocated at or near Int.MAX_VALUE; reject before reserving or allocating column arrays.
private const val MAX_SPARSE_DIMENSION: Long = Int.MAX_VALUE - 8L

internal enum class SparseSourceLpDecline { CANCELLED, SHAPE, WORK, ALLOCATION }

internal enum class SparseSourceLpRowPolicy { IDENTITY, UNCONDITIONAL_EQUALITIES }

internal class SparseSourceLpPreparation(
    val prepared: SparseSourceLp?,
    val decline: SparseSourceLpDecline?,
    val work: Long,
    val allocation: Long,
)

// Preparation admits sparse authority, independently of exact-primal reconstruction and basis fill.
internal class SparseSourceLp private constructor(
    val model: ExactLpModel,
    val pointMarginColumn: Int?,
) {
    companion object {
        fun prepare(
            rows: List<ExactRationalInequality>,
            columns: List<ExactLpColumn>,
            costs: List<BigFraction>,
            constant: BigFraction,
            cancellation: ExecutionControl = ExecutionControl.Never,
            rowPolicy: SparseSourceLpRowPolicy = SparseSourceLpRowPolicy.IDENTITY,
            pointMargin: Boolean = false,
            workLimit: Long = Long.MAX_VALUE,
            allocationLimit: Long = Long.MAX_VALUE,
        ): SparseSourceLpPreparation {
            val meter = SparsePreparationMeter(workLimit, allocationLimit, cancellation)
            fun result(prepared: SparseSourceLp? = null) =
                SparseSourceLpPreparation(prepared, meter.decline, meter.work, meter.allocation)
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
            // Reserves space for the owned CSC, vectors and constructor copies. Exact payload is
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
                    if (row.columns[entry] !in columns.indices) {
                        meter.decline = SparseSourceLpDecline.SHAPE
                        return result()
                    }
                    val value = row.coefficients[entry]
                    if (!meter.number(value)) return result()
                }
            }
            val emittedRows = ArrayList<ExactRationalInequality>(rows.size)
            val equalities = BooleanArray(rows.size)
            var sourceRow = 0
            while (sourceRow < rows.size) {
                if (!meter.reserve(1L, 0L)) return result()
                val paired = rowPolicy == SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES &&
                    sourceRow + 1 < rows.size && meter.opposite(rows[sourceRow], rows[sourceRow + 1])
                if (!meter.poll()) return result()
                equalities[emittedRows.size] = paired
                emittedRows += rows[sourceRow]
                sourceRow += if (paired) 2 else 1
            }
            val matrix = List(structuralColumns.toInt()) { ArrayList<ExactLpEntry>() }
            val rhs = ArrayList<ExactLpNumber>(emittedRows.size)
            val zero = ExactLpNumber.of(0L)
            val one = ExactLpNumber.of(1L)
            for (id in emittedRows.indices) {
                if (!meter.poll()) return result()
                val row = emittedRows[id]
                for (entry in row.columns.indices) {
                    if (!meter.poll()) return result()
                    val coefficient = row.coefficients[entry]
                    if (coefficient.isZero) continue
                    if (!meter.reserve(4L, 192L)) return result()
                    val column = row.columns[entry]
                    matrix[column].add(ExactLpEntry(id, ExactLpNumber.of(coefficient)))
                }
                if (marginColumn != null && row.strict) {
                    if (!meter.reserve(4L, 192L)) return result()
                    matrix[marginColumn].add(ExactLpEntry(id, one))
                }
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
                        ExactLpSide(zero).takeIf { equalities[id] }), integral = false)
                },
                emittedRows.map { ExactLpRow(strict = it.strict && marginColumn == null) },
                ExactLpObjective(costs.map(ExactLpNumber::of) +
                    (if (marginColumn == null) emptyList() else listOf(ExactLpNumber.of(-1L))) +
                    List(emittedRows.size) { zero },
                    ExactLpNumber.of(constant)),
            )
            if (!meter.poll()) return result()
            val prepared = SparseSourceLp(model, marginColumn)
            return if (meter.poll()) result(prepared) else result()
        }
    }
}

private class SparsePreparationMeter(
    private val workLimit: Long,
    private val allocationLimit: Long,
    private val cancellation: ExecutionControl,
) {
    var decline: SparseSourceLpDecline? = null
    var work = 0L
        private set
    var allocation = 0L
        private set

    fun poll(): Boolean {
        if (decline == null && cancellation()) decline = SparseSourceLpDecline.CANCELLED
        return decline == null
    }

    fun reserve(operations: Long, bytes: Long): Boolean {
        if (!poll()) return false
        decline = when {
            operations > workLimit - work -> SparseSourceLpDecline.WORK
            bytes > allocationLimit - allocation -> SparseSourceLpDecline.ALLOCATION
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
        val width = value.numeratorBitLength().toLong() + value.denominatorBitLength()
        return reserve((width + 63L) / 64L, (width + 7L) / 8L * 4L)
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
