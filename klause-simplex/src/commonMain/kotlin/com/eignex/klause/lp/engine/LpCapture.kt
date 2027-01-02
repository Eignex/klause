package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
fun LpModel.canCaptureKey(): Boolean {
    if (exactState != null || stateKeySize() > MAX_EXACT_STATE_KEY_VALUES) return false
    if (n < 0 || m < 0 || n.toLong() + m > Int.MAX_VALUE || rowPremises.size != m) return false
    if (!validMatrix(csc.colPtr, csc.rowIdx, csc.colVal.size) || rhs.size != m ||
        cost.size != numVars || lower.size != numVars || hasLower.size != numVars ||
        upper.size != numVars || hasUpper.size != numVars || tag.size != n ||
        rowGlobal.size != m || rowStrict.size != m || colContinuous.size != n
    ) return false
    for (premise in rowPremises) {
        if (premise == null) continue
        if (premise.vars.size != premise.isUpper.size || premise.vars.size != premise.thresholds.size ||
            premise.vars.any { it < 0 }
        ) return false
    }
    val view = doubleView ?: return colContinuous.none { it } && rowStrict.none { it }
    if (!validMatrix(view.colPtr, view.rowIdx, view.colVal.size) || view.rhs.size != m ||
        view.cost.size != numVars || view.lower.size != numVars || view.hasLower.size != numVars ||
        view.upper.size != numVars || view.hasUpper.size != numVars
    ) return false
    if (!view.shifts.isInitialized()) return true
    val exact = view.shifts.value
    return exact.rows.all { it in 0 until m } && exact.columns.all { it in 0 until numVars } &&
        exact.lowerColumns.all { it in 0 until numVars }
}

private fun LpModel.validMatrix(colPtr: IntArray, rowIdx: IntArray, entries: Int): Boolean {
    if (colPtr.size != n + 1 || colPtr[0] != 0 || colPtr.last() != entries || rowIdx.size != entries) return false
    for (column in 0 until n) {
        val start = colPtr[column]
        val end = colPtr[column + 1]
        if (end !in start..entries) return false
        var previous = -1
        for (position in start until end) {
            val row = rowIdx[position]
            if (row <= previous || row >= m) return false
            previous = row
        }
    }
    return true
}

@InternalKlauseApi
class LpIntegerAuthority(model: LpModel) {
    private val colPtr = model.csc.colPtr.copyOf()
    private val rowIdx = model.csc.rowIdx.copyOf()
    private val colVal = model.csc.colVal.copyOf()
    private val rhs = model.rhs.copyOf()
    private val cost = model.cost.copyOf()
    private val lower = model.lower.copyOf()
    private val hasLower = model.hasLower.copyOf()
    private val upper = model.upper.copyOf()
    private val hasUpper = model.hasUpper.copyOf()
    private val tag = model.tag.copyOf()
    private val rowGlobal = model.rowGlobal.copyOf()
    private val rowStrict = model.rowStrict.copyOf()
    private val rowPremises = Array(model.m) { model.rowPremises[it]?.snapshot() }

    val storageUnits: Long = colPtr.size.toLong() + rowIdx.size + colVal.size + rhs.size + cost.size +
        lower.size + hasLower.size + upper.size + hasUpper.size + tag.size + rowGlobal.size +
        rowStrict.size + rowPremises.size + model.colContinuous.size + 2L +
        rowPremises.sumOf { (it?.vars?.size ?: 0).toLong() * 3L + (it?.boolLits?.size ?: 0) }

    // Integer Lagrangian data remains valid after an integrality flag changes; deductions check their own lattice.
    fun matches(model: LpModel): Boolean =
        matchesIntegerMatrix(model) && matchesIntegerVectors(model) && matchesIntegerSources(model)

    private fun matchesIntegerMatrix(model: LpModel): Boolean = colPtr.contentEquals(model.csc.colPtr) &&
        rowIdx.contentEquals(model.csc.rowIdx) && colVal.contentEquals(model.csc.colVal)

    private fun matchesIntegerVectors(model: LpModel): Boolean =
        rhs.contentEquals(model.rhs) && cost.contentEquals(model.cost) &&
            lower.contentEquals(model.lower) && hasLower.contentEquals(model.hasLower) &&
            upper.contentEquals(model.upper) && hasUpper.contentEquals(model.hasUpper)

    private fun matchesIntegerSources(model: LpModel): Boolean =
        tag.contentEquals(model.tag) && rowGlobal.contentEquals(model.rowGlobal) &&
            rowStrict.contentEquals(model.rowStrict) &&
            rowPremises.size == model.rowPremises.size && rowPremises.indices.all { row ->
                val before = rowPremises[row]
                val after = model.rowPremises[row]
                if (before == null) after == null else after != null && before.matches(after)
            }
}

@InternalKlauseApi
inline fun LpModel.stateKeySize(visitPremise: () -> Unit = {}): Long {
    var size = n.toLong() * 16 + m.toLong() * 16 + csc.colVal.size.toLong() * 3
    doubleView?.let { size += it.colVal.size.toLong() * 3 }
    for (premises in rowPremises) {
        visitPremise()
        if (premises != null) size += premises.vars.size.toLong() * 3 + premises.boolLits.size
    }
    return size
}

// Immutable exact states use identity. A mutable model needs a snapshot of every authoritative field.
@InternalKlauseApi
class LpStateKey private constructor(model: LpModel) {
    private val n = model.n
    private val m = model.m
    private val integer = LpIntegerAuthority(model)
    private val constant = model.objConstant
    private val sense = model.sense
    private val continuous = model.colContinuous.copyOf()
    private val floating = model.doubleView?.let(::DoubleViewKey)

    fun matches(model: LpModel): Boolean = model.canCaptureKey() && sameModel(model)

    private fun sameModel(model: LpModel): Boolean = model.n == n && model.m == m &&
        constant == model.objConstant && sense == model.sense && continuous.contentEquals(model.colContinuous) &&
        integer.matches(model) && (floating?.matches(model.doubleView) ?: (model.doubleView == null))

    @InternalKlauseApi
    companion object {
        fun capture(model: LpModel, previous: LpStateKey? = null): LpStateKey? {
            if (!model.canCaptureKey()) return null
            return previous?.takeIf { it.sameModel(model) } ?: LpStateKey(model)
        }
    }
}

private class DoubleViewKey(view: LpDoubleView) {
    private val colPtr = view.colPtr.copyOf()
    private val rowIdx = view.rowIdx.copyOf()
    private val colVal = view.colVal.copyOf()
    private val rhs = view.rhs.copyOf()
    private val cost = view.cost.copyOf()
    private val lower = view.lower.copyOf()
    private val upper = view.upper.copyOf()
    private val hasLower = view.hasLower.copyOf()
    private val hasUpper = view.hasUpper.copyOf()
    private val constant = view.objConstant.toRawBits()
    private val inexact = view.inexactCoefficients
    private val shiftRows = view.shifts.value.rows.copyOf()
    private val shiftRhs = view.shifts.value.rhs.toList()
    private val upperColumns = view.shifts.value.columns.copyOf()
    private val upperShifts = view.shifts.value.upper.toList()
    private val lowerColumns = view.shifts.value.lowerColumns.copyOf()
    private val lowerShifts = view.shifts.value.lower.toList()

    fun matches(view: LpDoubleView?): Boolean = view != null &&
        colPtr.contentEquals(view.colPtr) && rowIdx.contentEquals(view.rowIdx) && colVal.sameBits(view.colVal) &&
        rhs.sameBits(view.rhs) && cost.sameBits(view.cost) &&
        lower.sameBits(view.lower) && upper.sameBits(view.upper) &&
        hasLower.contentEquals(view.hasLower) && hasUpper.contentEquals(view.hasUpper) &&
        constant == view.objConstant.toRawBits() && inexact == view.inexactCoefficients && sameShifts(view.shifts.value)

    private fun sameShifts(other: LpExactShifts): Boolean = shiftRows.contentEquals(other.rows) &&
        shiftRhs == other.rhs && upperColumns.contentEquals(other.columns) && upperShifts == other.upper &&
        lowerColumns.contentEquals(other.lowerColumns) && lowerShifts == other.lower

    private fun DoubleArray.sameBits(other: DoubleArray): Boolean =
        size == other.size && indices.all { this[it].toRawBits() == other[it].toRawBits() }
}
