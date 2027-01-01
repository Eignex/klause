package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi

internal fun LpModel.validForCapture(): Boolean {
    if (n < 0 || m < 0 || n.toLong() + m > Int.MAX_VALUE || rowPremises.size != m) return false
    if (!validMatrix(csc.colPtr, csc.rowIdx, csc.colVal.size) || rhs.size != m || flippedRhs.size != m ||
        cost.size != numVars || lower.size != numVars || hasLower.size != numVars ||
        upper.size != numVars || hasUpper.size != numVars || loShift.size != n || tag.size != n ||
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
        view.upper.size != numVars || view.hasUpper.size != numVars || view.loShift.size != n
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

private const val LP_EXACT_CAPTURE_VERSION: Int = 5

@InternalKlauseApi
object LpExactCapture {
    fun stateKey(state: LpExactState): ByteArray? = try {
        CaptureWriter(valueLimit = 4096, byteLimit = 64 * 1024).apply {
            bytes(EXACT_CAPTURE_MAGIC)
            int(LP_EXACT_CAPTURE_VERSION)
            exactState(state)
        }.toByteArray()
    } catch (_: CaptureBudgetExceeded) {
        null
    }
}

private val EXACT_CAPTURE_MAGIC: ByteArray = byteArrayOf(0x4b, 0x4c, 0x50, 0x45, 0x58, 0x41, 0x43, 0x54)
