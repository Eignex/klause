package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
fun LpModel.captureOrNull(): LpModel? {
    if (rowPremises.size != m) return null
    return try {
        snapshot().also { it.validateCapture() }
    } catch (_: IllegalArgumentException) {
        null
    }
}

// Integer coefficients admit a Lagrangian over continuous columns without a replayable Long lattice.
@InternalKlauseApi
fun LpModel.snapshotIntegerAuthority(): LpModel {
    require(doubleView == null)
    return snapshot()
}

// Keep the two sparse matrices independent. Real-only entries can be absent from the integer matrix.
// Rounded shifts retain the same exact values for certification.
private fun LpModel.snapshot(): LpModel {
    require(exactState == null) { "exact working state requires exact capture" }
    val dv = doubleView?.let {
        LpDoubleView(
            it.colPtr.copyOf(),
            it.rowIdx.copyOf(),
            it.colVal.copyOf(),
            it.rhs.copyOf(),
            it.cost.copyOf(),
            it.upper.copyOf(),
            it.hasUpper.copyOf(),
            it.objConstant,
            it.loShift.copyOf(),
            it.inexactCoefficients,
            it.shifts,
            lower = it.lower.copyOf(),
            hasLower = it.hasLower.copyOf(),
        )
    }
    return LpModel(
        n = n,
        m = m,
        csc = Csc(csc.colPtr.copyOf(), csc.rowIdx.copyOf(), csc.colVal.copyOf()),
        rhs = rhs.copyOf(),
        cost = cost.copyOf(),
        upper = upper.copyOf(),
        hasUpper = hasUpper.copyOf(),
        loShift = loShift.copyOf(),
        objConstant = objConstant,
        sense = sense,
        tag = tag.copyOf(),
        lower = lower.copyOf(),
        hasLower = hasLower.copyOf(),
        rowGlobal = rowGlobal.copyOf(),
        rowStrict = rowStrict.copyOf(),
        rowPremises = Array(m) { rowPremises[it]?.snapshot() },
        flippedRhs = flippedRhs.copyOf(),
        colContinuous = colContinuous.copyOf(),
        doubleView = dv,
    )
}

private fun LpModel.validateCapture() {
    require(n >= 0 && m >= 0) { "negative LP dimensions $n x $m" }
    require(n.toLong() + m <= Int.MAX_VALUE) { "LP variable count overflows Int" }
    validateMatrix(n, m, csc.colPtr, csc.rowIdx, csc.colVal.size, "Long")
    require(rhs.size == m && flippedRhs.size == m) { "right-hand side length differs from $m" }
    require(
        cost.size == numVars && lower.size == numVars && hasLower.size == numVars &&
            upper.size == numVars && hasUpper.size == numVars,
    ) {
        "column data length differs from $numVars"
    }
    require(loShift.size == n && tag.size == n) { "structural column metadata length differs from $n" }
    require(rowGlobal.size == m && rowStrict.size == m && rowPremises.size == m) {
        "row metadata length differs from $m"
    }
    require(colContinuous.size == n) {
        "source metadata length differs from $n"
    }
    rowPremises.forEachIndexed { row, premise ->
        if (premise != null) {
            require(premise.vars.size == premise.isUpper.size && premise.vars.size == premise.thresholds.size) {
                "row $row premise arrays disagree"
            }
            require(premise.vars.all { it >= 0 }) { "row $row has a negative source variable" }
        }
    }
    require(doubleView != null || colContinuous.none { it }) {
        "continuous column flags require an authoritative double view"
    }
    require(doubleView != null || rowStrict.none { it }) { "strict rows require an authoritative double view" }
    doubleView?.validate(n, m, numVars)
}

private fun LpDoubleView.validate(n: Int, m: Int, numVars: Int) {
    validateMatrix(n, m, colPtr, rowIdx, colVal.size, "double")
    require(rhs.size == m) { "double right-hand side length differs from $m" }
    require(
        cost.size == numVars && lower.size == numVars && hasLower.size == numVars &&
            upper.size == numVars && hasUpper.size == numVars,
    ) {
        "double column data length differs from $numVars"
    }
    require(loShift.size == n) { "double shift length differs from $n" }
    if (shifts.isInitialized()) {
        val exact = shifts.value
        require(
            exact.rows.all { it in 0 until m } &&
                exact.columns.all { it in 0 until numVars } &&
                exact.lowerColumns.all { it in 0 until numVars },
        ) {
            "exact shift index outside the model"
        }
    }
}

private fun validateMatrix(n: Int, m: Int, colPtr: IntArray, rowIdx: IntArray, values: Int, label: String) {
    require(colPtr.size == n + 1 && colPtr.isNotEmpty() && colPtr[0] == 0) {
        "$label column pointers do not describe $n columns"
    }
    require((0 until colPtr.lastIndex).all { colPtr[it] <= colPtr[it + 1] }) {
        "$label column pointers are not monotone"
    }
    require(colPtr.last() == rowIdx.size && values == rowIdx.size) { "$label sparse arrays disagree" }
    require(rowIdx.all { it in 0 until m }) { "$label sparse row index outside 0 until $m" }
    for (column in 0 until colPtr.lastIndex) {
        for (position in colPtr[column] + 1 until colPtr[column + 1]) {
            require(rowIdx[position - 1] < rowIdx[position]) {
                "$label CSC row indices are not strictly ascending in column $column"
            }
        }
    }
}

private const val LP_EXACT_CAPTURE_VERSION: Int = 5

@InternalKlauseApi
object LpExactCapture {
    fun stateKey(state: LpExactState): ByteArray? = try {
        CaptureWriter(valueLimit = 4096, byteLimit = 64 * 1024).apply {
            bytes(EXACT_CAPTURE_MAGIC)
            int(LP_EXACT_CAPTURE_VERSION)
            exactState(state)
            exactModel(state.model)
        }.toByteArray()
    } catch (_: CaptureBudgetExceeded) {
        null
    }
}

private val EXACT_CAPTURE_MAGIC: ByteArray = byteArrayOf(0x4b, 0x4c, 0x50, 0x45, 0x58, 0x41, 0x43, 0x54)
