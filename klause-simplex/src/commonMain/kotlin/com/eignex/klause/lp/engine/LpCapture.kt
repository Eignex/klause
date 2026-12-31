package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi

// A double view preserves the IEEE bits presented to the engine; it does not reconstruct source decimal or
// rational input.
@InternalKlauseApi
enum class LpNumericAuthority(val wireCode: Int) {
    LONG_EXACT(1),
    IEEE754_BITS_SOURCE_RATIONAL_ABSENT(2),
}

// The CSC is independent of the Long placeholder CSC because a real-only coefficient can be absent from the integer
// view; both keep ascending rows. Exact values of shifted entries that rounded travel with the bits, so a restored
// view certifies what its source did.
@InternalKlauseApi
class LpCapturedDoubleView(
    val colPtr: IntArray,
    val rowIdx: IntArray,
    val colValBits: LongArray,
    val rhsBits: LongArray,
    val costBits: LongArray,
    val upperBits: LongArray,
    val hasUpper: BooleanArray,
    val objConstantBits: Long,
    val loShiftBits: LongArray,
    val inexactCoefficients: Boolean = false,
    val shifts: Lazy<LpExactShifts> = lazyOf(LpExactShifts.NONE),
    val lowerBits: LongArray = LongArray(upperBits.size),
    val hasLower: BooleanArray = BooleanArray(upperBits.size) { true },
)

@InternalKlauseApi
class LpCapturedModel(
    val n: Int,
    val m: Int,
    val colPtr: IntArray,
    val rowIdx: IntArray,
    val colVal: LongArray,
    val rhs: LongArray,
    val cost: LongArray,
    val upper: LongArray,
    val hasUpper: BooleanArray,
    val loShift: LongArray,
    val objConstant: Long,
    val sense: Sense,
    val tag: IntArray,
    val rowGlobal: BooleanArray,
    val rowStrict: BooleanArray,
    val rowPremises: Array<LpRowPremises?>,
    val flippedRhs: LongArray,
    val colContinuous: BooleanArray,
    val numericAuthority: LpNumericAuthority,
    val doubleView: LpCapturedDoubleView?,
    val lower: LongArray = LongArray(upper.size),
    val hasLower: BooleanArray = BooleanArray(upper.size) { true },
) {
    val integerAuthorityUnits: Long = colPtr.size.toLong() + rowIdx.size + colVal.size + rhs.size + cost.size +
        lower.size + hasLower.size + upper.size + hasUpper.size + loShift.size + tag.size + rowGlobal.size +
        rowStrict.size + rowPremises.size + flippedRhs.size + colContinuous.size + 2L +
        rowPremises.sumOf { (it?.vars?.size ?: 0).toLong() * 3L + (it?.boolLits?.size ?: 0) }

    // Integer Lagrangian data remains valid after an integrality flag changes; deductions check their own lattice.
    fun matchesIntegerAuthority(model: LpModel): Boolean = numericAuthority == LpNumericAuthority.LONG_EXACT &&
        model.exactState == null && model.doubleView == null && n == model.n && m == model.m &&
        matchesIntegerMatrix(model) && matchesIntegerVectors(model) && matchesIntegerSources(model)

    private fun matchesIntegerMatrix(model: LpModel): Boolean = colPtr.contentEquals(model.csc.colPtr) &&
        rowIdx.contentEquals(model.csc.rowIdx) && colVal.contentEquals(model.csc.colVal)

    private fun matchesIntegerVectors(model: LpModel): Boolean =
        rhs.contentEquals(model.rhs) && cost.contentEquals(model.cost) &&
            lower.contentEquals(model.lower) && hasLower.contentEquals(model.hasLower) &&
            upper.contentEquals(model.upper) && hasUpper.contentEquals(model.hasUpper) &&
            loShift.contentEquals(model.loShift) && objConstant == model.objConstant && sense == model.sense &&
            flippedRhs.contentEquals(model.flippedRhs)

    private fun matchesIntegerSources(model: LpModel): Boolean =
        tag.contentEquals(model.tag) && rowGlobal.contentEquals(model.rowGlobal) &&
            rowStrict.contentEquals(model.rowStrict) &&
            rowPremises.size == model.rowPremises.size && rowPremises.indices.all { row ->
                val before = rowPremises[row]
                val after = model.rowPremises[row]
                if (before == null) after == null else after != null && before.matches(after)
            }

    fun toModel(): LpModel {
        validate()
        val dv = doubleView?.let {
            LpDoubleView(
                it.colPtr.copyOf(),
                it.rowIdx.copyOf(),
                it.colValBits.toDoubleArray(),
                it.rhsBits.toDoubleArray(),
                it.costBits.toDoubleArray(),
                it.upperBits.toDoubleArray(),
                it.hasUpper.copyOf(),
                Double.fromBits(it.objConstantBits),
                it.loShiftBits.toDoubleArray(),
                it.inexactCoefficients,
                it.shifts,
                lower = it.lowerBits.toDoubleArray(),
                hasLower = it.hasLower.copyOf(),
            )
        }
        return LpModel(
            n = n,
            m = m,
            csc = Csc(colPtr.copyOf(), rowIdx.copyOf(), colVal.copyOf()),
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
            rowPremises = Array(rowPremises.size) { rowPremises[it]?.snapshot() },
            flippedRhs = flippedRhs.copyOf(),
            colContinuous = colContinuous.copyOf(),
            doubleView = dv,
        )
    }

    fun validate() {
        require(n >= 0 && m >= 0) { "negative LP dimensions $n x $m" }
        require(colPtr.size == n + 1) { "column pointer count ${colPtr.size} != ${n + 1}" }
        require(colPtr.isNotEmpty() && colPtr[0] == 0) { "column pointers must start at zero" }
        require((0 until colPtr.lastIndex).all { colPtr[it] <= colPtr[it + 1] }) {
            "column pointers are not monotone"
        }
        val nnz = colPtr.last()
        require(nnz >= 0 && rowIdx.size == nnz && colVal.size == nnz) { "sparse array lengths disagree" }
        require(rowIdx.all { it in 0 until m }) { "sparse row index outside 0 until $m" }
        requireStrictlyAscendingRows(colPtr, rowIdx, "Long")
        val numVars = checkedNumVars()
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
        require((doubleView == null) == (numericAuthority == LpNumericAuthority.LONG_EXACT)) {
            "numeric authority does not match the double view"
        }
        require(doubleView != null || colContinuous.none { it }) {
            "continuous column flags require an authoritative double view"
        }
        require(doubleView != null || rowStrict.none { it }) { "strict rows require an authoritative double view" }
        doubleView?.validate(n, m, numVars)
    }

    private fun checkedNumVars(): Int {
        val count = n.toLong() + m.toLong()
        require(count <= Int.MAX_VALUE) { "LP variable count overflows Int" }
        return count.toInt()
    }

    @InternalKlauseApi
    companion object {
        fun captureOrNull(model: LpModel): LpCapturedModel? {
            if (model.rowPremises.size != model.m) return null
            return try {
                snapshot(model).also { it.validate() }
            } catch (_: IllegalArgumentException) {
                null
            }
        }

        // Integer coefficients admit a Lagrangian over continuous columns without a replayable Long lattice.
        fun snapshotIntegerAuthority(model: LpModel): LpCapturedModel {
            require(model.doubleView == null)
            return snapshot(model)
        }

        private fun snapshot(model: LpModel): LpCapturedModel {
            require(model.exactState == null) { "exact working state requires exact capture" }
            val dv = model.doubleView?.let {
                LpCapturedDoubleView(
                    it.colPtr.copyOf(),
                    it.rowIdx.copyOf(),
                    it.colVal.toRawBitsArray(),
                    it.rhs.toRawBitsArray(),
                    it.cost.toRawBitsArray(),
                    it.upper.toRawBitsArray(),
                    it.hasUpper.copyOf(),
                    it.objConstant.toRawBits(),
                    it.loShift.toRawBitsArray(),
                    it.inexactCoefficients,
                    it.shifts,
                    it.lower.toRawBitsArray(),
                    it.hasLower.copyOf(),
                )
            }
            val authority = if (dv == null) {
                LpNumericAuthority.LONG_EXACT
            } else {
                LpNumericAuthority.IEEE754_BITS_SOURCE_RATIONAL_ABSENT
            }
            return LpCapturedModel(
                model.n,
                model.m,
                model.csc.colPtr.copyOf(),
                model.csc.rowIdx.copyOf(),
                model.csc.colVal.copyOf(),
                model.rhs.copyOf(),
                model.cost.copyOf(),
                model.upper.copyOf(),
                model.hasUpper.copyOf(),
                model.loShift.copyOf(),
                model.objConstant,
                model.sense,
                model.tag.copyOf(),
                model.rowGlobal.copyOf(),
                model.rowStrict.copyOf(),
                Array(model.m) { model.rowPremises[it]?.snapshot() },
                model.flippedRhs.copyOf(),
                model.colContinuous.copyOf(),
                authority,
                dv,
                model.lower.copyOf(),
                model.hasLower.copyOf(),
            )
        }
    }
}

private fun LpCapturedDoubleView.validate(n: Int, m: Int, numVars: Int) {
    require(colPtr.size == n + 1 && colPtr.isNotEmpty() && colPtr[0] == 0) {
        "double column pointers do not describe $n columns"
    }
    require((0 until colPtr.lastIndex).all { colPtr[it] <= colPtr[it + 1] }) {
        "double column pointers are not monotone"
    }
    require(colPtr.last() >= 0 && rowIdx.size == colPtr.last() && colValBits.size == rowIdx.size) {
        "double sparse arrays disagree"
    }
    require(rowIdx.all { it in 0 until m }) { "double sparse row index outside 0 until $m" }
    requireStrictlyAscendingRows(colPtr, rowIdx, "double")
    require(rhsBits.size == m) { "double right-hand side length differs from $m" }
    require(
        costBits.size == numVars && lowerBits.size == numVars && hasLower.size == numVars &&
            upperBits.size == numVars && hasUpper.size == numVars,
    ) {
        "double column data length differs from $numVars"
    }
    require(loShiftBits.size == n) { "double shift length differs from $n" }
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

private fun requireStrictlyAscendingRows(colPtr: IntArray, rowIdx: IntArray, label: String) {
    for (column in 0 until colPtr.lastIndex) {
        for (position in colPtr[column] + 1 until colPtr[column + 1]) {
            require(rowIdx[position - 1] < rowIdx[position]) {
                "$label CSC row indices are not strictly ascending in column $column"
            }
        }
    }
}

private fun DoubleArray.toRawBitsArray(): LongArray = LongArray(size) { this[it].toRawBits() }
private fun LongArray.toDoubleArray(): DoubleArray = DoubleArray(size) { Double.fromBits(this[it]) }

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
