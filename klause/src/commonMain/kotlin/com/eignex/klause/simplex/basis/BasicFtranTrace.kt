package com.eignex.klause.simplex.basis

import com.eignex.koblas.KoblasEngine
import com.eignex.koblas.koblas

internal enum class DiagnosticTransformDot {
    DEFAULT,
    FIRST_GAP,
    SCALAR,
}

internal class BasicFtranTrace(private val pivot: Int, private val emit: (String) -> Unit) {
    private val rhsSteps = StringBuilder()
    private val ftSteps = StringBuilder()
    private var firstDotGap: String? = null

    fun snapshot(stage: String, values: DoubleArray) {
        emit("basic-ftran $pivot $stage ${values.fingerprint()}" +
            " ${values[23].toRawBits()} ${values[68].toRawBits()}")
    }

    fun rhsStep(column: Int, alpha: Double, values: DoubleArray) {
        rhsSteps.append(" $column:${alpha.toRawBits()}:${values.fingerprint()}")
    }

    fun publishRhs() {
        emit("basic-ftran $pivot rhs-steps$rhsSteps")
    }

    fun matrix(stage: String, matrix: BasisTriangularMatrix) {
        var digest = 1L
        for (i in matrix.order) digest = 31 * digest + i
        for (slice in matrix.columns) {
            digest = 31 * digest + slice.count
            for (index in slice.offset until slice.offset + slice.count) {
                digest = 31 * (31 * digest + slice.indices[index]) + slice.values[index].toRawBits()
            }
        }
        emit("basic-ftran $pivot $stage $digest")
    }

    fun transform(index: Int, row: ForrestTomlinRow, work: BasisWorkspace, actual: Double, useScalar: Boolean): Double {
        val entries = row.entries
        if (entries.count == 0) return actual
        var operandDigest = 1L
        for (k in entries.offset until entries.offset + entries.count) {
            val coordinate = entries.indices[k]
            operandDigest = 31 * (31 * (31 * operandDigest + coordinate) + entries.values[k].toRawBits()) +
                work.values[coordinate].toRawBits()
        }
        val scalar = KoblasEngine.scalar.dot(row.vector, work.dense)
        val used = if (useScalar) scalar else actual
        val before = work.values[row.pivot]
        ftSteps.append(" $index:${row.pivot}:${entries.count}:$operandDigest" +
            ":${before.toRawBits()}:${actual.toRawBits()}:${scalar.toRawBits()}:${used.toRawBits()}")
        if ((pivot == 68 || pivot == 72) && (index == 31 || index == 33 || index == 36)) {
            emit(dotReceipt("target-dot", index, row, work, before, actual, scalar, used))
        }
        if (firstDotGap == null && (before - actual).toRawBits() != (before - scalar).toRawBits()) {
            firstDotGap = dotReceipt("dot-gap", index, row, work, before, actual, scalar, used)
        }
        return used
    }

    private fun dotReceipt(
        label: String,
        index: Int,
        row: ForrestTomlinRow,
        work: BasisWorkspace,
        before: Double,
        actual: Double,
        scalar: Double,
        used: Double,
    ): String = buildString {
        append("basic-ftran $pivot $label $index ${row.pivot} ${work.size} ${before.toRawBits()}" +
            " ${actual.toRawBits()} ${scalar.toRawBits()} ${used.toRawBits()} ${koblas.name}")
        val entries = row.entries
        for (k in entries.offset until entries.offset + entries.count) {
            val coordinate = entries.indices[k]
            append(" $coordinate:${entries.values[k].toRawBits()}:${work.values[coordinate].toRawBits()}")
        }
    }

    fun publishTransforms() {
        emit("basic-ftran $pivot ft-steps$ftSteps")
        firstDotGap?.let(emit)
    }

    private fun DoubleArray.fingerprint(): Long {
        var digest = 1L
        for (value in this) digest = 31 * digest + value.toRawBits()
        return digest
    }
}
