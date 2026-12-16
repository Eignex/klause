package com.eignex.klause.simplex.basis

import com.eignex.koblas.KoblasEngine
import com.eignex.koblas.koblas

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

    fun transform(index: Int, row: ForrestTomlinRow, work: BasisWorkspace, actual: Double) {
        val entries = row.entries
        if (entries.count == 0) return
        var operandDigest = 1L
        for (k in entries.offset until entries.offset + entries.count) {
            val coordinate = entries.indices[k]
            operandDigest = 31 * (31 * (31 * operandDigest + coordinate) + entries.values[k].toRawBits()) +
                work.values[coordinate].toRawBits()
        }
        val scalar = KoblasEngine.scalar.dot(row.vector, work.dense)
        val before = work.values[row.pivot]
        ftSteps.append(" $index:${row.pivot}:${entries.count}:$operandDigest" +
            ":${before.toRawBits()}:${actual.toRawBits()}:${scalar.toRawBits()}")
        if (firstDotGap == null && (before - actual).toRawBits() != (before - scalar).toRawBits()) {
            firstDotGap = buildString {
                append("basic-ftran $pivot dot-gap $index ${row.pivot} ${work.size} ${before.toRawBits()}" +
                    " ${actual.toRawBits()} ${scalar.toRawBits()} ${koblas.name}")
                for (k in entries.offset until entries.offset + entries.count) {
                    val coordinate = entries.indices[k]
                    append(" $coordinate:${entries.values[k].toRawBits()}:${work.values[coordinate].toRawBits()}")
                }
            }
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
