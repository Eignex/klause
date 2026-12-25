package com.eignex.klause.formats.mps

import com.eignex.klause.formats.SourceNumber
import com.eignex.klause.formats.SourceNumberInterrupted
import com.eignex.klause.formats.sourceNumberCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.times

internal data class MpsQuadraticTerm(val first: String, val second: String, val coefficient: BigFraction)

internal data class MpsRawQuadraticEntry(val first: String, val second: String, val coefficient: SourceNumber)

internal data class MpsQuadraticSections(
    val objective: List<MpsQuadraticTerm>,
    val rows: Map<String, List<MpsQuadraticTerm>>,
)

internal enum class MpsMatrixKind { TRIANGULAR_OBJECTIVE, SYMMETRIC_OBJECTIVE, CONSTRAINT }

internal data class MpsRawMatrix(
    val kind: MpsMatrixKind,
    val label: String,
    val entries: List<MpsRawQuadraticEntry>,
)

internal sealed interface MpsQuadraticResolution {
    data object Cancelled : MpsQuadraticResolution
    data object Empty : MpsQuadraticResolution
    data class Resolved(val sections: MpsQuadraticSections) : MpsQuadraticResolution
}

internal data class MpsRawQuadratics(
    val exact: Boolean,
    val objectives: List<MpsRawMatrix>,
    val rows: List<MpsRawMatrix>,
) {
    fun resolve(cancellation: ExecutionControl): MpsQuadraticResolution = try {
        resolveUnchecked(cancellation)
    } catch (_: SourceNumberInterrupted) {
        MpsQuadraticResolution.Cancelled
    }

    private fun resolveUnchecked(cancellation: ExecutionControl): MpsQuadraticResolution {
        if (cancellation()) return MpsQuadraticResolution.Cancelled
        val objective = resolveObjectiveTerms(cancellation) ?: return MpsQuadraticResolution.Cancelled
        val resolvedRows = LinkedHashMap<String, List<MpsQuadraticTerm>>(rows.size)
        for (raw in rows) {
            if (cancellation.stoppedAfter()) return MpsQuadraticResolution.Cancelled
            val matrix = coalesceMatrix(raw, cancellation) ?: return MpsQuadraticResolution.Cancelled
            val terms = buildTerms(matrix, cancellation) ?: return MpsQuadraticResolution.Cancelled
            if (terms.isNotEmpty()) resolvedRows[raw.label] = terms
        }
        if (cancellation()) return MpsQuadraticResolution.Cancelled
        return if (objective.isEmpty() && resolvedRows.isEmpty()) {
            MpsQuadraticResolution.Empty
        } else {
            MpsQuadraticResolution.Resolved(MpsQuadraticSections(objective, resolvedRows))
        }
    }

    private fun resolveObjectiveTerms(cancellation: ExecutionControl): List<MpsQuadraticTerm>? {
        if (objectives.isEmpty()) return emptyList()
        if (objectives.size == 1) {
            val matrix = coalesceMatrix(objectives[0], cancellation) ?: return null
            return buildTerms(matrix, cancellation)
        }
        val combined = CoalescedMatrix(MpsMatrixKind.SYMMETRIC_OBJECTIVE, "objective")
        for (raw in objectives) {
            val matrix = coalesceMatrix(raw, cancellation) ?: return null
            for ((pair, value) in matrix.coefficients) {
                if (cancellation.stoppedAfter()) return null
                val (first, second) = pair
                if (first != second) {
                    val reverse = second to first
                    checkMirror(matrix, pair, value, matrix.coefficients[reverse], compareProjected = !exact)
                    if (matrix.kind == MpsMatrixKind.TRIANGULAR_OBJECTIVE) combined.add(reverse, value)
                }
                combined.add(pair, value)
            }
        }
        return buildTerms(combined, cancellation)
    }

    private fun coalesceMatrix(raw: MpsRawMatrix, cancellation: ExecutionControl): CoalescedMatrix? {
        val matrix = CoalescedMatrix(raw.kind, raw.label)
        val checkpoint = cancellation.sourceNumberCheckpoint()
        for (entry in raw.entries) {
            if (cancellation.stoppedAfter()) return null
            matrix.add(entry.first to entry.second, entry.coefficient.toFraction(checkpoint))
        }
        return matrix
    }

    private fun buildTerms(matrix: CoalescedMatrix, cancellation: ExecutionControl): List<MpsQuadraticTerm>? {
        val entries: Map<Pair<String, String>, BigFraction> = if (exact) {
            matrix.coefficients
        } else {
            val projected = LinkedHashMap<Pair<String, String>, BigFraction>(matrix.coefficients.size)
            for ((pair, value) in matrix.coefficients) {
                if (cancellation.stoppedAfter()) return null
                projected[pair] = BigFraction.ofDouble(value.toDouble())
                    ?: mpsError(
                        "quadratic coefficient for '${pair.first}', '${pair.second}' exceeds the numerical range",
                    )
            }
            projected
        }
        val terms = ArrayList<MpsQuadraticTerm>(entries.size)
        val seen = HashSet<Pair<String, String>>(entries.size)
        for ((pair, value) in entries) {
            if (cancellation.stoppedAfter()) return null
            val (first, second) = pair
            val canonical = if (first < second) pair else second to first
            if (!seen.add(canonical)) continue
            val coefficient = if (first == second) {
                if (matrix.kind == MpsMatrixKind.CONSTRAINT) value else value * HALF
            } else {
                checkMirror(matrix, pair, value, entries[second to first])
                if (matrix.kind == MpsMatrixKind.CONSTRAINT) value + value else value
            }
            if (coefficient.signum() != 0) terms += MpsQuadraticTerm(canonical.first, canonical.second, coefficient)
        }
        return terms
    }

    private fun checkMirror(
        matrix: CoalescedMatrix,
        pair: Pair<String, String>,
        value: BigFraction,
        mirror: BigFraction?,
        compareProjected: Boolean = false,
    ) {
        val (first, second) = pair
        if (matrix.kind == MpsMatrixKind.TRIANGULAR_OBJECTIVE) {
            if (mirror != null) mpsError("QUADOBJ has both orientations for '$first', '$second'")
            return
        }
        val opposite = mirror ?: BigFraction.ZERO
        if (value == opposite) return
        if (compareProjected) {
            val projected = value.toDouble()
            if (projected.isFinite() && projected == opposite.toDouble()) return
        }
        mpsError("quadratic matrix for '${matrix.label}' is not symmetric at '$first', '$second'")
    }

    private class CoalescedMatrix(val kind: MpsMatrixKind, val label: String) {
        val coefficients = LinkedHashMap<Pair<String, String>, BigFraction>()

        fun add(pair: Pair<String, String>, value: BigFraction) {
            coefficients[pair] = (coefficients[pair] ?: BigFraction.ZERO) + value
        }
    }
}

internal class MpsQuadraticReader(private val exact: Boolean) {
    private val objectives = LinkedHashMap<MpsMatrixKind, RawBuilder>()
    private val rows = LinkedHashMap<String, RawBuilder>()
    private var current: RawBuilder? = null

    fun start(kind: MpsMatrixKind, row: String?) {
        val matrix = RawBuilder(kind, row ?: "objective")
        if (row == null) {
            if (objectives.put(kind, matrix) != null) mpsError("repeated quadratic objective section")
        } else {
            if (rows.put(row, matrix) != null) mpsError("more than one QCMATRIX for '$row'")
        }
        current = matrix
    }

    fun read(fields: List<String>, columnExists: (String) -> Boolean, number: (String) -> SourceNumber) {
        if (fields.size != 3) mpsError("a quadratic matrix entry requires two columns and a coefficient")
        val (first, second, text) = fields
        if (!columnExists(first)) mpsError("quadratic matrix references unknown column '$first'")
        if (!columnExists(second)) mpsError("quadratic matrix references unknown column '$second'")
        checkNotNull(current).entries.add(MpsRawQuadraticEntry(first, second, number(text)))
    }

    fun capture(): MpsRawQuadratics? {
        val rawObjectives = objectives.values.mapNotNull { it.buildOrNull() }
        val rawRows = rows.values.mapNotNull { it.buildOrNull() }
        return if (rawObjectives.isEmpty() && rawRows.isEmpty()) null
        else MpsRawQuadratics(exact, rawObjectives, rawRows)
    }

    private class RawBuilder(val kind: MpsMatrixKind, val label: String) {
        val entries = ArrayList<MpsRawQuadraticEntry>()

        fun buildOrNull(): MpsRawMatrix? = if (entries.isEmpty()) null else MpsRawMatrix(kind, label, entries.toList())
    }
}

private val HALF = BigFraction.ofLong(2L).reciprocal()
