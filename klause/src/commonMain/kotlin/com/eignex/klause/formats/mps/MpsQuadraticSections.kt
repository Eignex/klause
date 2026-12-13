package com.eignex.klause.formats.mps

import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.times

internal data class MpsQuadraticTerm(val first: String, val second: String, val coefficient: BigFraction)

internal data class MpsQuadraticSections(
    val objective: List<MpsQuadraticTerm>,
    val rows: Map<String, List<MpsQuadraticTerm>>,
)

internal enum class MpsMatrixKind { TRIANGULAR_OBJECTIVE, SYMMETRIC_OBJECTIVE, CONSTRAINT }

internal class MpsQuadraticReader(private val exact: Boolean) {
    private val objectives = LinkedHashMap<MpsMatrixKind, Matrix>()
    private val rows = LinkedHashMap<String, Matrix>()
    private var current: Matrix? = null

    fun start(kind: MpsMatrixKind, row: String?) {
        val matrix = Matrix(kind, row ?: "objective")
        if (row == null) {
            if (objectives.put(kind, matrix) != null) mpsError("repeated quadratic objective section")
        } else {
            if (rows.put(row, matrix) != null) mpsError("more than one QCMATRIX for '$row'")
        }
        current = matrix
    }

    fun read(fields: List<String>, columnExists: (String) -> Boolean, number: (String) -> BigFraction) {
        if (fields.size != 3) mpsError("a quadratic matrix entry requires two columns and a coefficient")
        val (first, second, text) = fields
        if (!columnExists(first)) mpsError("quadratic matrix references unknown column '$first'")
        if (!columnExists(second)) mpsError("quadratic matrix references unknown column '$second'")
        checkNotNull(current).add(first to second, number(text))
    }

    fun finish(): MpsQuadraticSections? {
        val objective = objectiveTerms()
        val rows = rows.mapValues { (_, matrix) -> terms(matrix) }.filterValues { it.isNotEmpty() }
        return if (objective.isEmpty() && rows.isEmpty()) null else MpsQuadraticSections(objective, rows)
    }

    private fun objectiveTerms(): List<MpsQuadraticTerm> {
        if (objectives.size <= 1) return objectives.values.singleOrNull()?.let(::terms).orEmpty()
        val combined = Matrix(MpsMatrixKind.SYMMETRIC_OBJECTIVE, "objective")
        for (matrix in objectives.values) {
            for ((pair, value) in matrix.coefficients) {
                val (first, second) = pair
                if (first != second) {
                    val reverse = second to first
                    checkMirror(matrix, pair, value, matrix.coefficients[reverse], compareProjected = !exact)
                    if (matrix.kind == MpsMatrixKind.TRIANGULAR_OBJECTIVE) combined.add(reverse, value)
                }
                combined.add(pair, value)
            }
        }
        return terms(combined)
    }

    private fun terms(matrix: Matrix): List<MpsQuadraticTerm> {
        val entries = if (exact) matrix.coefficients else matrix.coefficients.mapValues { (pair, value) ->
            BigFraction.ofDouble(value.toDouble())
                ?: mpsError("quadratic coefficient for '${pair.first}', '${pair.second}' exceeds the numerical range")
        }
        val terms = ArrayList<MpsQuadraticTerm>()
        val seen = HashSet<Pair<String, String>>()
        for ((pair, value) in entries) {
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
        matrix: Matrix,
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

    private class Matrix(val kind: MpsMatrixKind, val label: String) {
        val coefficients = LinkedHashMap<Pair<String, String>, BigFraction>()

        fun add(pair: Pair<String, String>, value: BigFraction) {
            coefficients[pair] = (coefficients[pair] ?: BigFraction.ZERO) + value
        }
    }
}

private val HALF = BigFraction.ofLong(2L).reciprocal()
