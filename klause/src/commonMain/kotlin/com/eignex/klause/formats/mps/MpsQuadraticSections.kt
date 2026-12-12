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
    private var objective: Matrix? = null
    private val rows = LinkedHashMap<String, Matrix>()
    private var current: Matrix? = null

    fun start(kind: MpsMatrixKind, row: String?) {
        val matrix = Matrix(kind, row ?: "objective")
        if (row == null) {
            if (objective != null) mpsError("more than one quadratic objective matrix")
            objective = matrix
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
        val matrix = checkNotNull(current)
        val pair = first to second
        val value = number(text)
        matrix.coefficients[pair] = (matrix.coefficients[pair] ?: BigFraction.ZERO) + value
    }

    fun finish(): MpsQuadraticSections? {
        val objective = objective?.let(::terms).orEmpty()
        val rows = rows.mapValues { (_, matrix) -> terms(matrix) }.filterValues { it.isNotEmpty() }
        return if (objective.isEmpty() && rows.isEmpty()) null else MpsQuadraticSections(objective, rows)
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
                val mirror = entries[second to first]
                when (matrix.kind) {
                    MpsMatrixKind.TRIANGULAR_OBJECTIVE -> {
                        if (mirror != null) mpsError("QUADOBJ has both orientations for '$first', '$second'")
                        value
                    }

                    MpsMatrixKind.SYMMETRIC_OBJECTIVE, MpsMatrixKind.CONSTRAINT -> {
                        if ((mirror ?: BigFraction.ZERO) != value) {
                            mpsError("quadratic matrix for '${matrix.label}' is not symmetric at '$first', '$second'")
                        }
                        if (matrix.kind == MpsMatrixKind.CONSTRAINT) value + value else value
                    }
                }
            }
            if (coefficient.signum() != 0) terms += MpsQuadraticTerm(canonical.first, canonical.second, coefficient)
        }
        return terms
    }

    private class Matrix(val kind: MpsMatrixKind, val label: String) {
        val coefficients = LinkedHashMap<Pair<String, String>, BigFraction>()
    }
}

private val HALF = BigFraction.ofLong(2L).reciprocal()
