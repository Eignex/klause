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
        val matrix = checkNotNull(current)
        val pair = first to second
        val value = number(text)
        matrix.coefficients[pair] = (matrix.coefficients[pair] ?: BigFraction.ZERO) + value
    }

    fun finish(): MpsQuadraticSections? {
        val objective = objectiveTerms()
        val rows = rows.mapValues { (_, matrix) -> terms(matrix) }.filterValues { it.isNotEmpty() }
        return if (objective.isEmpty() && rows.isEmpty()) null else MpsQuadraticSections(objective, rows)
    }

    private fun objectiveTerms(): List<MpsQuadraticTerm> {
        if (objectives.size <= 1) return objectives.values.singleOrNull()?.let(::terms).orEmpty()
        val coefficients = LinkedHashMap<Pair<String, String>, BigFraction>()
        for (matrix in objectives.values) {
            for (term in terms(matrix)) {
                val pair = term.first to term.second
                coefficients[pair] = (coefficients[pair] ?: BigFraction.ZERO) + term.coefficient
            }
        }
        return coefficients.mapNotNull { (pair, coefficient) ->
            if (coefficient.signum() == 0) return@mapNotNull null
            val (first, second) = pair
            if (!exact && !coefficient.toDouble().isFinite()) {
                mpsError("quadratic coefficient for '$first', '$second' exceeds the numerical range")
            }
            MpsQuadraticTerm(first, second, coefficient)
        }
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
