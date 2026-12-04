package com.eignex.klause.meta.alns

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.Assumptions
import com.eignex.util.numbers.subExactOrNull

internal class DiffnSpanEqualities {
    private val equalities = HashMap<Int, MutableList<Linear>>()

    fun add(row: Linear) {
        if (row.op != LinearOp.EQ || row.boolVars.isNotEmpty() || row.integerConstants == null) return
        equalities.getOrPut(row.vars.size) { ArrayList() }.add(row)
    }

    // Presolve can fold an extent link into two larger equalities. Normalize the size row to -size and
    // the endpoint row to origin - end. Matching every other term makes their difference an exact link.
    suspend fun SequenceScope<Assumptions?>.findEnd(origin: Int, size: Int, origins: Set<Int>): Int? {
        for ((arity, rows) in equalities) {
            yield(null)
            val candidates = equalities[arity + 1] ?: continue
            for (row in rows) {
                val sizeSign = coefficient(row, size) ?: continue
                if (sizeSign != -1L && sizeSign != 1L) continue
                val terms = HashMap<Int, Long>()
                val constants = checkNotNull(row.integerConstants)
                for ((i, variable) in row.vars.withIndex()) {
                    yield(null)
                    if (variable == size) continue
                    terms[variable] = constants.coefficients.at(i)
                }
                if (origin in terms) continue
                for (other in candidates) {
                    val originSign = coefficient(other, origin) ?: continue
                    if (originSign != -1L && originSign != 1L) continue
                    val bound = checkNotNull(other.integerConstants).bound
                    val widthBound = signed(constants.bound, -sizeSign) ?: continue
                    val endBound = signed(bound, originSign) ?: continue
                    if (subExactOrNull(endBound, widthBound) == null) continue
                    val end = matchingEnd(other, origin, size, origins, terms, originSign, -sizeSign)
                    if (end != null) return end
                }
            }
        }
        return null
    }

    private suspend fun SequenceScope<Assumptions?>.coefficient(row: Linear, variable: Int): Long? {
        val coefficients = checkNotNull(row.integerConstants).coefficients
        for ((i, column) in row.vars.withIndex()) {
            yield(null)
            if (column == variable) return coefficients.at(i)
        }
        return null
    }

    private suspend fun SequenceScope<Assumptions?>.matchingEnd(
        row: Linear,
        origin: Int,
        size: Int,
        origins: Set<Int>,
        terms: Map<Int, Long>,
        originSign: Long,
        widthSign: Long,
    ): Int? {
        val coefficients = checkNotNull(row.integerConstants).coefficients
        var end: Int? = null
        for ((i, variable) in row.vars.withIndex()) {
            yield(null)
            if (variable == origin) continue
            val coefficient = coefficients.at(i)
            val common = terms[variable]
            if (common != null) {
                if (signed(common, originSign * widthSign) != coefficient) return null
            } else {
                if (end != null || coefficient != -originSign || variable == size || variable in origins) return null
                end = variable
            }
        }
        return end
    }

    private fun signed(value: Long, sign: Long): Long? = if (sign > 0) value else subExactOrNull(0L, value)
}
