package com.eignex.klause.lp.relaxation

import com.eignex.klause.lp.engine.ExactLpRowTerms

// `sum(coefficients * variables) <= rhs` at every solution of the source. The variables are source ids, so a row
// separated in one relaxation holds in any later one, whatever its column layout.
internal class LpGlobalRow private constructor(
    private val kinds: Array<Kind>,
    private val variables: IntArray,
    val coefficients: DoubleArray,
    val rhs: Double,
) {
    private enum class Kind { INTEGER, BOOLEAN, REAL }

    fun columns(integer: (Int) -> Int, boolean: (Int) -> Int, real: (Int) -> Int): IntArray =
        IntArray(variables.size) { term ->
            when (kinds[term]) {
                Kind.INTEGER -> integer(variables[term])
                Kind.BOOLEAN -> boolean(variables[term])
                Kind.REAL -> real(variables[term])
            }
        }

    companion object {
        // Null when a term's column stands for no source variable.
        fun of(terms: ExactLpRowTerms, rhs: Double, relaxation: LpRelaxation): LpGlobalRow? {
            val variables = IntArray(terms.size)
            val kinds = Array(terms.size) { term ->
                val column = terms.columnAt(term)
                val realId = relaxation.colRealId[column]
                val variable = relaxation.colVarId[column]
                when {
                    realId >= 0 && relaxation.colRealSign[column] == 1 -> Kind.REAL.also { variables[term] = realId }
                    realId >= 0 || variable < 0 -> return null
                    relaxation.colIsBool[column] -> Kind.BOOLEAN.also { variables[term] = variable }
                    else -> Kind.INTEGER.also { variables[term] = variable }
                }
            }
            return LpGlobalRow(kinds, variables, DoubleArray(terms.size) { terms.coefficientAt(it).approximation }, rhs)
        }
    }
}
