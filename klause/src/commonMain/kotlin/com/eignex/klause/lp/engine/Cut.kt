package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BigFraction

// A valid inequality over structural LP columns: it never removes an integer-feasible point. [global] cuts hold for
// every solution of the problem, not only inside the separating node's box; cuts derived from tightened domains or
// the tableau are local. The flag feeds [LpModel.rowGlobal], which gates learning certificates over the cut model,
// so `false` is the sound default.
internal class Cut(
    cols: IntArray,
    coeffs: LongArray,
    val rel: Relation,
    val rhs: Long,
    global: Boolean = false,
    val provenance: CutProvenance? = null,
    val tableau: TableauCutProvenance? = null,
    val family: CutFamily = provenance?.family ?: CutFamily.UNSPECIFIED,
) {
    val cols: IntArray = cols.copyOf()
    val coeffs: LongArray = coeffs.copyOf()
    val global: Boolean = global && tableau == null && (provenance?.global != false)

    init {
        require(cols.size == coeffs.size)
        require(provenance == null || tableau == null)
    }

    // Both repeated coefficients and the shifted RHS accumulate in authored order in the float view.
    private val rowKey by lazy(LazyThreadSafetyMode.PUBLICATION) {
        val terms = cols.indices.map { cols[it] to BigFraction.ofLong(coeffs[it]) }
        CutRowKey(CutVector(terms), CutInterval.of(rel, BigFraction.ofLong(rhs)))
    }

    fun key(): CutRowKey<Int> = rowKey

    val intervalKey by lazy(LazyThreadSafetyMode.PUBLICATION) {
        val stored = rowKey
        val authored = stored.vector.terms
        val ordered = if ((1 until cols.size).all { cols[it - 1] <= cols[it] }) {
            authored
        } else authored.sortedBy { it.first }
        val terms = ArrayList<Pair<Int, BigFraction>>(cols.size)
        for ((column, weight) in ordered) {
            var coefficient = weight
            val last = terms.lastOrNull()
            if (last?.first == column) coefficient += terms.removeAt(terms.lastIndex).second
            if (!coefficient.isZero) terms.add(column to coefficient)
        }
        val vector = if (ordered === authored && terms.size == authored.size) stored.vector else CutVector(terms)
        CutRowKey(vector, stored.interval).normalized()
    }

    fun withFamily(value: CutFamily): Cut =
        Cut(cols, coeffs, rel, rhs, global, provenance?.withFamily(value), tableau, value)
}
