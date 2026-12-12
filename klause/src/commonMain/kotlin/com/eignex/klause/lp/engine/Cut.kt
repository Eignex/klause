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

    private val rowKey by lazy(LazyThreadSafetyMode.PUBLICATION) {
        val order = if ((1 until cols.size).all { cols[it - 1] <= cols[it] }) cols.indices else {
            cols.indices.sortedBy { cols[it] }
        }
        val terms = ArrayList<Pair<Int, BigFraction>>(cols.size)
        for (index in order) {
            val column = cols[index]
            var coefficient = BigFraction.ofLong(coeffs[index])
            val last = terms.lastOrNull()
            if (last?.first == column) coefficient += terms.removeAt(terms.lastIndex).second
            if (!coefficient.isZero) terms.add(column to coefficient)
        }
        CutRowKey(CutVector(terms), CutInterval.of(rel, BigFraction.ofLong(rhs)))
    }

    fun key(): CutRowKey<Int> = rowKey

    val intervalKey by lazy(LazyThreadSafetyMode.PUBLICATION) { rowKey.normalized() }

    fun withFamily(value: CutFamily): Cut =
        Cut(cols, coeffs, rel, rhs, global, provenance?.withFamily(value), tableau, value)
}
