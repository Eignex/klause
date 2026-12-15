package com.eignex.klause.lp.engine

import com.eignex.klause.util.LongRowTerms
import com.eignex.klause.util.SparseLongRow
import com.eignex.util.numbers.BigFraction

// A valid inequality over structural LP columns: it never removes an integer-feasible point. [global] cuts hold for
// every solution of the problem, not only inside the separating node's box; cuts derived from tightened domains or
// the tableau are local. The flag feeds [LpModel.rowGlobal], which gates learning certificates over the cut model,
// so `false` is the sound default.
internal class Cut(
    val terms: LongRowTerms,
    val rel: Relation,
    val rhs: Long,
    global: Boolean = false,
    val provenance: CutProvenance? = null,
    val tableau: TableauCutProvenance? = null,
    val family: CutFamily = provenance?.family ?: CutFamily.UNSPECIFIED,
) {
    constructor(
        cols: IntArray,
        coeffs: LongArray,
        rel: Relation,
        rhs: Long,
        global: Boolean = false,
        provenance: CutProvenance? = null,
        tableau: TableauCutProvenance? = null,
        family: CutFamily = provenance?.family ?: CutFamily.UNSPECIFIED,
    ) : this(LongRowTerms.snapshot(cols, coeffs), rel, rhs, global, provenance, tableau, family)

    val cols: IntArray get() = terms.copyColumns()
    val coeffs: LongArray get() = terms.copyCoefficients()
    val global: Boolean = global && tableau == null && (provenance?.global != false)

    init {
        require(provenance == null || tableau == null)
    }

    // Both repeated coefficients and the shifted RHS accumulate in authored order in the float view.
    private val rowKey by lazy(LazyThreadSafetyMode.PUBLICATION) {
        val authored = List(terms.size) { terms.columnAt(it) to BigFraction.ofLong(terms.coefficientAt(it)) }
        CutRowKey(CutVector(authored), CutInterval.of(rel, BigFraction.ofLong(rhs)))
    }

    fun key(): CutRowKey<Int> = rowKey

    val intervalKey by lazy(LazyThreadSafetyMode.PUBLICATION) {
        val stored = rowKey
        if (terms is SparseLongRow) return@lazy stored.normalized()

        val authored = stored.vector.terms
        val ordered = if ((1 until authored.size).all { authored[it - 1].first <= authored[it].first }) {
            authored
        } else authored.sortedBy { it.first }
        val coalesced = ArrayList<Pair<Int, BigFraction>>(authored.size)
        for ((column, weight) in ordered) {
            var coefficient = weight
            val last = coalesced.lastOrNull()
            if (last?.first == column) coefficient += coalesced.removeAt(coalesced.lastIndex).second
            if (!coefficient.isZero) coalesced.add(column to coefficient)
        }
        CutRowKey(CutVector(coalesced), stored.interval).normalized()
    }

    fun withFamily(value: CutFamily): Cut =
        Cut(terms, rel, rhs, global, provenance?.withFamily(value), tableau, value)
}
