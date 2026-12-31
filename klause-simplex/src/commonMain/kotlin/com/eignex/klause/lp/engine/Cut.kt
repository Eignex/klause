package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.rows.SparseLongRow
import com.eignex.util.numbers.BigFraction

// A valid inequality over structural LP columns: it never removes an integer-feasible point. `global` cuts hold for
// every solution of the problem, not only inside the separating node's box; cuts derived from tightened domains or
// the tableau are local. The flag feeds `LpModel.rowGlobal`, which gates learning certificates over the cut model,
// so `false` is the sound default.
@InternalKlauseApi
class Cut(
    val terms: SparseLongRow,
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
    ) : this(SparseLongRow.snapshot(cols, coeffs), rel, rhs, global, provenance, tableau, family)

    val cols: IntArray get() = terms.copyColumns()
    val coeffs: LongArray get() = terms.copyCoefficients()
    val global: Boolean = global && tableau == null && (provenance?.global != false)

    init {
        require(provenance == null || tableau == null)
    }

    private val rowKey by lazy(LazyThreadSafetyMode.PUBLICATION) {
        val entries = List(terms.size) { terms.columnAt(it) to BigFraction.ofLong(terms.coefficientAt(it)) }
        CutRowKey(CutVector(entries), CutInterval.of(rel, BigFraction.ofLong(rhs)))
    }

    fun key(): CutRowKey<Int> = rowKey

    val intervalKey by lazy(LazyThreadSafetyMode.PUBLICATION) { rowKey.normalized() }

    fun withFamily(value: CutFamily): Cut =
        Cut(terms, rel, rhs, global, provenance?.withFamily(value), tableau, value)
}
