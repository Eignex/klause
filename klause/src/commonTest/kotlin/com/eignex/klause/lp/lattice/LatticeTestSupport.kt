package com.eignex.klause.lp.lattice

import com.eignex.util.numbers.bigIntOf

@Suppress("ArrayPrimitive")
internal fun sparseRows(vararg rows: LongArray): List<SparseIntRow> =
    rows.map { r -> sparseIntRow(r.indices.associateWith { bigIntOf(r[it]) }) }

internal fun vec(vararg v: Long) = Array(v.size) { bigIntOf(v[it]) }
