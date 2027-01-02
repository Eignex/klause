package com.eignex.klause.factor.table

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind

/**
 * The values of [xs] must differ from every forbidden row of [tuples], stored row-major:
 * `tuples(i, j)` is at `tuples(i * arity + j)`.
 *
 * When [hi] is non-null, cell `(i, j)` forbids the inclusive interval `[tuples(cell), hi(cell)]`,
 * with `[Long.MIN_VALUE, Long.MAX_VALUE]` denoting a wildcard `*`. Unlike complementing a negative
 * table at parse time, this factor stays linear in the written conflict tuples; budgeted presolve may
 * complement small closed tables into a positive [Table] for full STR2 propagation.
 */
class ConflictTable private constructor(
    xs: IntArray,
    tuples: LongArray,
    hi: LongArray?,
    cachedTupleKey: LongArray?,
) : TupleTable("conflictTable", xs, tuples, hi, cachedTupleKey) {

    /** Construct a ground forbidden-tuple table over [xs]. */
    constructor(xs: IntArray, tuples: LongArray) : this(xs, tuples, null, null)

    /** Construct a short-tuple forbidden table over [xs] with optional inclusive upper bounds [hi]. */
    constructor(xs: IntArray, tuples: LongArray, hi: LongArray?) : this(xs, tuples, hi, null)

    init {
        if (hi != null) {
            for (i in tuples.indices) {
                require(tuples[i] <= hi[i]) { "conflictTable: cell $i has lo ${tuples[i]} > hi ${hi[i]}" }
            }
        }
    }

    override val keyKind: FactorKind get() = FactorKind.CONFLICT_TABLE

    override fun remap(mapping: VarRemap): Factor = ConflictTable(mapping.ints(xs), tuples, hi, cachedTupleKey)

    override fun remapValues(valueMap: (Long) -> Long): Factor? =
        remapTupleValues(tuples, hi, valueMap) { lo, high -> ConflictTable(xs, lo, high) }
}
