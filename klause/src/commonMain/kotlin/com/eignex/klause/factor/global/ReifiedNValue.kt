package com.eignex.klause.factor.global

import com.eignex.klause.factor.OptPresence
import com.eignex.klause.factor.OptionalFactor
import com.eignex.klause.factor.ReifiedFactor
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray

/**
 * `auxBoolVar ↔ nvalue(n, xs, mode, presents, exceptSet)`: reified distinct-value count over
 * full-width 64-bit integer columns with optional per-position [presents] and excluded values
 * [exceptSet].
 */
class ReifiedNValue(
    override val auxBoolVar: Int,
    /** Integer variable id holding the distinct-value count target. */
    val n: Int,
    /** Integer variable ids whose distinct values are counted. */
    val xs: IntArray,
    /** How [n] relates to the actual distinct-value count. */
    val mode: NValue.Mode = NValue.Mode.Eq,
    /** Per-index presence literals, or empty when every index is present. */
    override val presents: IntArray = emptyIntArray(),
    /** Values omitted from the distinct-value count. */
    val exceptSet: LongArray = emptyLongArray(),
) : ReifiedFactor,
    OptionalFactor {

    init {
        require(auxBoolVar >= 0) { "reifiedNValue: auxBoolVar must be ≥ 0, got $auxBoolVar" }
        require(xs.isNotEmpty()) { "reifiedNValue: empty xs" }
        require(presents.isEmpty() || presents.size == xs.size) {
            "reifiedNValue: presents must be empty or match xs arity"
        }
    }

    internal val exceptSorted: LongArray =
        if (exceptSet.isEmpty()) emptyLongArray() else exceptSet.distinct().sorted().toLongArray()

    override fun remap(mapping: VarRemap): Factor = ReifiedNValue(
        mapping.bool(auxBoolVar),
        mapping.int(n),
        mapping.ints(xs),
        mode,
        mapping.lits(presents),
        exceptSet,
    )

    override fun structuralKey(): StructuralKey = StructuralKey.of(FactorKind.REIFIED_NVALUE) {
        int(auxBoolVar)
        enum(mode)
        longs(exceptSorted)
        int(n)
        pairsByKey(xs) { presents.getOrElse(it) { -1 }.toLong() }
    }

    override val variables: VarList = MixedVars(
        spanInts = xs + intArrayOf(n),
        boolVars = OptPresence.presenceVarIds(presents).let { presentVars ->
            if (auxBoolVar in presentVars) presentVars else presentVars + auxBoolVar
        },
    )

    override fun holdsNow(state: LocalSearchState, factorId: Int): Boolean {
        val payload = state.refPayload[factorId] as NValueState
        return reifiedNValueDistance(mode, payload.distinctCount.toLong(), state.assignment.intValue(n)) == 0L
    }

    override fun residualNow(state: LocalSearchState, factorId: Int, softCap: Int): Int {
        val payload = state.refPayload[factorId] as NValueState
        val raw = reifiedNValueDistance(mode, payload.distinctCount.toLong(), state.assignment.intValue(n))
        return compressViolation(raw, softCap)
    }
}

internal fun reifiedNValueDistance(mode: NValue.Mode, distinct: Long, target: Long): Long = when (mode) {
    NValue.Mode.Eq -> saturatedAbsDiff(target, distinct)
    NValue.Mode.AtLeast -> if (target > distinct) saturatedAbsDiff(target, distinct) else 0L
    NValue.Mode.AtMost -> if (distinct > target) saturatedAbsDiff(distinct, target) else 0L
}

private fun saturatedAbsDiff(a: Long, b: Long): Long {
    val diff = if (a >= b) (a - b).toULong() else (b - a).toULong()
    return if (diff >= Long.MAX_VALUE.toULong()) Long.MAX_VALUE else diff.toLong()
}
