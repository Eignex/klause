package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntIntMap

/** Owned renumbering of source variables: `newId = map(oldId)`. */
class VarRemap private constructor(
    private val bools: IntArray?,
    private val ints: IntArray?,
    private val reals: IntArray,
    /** Number of Boolean variables this remap covers. */
    val boolCount: Int,
    /** Number of integer columns this remap covers. */
    val intCount: Int,
    private val aliasSource: Int = -1,
    private val aliasTarget: Int = -1,
    private val sparseBools: IntIntMap? = null,
    private val sparseInts: IntIntMap? = null,
) {
    /** Capture the caller's source renumbering tables. */
    constructor(bools: IntArray, ints: IntArray, reals: IntArray = emptyIntArray()) :
        this(bools.copyOf(), ints.copyOf(), reals.copyOf(), bools.size, ints.size)

    @InternalKlauseApi
    companion object {
        // The caller transfers exclusive ownership of the completed private tables.
        @InternalKlauseApi
        fun takeCoordinates(bools: IntArray, ints: IntArray): VarRemap =
            VarRemap(bools, ints, emptyIntArray(), bools.size, ints.size)

        @InternalKlauseApi
        fun takeWithBooleanIdentity(boolCount: Int, ints: IntArray): VarRemap =
            VarRemap(null, ints, emptyIntArray(), boolCount, ints.size)

        // Refinement reads a mutable owner's tables only within one synchronous workspace operation.
        @InternalKlauseApi
        fun borrowed(bools: IntArray, ints: IntArray): VarRemap =
            VarRemap(bools, ints, emptyIntArray(), bools.size, ints.size)

        @InternalKlauseApi
        fun borrowed(bools: IntArray, ints: IntArray, reals: IntArray): VarRemap =
            VarRemap(bools, ints, reals, bools.size, ints.size)

        @InternalKlauseApi
        fun sparse(boolCount: Int, intCount: Int, bools: IntIntMap, ints: IntIntMap): VarRemap =
            VarRemap(null, null, emptyIntArray(), boolCount, intCount, sparseBools = bools, sparseInts = ints)

        @InternalKlauseApi
        fun intAlias(boolCount: Int, intCount: Int, source: Int, target: Int): VarRemap {
            require(source in 0 until intCount && target in 0 until intCount)
            return VarRemap(null, null, emptyIntArray(), boolCount, intCount, source, target)
        }
    }

    /** Renumber a source Boolean, or null when the variable is absent from the target. */
    fun bool(id: SourceBoolId): SourceBoolId? = bool(id.index).takeIf { it >= 0 }?.let(::SourceBoolId)

    /** Renumber a source integer, or null when the variable is absent from the target. */
    fun int(id: SourceIntId): SourceIntId? = int(id.index).takeIf { it >= 0 }?.let(::SourceIntId)

    /** Renumber a source real, retaining its identity when no real table is supplied. */
    fun real(id: SourceRealId): SourceRealId? = real(id.index).takeIf { it >= 0 }?.let(::SourceRealId)

    /** The new id of Boolean variable [id]. */
    fun bool(id: Int): Int = when {
        bools != null -> bools[id]
        sparseBools != null -> sparseBools[checkIndex(id, boolCount)]
        else -> checkIndex(id, boolCount)
    }

    /** The new id of integer column [id]. */
    fun int(id: Int): Int = when {
        ints != null -> ints[id]
        sparseInts != null -> sparseInts[checkIndex(id, intCount)]
        id == aliasSource -> aliasTarget
        else -> checkIndex(id, intCount)
    }

    /** The new id of real column [id], or [id] when no real map is supplied. */
    fun real(id: Int): Int = if (reals.isEmpty()) id else reals[id]

    /** [ids] with every Boolean variable renumbered. */
    fun bools(ids: IntArray): IntArray = IntArray(ids.size) { bool(ids[it]) }

    /** [ids] with every integer column renumbered. */
    fun ints(ids: IntArray): IntArray = IntArray(ids.size) { int(ids[it]) }

    /** [ids] with every real column renumbered. */
    fun reals(ids: IntArray): IntArray = if (reals.isEmpty()) ids.copyOf() else IntArray(ids.size) { reals[ids[it]] }

    /** [lits] with variables renumbered and signs preserved. */
    fun lits(lits: IntArray): IntArray = IntArray(lits.size) { lit(lits[it]) }

    /** The same literal over the renumbered variable. */
    fun lit(literal: Int): Int = Lit.make(bool(Lit.variable(literal)), Lit.isPositive(literal))

    private fun checkIndex(id: Int, count: Int): Int {
        if (id !in 0 until count) throw IndexOutOfBoundsException("Source index $id out of bounds for size $count")
        return id
    }
}
