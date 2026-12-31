package com.eignex.klause.factor.table

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.FactorReduction.Rewrite
import com.eignex.klause.ir.FactorReduction.Unchanged
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray

internal sealed interface ElementEntries {
    val size: Int
    val isReal: Boolean
    val isVars: Boolean

    class IntConstants(val values: LongArray, private var cachedKey: LongArray? = null) : ElementEntries {
        init {
            require(values.isNotEmpty()) { "element: empty array" }
        }

        override val size: Int get() = values.size
        override val isReal: Boolean get() = false
        override val isVars: Boolean get() = false

        // A constant-array remap leaves `values` untouched, so its key fragment is carried across remaps,
        // keeping the O(|arr|) encode out of symmetry refinement's per-round hot path.
        fun keyWords(): LongArray = cachedKey ?: StructuralKey.words {
            long(values.size.toLong())
            for (x in values) long(x)
        }.also { cachedKey = it }
    }

    class IntVars(val vars: LongArray) : ElementEntries {
        init {
            require(vars.isNotEmpty()) { "element: empty array" }
        }

        override val size: Int get() = vars.size
        override val isReal: Boolean get() = false
        override val isVars: Boolean get() = true

        fun keyWords(): LongArray = StructuralKey.words {
            long(vars.size.toLong())
            for (x in vars) long(x)
        }
    }

    class RealConstants(val values: DoubleArray) : ElementEntries {
        init {
            require(values.all { it.isFinite() })
        }

        override val size: Int get() = values.size
        override val isReal: Boolean get() = true
        override val isVars: Boolean get() = false
    }

    class RealVars(val vars: IntArray) : ElementEntries {
        init {
            require(vars.all { it >= 0 })
        }

        override val size: Int get() = vars.size
        override val isReal: Boolean get() = true
        override val isVars: Boolean get() = true
    }
}

/**
 * `result = arr(idx − indexOffset)` over integer or real entries, kept whole because a per-index
 * decomposition gives local search no gradient.
 *
 * For integer elements (`!isReal`), [arr] holds integer constants, or int-var ids when [arrIsVars].
 * For real elements ([isReal]), [result] is a real column and entries live in [realEntries] (when
 * [arrIsVars]) or [realConstants] (otherwise). With the default [indexOffset] of `1`, position 0 is
 * selected by `idx = 1`.
 */
class Element private constructor(
    /** Index variable id. */
    val idx: Int,
    /** Result variable id (integer when `!isReal`, real when [isReal]). */
    val result: Int,
    internal val entries: ElementEntries,
    /** Integer representing index 0 of the array. */
    val indexOffset: Int,
) : Factor {

    /** Integer array selection over integer constants or integer variable ids. */
    constructor(idx: Int, result: Int, arr: LongArray, arrIsVars: Boolean, indexOffset: Int = 1) : this(
        idx,
        result,
        if (arrIsVars) ElementEntries.IntVars(arr) else ElementEntries.IntConstants(arr),
        indexOffset,
    )

    /** Factories for real-valued array selection. */
    companion object {
        /** Select from exact binary64 constants into a real column [result]. */
        fun real(idx: Int, result: Int, arr: DoubleArray, indexOffset: Int = 1): Element =
            Element(idx, result, ElementEntries.RealConstants(arr), indexOffset)

        /** Select from real columns into a real column [result]. */
        fun real(idx: Int, result: Int, arr: IntArray, indexOffset: Int = 1): Element =
            Element(idx, result, ElementEntries.RealVars(arr), indexOffset)
    }

    init {
        if (entries.isReal) {
            require(idx >= 0 && result >= 0)
        }
    }

    /** Integer variable ids when `!isReal && arrIsVars`, integer constants when `!isReal && !arrIsVars`, else empty. */
    val arr: LongArray
        get() = when (entries) {
            is ElementEntries.IntConstants -> entries.values
            is ElementEntries.IntVars -> entries.vars
            is ElementEntries.RealConstants, is ElementEntries.RealVars -> emptyLongArray()
        }

    /** Finite binary64 constants when `isReal && !arrIsVars`, else empty. */
    val realConstants: DoubleArray
        get() = (entries as? ElementEntries.RealConstants)?.values ?: emptyDoubleArray()

    /** Ordered real column ids when `isReal && arrIsVars`, else empty. */
    val realEntries: IntArray
        get() = (entries as? ElementEntries.RealVars)?.vars ?: emptyIntArray()

    /** Whether entries hold variable ids (`true`) or constants (`false`). */
    val arrIsVars: Boolean get() = entries.isVars

    /** Whether [result] and the array entries live in the source real namespace. */
    val isReal: Boolean get() = entries.isReal

    /** Number of ordered entries. */
    val size: Int get() = entries.size

    @InternalKlauseApi
    fun position(index: Long): Int? = positionOrNone(index).takeIf { it >= 0 }

    // The position `index` selects, or -1 outside the array.
    @InternalKlauseApi
    fun positionOrNone(index: Long): Int {
        val first = indexOffset.toLong()
        return if (index < first || index > first + size - 1) -1 else (index - first).toInt()
    }

    // The integer at `position`, read through `intOf` when the entries are variables.
    @InternalKlauseApi
    inline fun entry(position: Int, intOf: (Int) -> Long): Long {
        val entry = arr[position]
        return if (arrIsVars) intOf(entry.toInt()) else entry
    }

    override fun remap(mapping: VarRemap): Factor = when (entries) {
        is ElementEntries.RealVars -> Element(
            mapping.int(idx),
            mapping.real(result),
            ElementEntries.RealVars(IntArray(entries.size) { mapping.real(entries.vars[it]) }),
            indexOffset,
        )
        is ElementEntries.RealConstants -> Element(mapping.int(idx), mapping.real(result), entries, indexOffset)
        is ElementEntries.IntVars -> Element(
            mapping.int(idx),
            mapping.int(result),
            ElementEntries.IntVars(LongArray(entries.size) { mapping.int(entries.vars[it].toInt()).toLong() }),
            indexOffset,
        )
        is ElementEntries.IntConstants -> Element(
            mapping.int(idx),
            mapping.int(result),
            ElementEntries.IntConstants(entries.values, entries.keyWords()),
            indexOffset,
        )
    }

    // A unit-scale shift of the index folds into `indexOffset`. A scaled index would reindex the array, and `x`
    // must appear only as the index so the rewrite removes every occurrence.
    override fun substituteAffine(x: Int, scale: Int, offset: Int, replacement: Int): Factor? {
        if (entries.isReal || x != idx || scale != 1 || x == result) return null
        if (entries is ElementEntries.IntVars && x.toLong() in entries.vars) return null
        if (indexOffset.toLong() - offset !in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()) return null
        return Element(replacement, result, entries, indexOffset - offset)
    }

    // Keeps array order and every distinguishing field, since a coarser key would let symmetry verification
    // accept a false swap. Builder form because the cached constant key holds variable ids the KeySink cannot remap.
    override fun structuralKey(): StructuralKey = StructuralKey.of(FactorKind.ELEMENT) {
        bool(entries.isReal)
        when (entries) {
            is ElementEntries.RealVars -> {
                int(idx)
                int(result)
                long(indexOffset.toLong())
                bool(true)
                long(entries.size.toLong())
                for (entry in entries.vars) int(entry)
            }
            is ElementEntries.RealConstants -> {
                int(idx)
                int(result)
                long(indexOffset.toLong())
                bool(false)
                long(entries.size.toLong())
                for (value in entries.values) long(value.toRawBits())
            }
            is ElementEntries.IntVars -> {
                bool(true)
                int(indexOffset)
                int(idx)
                int(result)
                words(entries.keyWords())
            }
            is ElementEntries.IntConstants -> {
                bool(false)
                int(indexOffset)
                int(idx)
                int(result)
                words(entries.keyWords())
            }
        }
    }

    // No remapValues override: `idx`'s value selects a position, so a swap of two idx values leaves the constant
    // array unchanged and the value-symmetry verifier would wrongly accept it.

    override val variables: VarList = when (entries) {
        is ElementEntries.RealVars -> MixedVars(
            boundInts = intArrayOf(idx),
            reals = (intArrayOf(result) + entries.vars).distinct().toIntArray(),
        )
        is ElementEntries.RealConstants -> MixedVars(
            boundInts = intArrayOf(idx),
            reals = intArrayOf(result),
        )
        is ElementEntries.IntVars -> MixedVars(
            spanInts = intArrayOf(idx),
            boundInts = intArrayOf(result) + IntArray(entries.size) { entries.vars[it].toInt() },
        )
        is ElementEntries.IntConstants -> MixedVars(
            spanInts = intArrayOf(idx),
            boundInts = intArrayOf(result),
        )
    }

    // A constant array is embedded in the key but is not part of `intVars`, so its size must be added
    // explicitly; a variable array is already counted via `intVars`.
    override val structuralKeyWeight: Int
        get() = when (entries) {
            is ElementEntries.RealVars, is ElementEntries.RealConstants ->
                (entries.size.toLong() + 3).coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
            is ElementEntries.IntVars -> intVars.size
            is ElementEntries.IntConstants -> intVars.size + entries.size
        }

    // A fixed index or a single-valued constant array reduces to an equality; the latter keeps the implicit
    // idx-in-range constraint by narrowing idx. An out-of-range index is left to the propagator to refute.
    override fun structuralReduce(domains: Array<IntDomain>): FactorReduction {
        if (entries.isReal) return Unchanged
        val idxDom = domains[idx]
        if (idxDom.min == idxDom.max) {
            val pos = idxDom.min - indexOffset
            if (pos < 0 || pos >= entries.size) return Unchanged
            val p = pos.toInt()
            return when (entries) {
                is ElementEntries.IntConstants -> Rewrite(listOf(resultEquals(entries.values[p])))
                is ElementEntries.IntVars -> {
                    val v = entries.vars[p].toInt()
                    if (v == result) Rewrite(emptyList()) else Rewrite(listOf(equate(v)))
                }
                else -> Unchanged
            }
        }
        if (entries is ElementEntries.IntConstants && entries.values.all { it == entries.values[0] }) {
            val lo = indexOffset
            val hi = indexOffset.toLong() + entries.size - 1
            // Structural bound rewrites carry IntRange endpoints.
            if (hi > Int.MAX_VALUE) return Unchanged
            if (maxOf(idxDom.min, lo.toLong()) > minOf(idxDom.max, hi)) return Unchanged
            return Rewrite(listOf(resultEquals(entries.values[0])), mapOf(idx to lo..hi.toInt()))
        }
        return Unchanged
    }

    private fun resultEquals(value: Long): Linear = Linear(longArrayOf(1L), intArrayOf(result), LinearOp.EQ, value)

    private fun equate(v: Int): Linear = Linear(intArrayOf(1, -1), intArrayOf(result, v), LinearOp.EQ, 0)
}
