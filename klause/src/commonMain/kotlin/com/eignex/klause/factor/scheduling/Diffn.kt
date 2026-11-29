package com.eignex.klause.factor.scheduling

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIntMap
import com.eignex.util.collections.MutableIntIntMap

/**
 * `diffn(xs, ys, widths, heights)` — pairwise non-overlapping 2D rectangles. Each rectangle
 * `i` has lower-left corner `(xs(i), ys(i))` and dimensions `(widths(i), heights(i))`.
 * Two rectangles non-overlap iff they're disjoint on at least one axis.
 *
 * Sizes may be **constant or variable**. When [widthVars] / [heightVars] are non-null the
 * dimensions are themselves variables (part of [variables], so the search may resize as well as
 * move); otherwise the constant [widths] / [heights] are used.
 * The two axes are independent — e.g. constant widths with variable heights is allowed.
 *
 * [nonStrict] = true treats zero-width / zero-height rectangles as never overlapping
 * (the `diffn_nonstrict` variant). With [nonStrict] = false (the default), even zero-
 * dimensional rectangles must satisfy the non-overlap criterion.
 */
class Diffn(
    /** Lower-left x-coordinate variable ids. */
    val xs: IntArray,
    /** Lower-left y-coordinate variable ids. */
    val ys: IntArray,
    val widths: LongArray,
    val heights: LongArray,
    val widthVars: IntArray? = null,
    val heightVars: IntArray? = null,
    val nonStrict: Boolean = false,
) : Factor {

    /** Number of rectangles. */
    val n: Int = xs.size

    init {
        require(xs.size == ys.size) { "diffn: xs/ys size mismatch" }
        require(widthVars != null || xs.size == widths.size) { "diffn: xs/widths size mismatch" }
        require(heightVars != null || xs.size == heights.size) { "diffn: xs/heights size mismatch" }
        require(widthVars == null || widthVars.size == n) { "diffn: widthVars size mismatch" }
        require(heightVars == null || heightVars.size == n) { "diffn: heightVars size mismatch" }
    }

    override fun remap(mapping: VarRemap): Factor = Diffn(
        mapping.ints(xs),
        mapping.ints(ys),
        widths,
        heights,
        widthVars?.let(mapping::ints),
        heightVars?.let(mapping::ints),
        nonStrict,
    )

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.DIFFN, ::buildKey)

    override fun remapStructuralHash(mapping: VarRemap): Int = hashRemappedKey(FactorKind.DIFFN, mapping, ::buildKey)

    // Position-faithful: rectangle i is identified by index, so every array keeps its order.
    private fun buildKey(sink: KeySink) {
        sink.bool(nonStrict)
        sink.constLongs(widths)
        sink.constLongs(heights)
        sink.intVars(xs)
        sink.intVars(ys)
        sink.intVars(widthVars ?: emptyIntArray())
        sink.intVars(heightVars ?: emptyIntArray())
    }

    override val variables: VarList = SpanIntVars(
        xs + ys + (widthVars ?: emptyIntArray()) + (heightVars ?: emptyIntArray()),
    )

    /** Whether the search can resize rectangles (var dimensions present). */
    val varSize: Boolean = widthVars != null || heightVars != null

    // -1 when the id is shared by several rectangles: the affected-pair delta is exact only when the moved
    // var maps to exactly one rectangle, so a shared id forces the full recount.
    private val varToRect: IntIntMap = run {
        val m = MutableIntIntMap(n * 2)
        fun record(v: Int, i: Int) {
            val prev = m.getOrDefault(v, Int.MIN_VALUE)
            m.put(v, if (prev == Int.MIN_VALUE || prev == i) i else -1)
        }
        for (i in 0 until n) {
            record(xs[i], i)
            record(ys[i], i)
            widthVars?.let { record(it[i], i) }
            heightVars?.let { record(it[i], i) }
        }
        val keys = IntArrayList(m.size)
        val values = IntArrayList(m.size)
        m.forEach { k, rect ->
            keys.add(k)
            values.add(rect)
        }
        IntIntMap.build(keys.toIntArray(), values.toIntArray(), absent = -1)
    }

    /** Index of the rectangle that owns [varId] (as an x, y, width, or height variable), or `-1`. */
    fun varToRectOf(varId: Int): Int = varToRect[varId]
}

// Compare with an exclusive end in the mathematical integers, including when it lies outside Long.
internal fun beforeDiffnEnd(value: Long, origin: Long, size: Long): Boolean {
    val end = origin + size
    return if ((origin xor end) and (size xor end) < 0L) size > 0L else value < end
}
