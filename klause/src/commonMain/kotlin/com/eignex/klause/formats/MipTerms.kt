package com.eignex.klause.formats

import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.MutableIntIntMap

// Linear terms in written order: binary64 coefficients under a positive tolerance, the written numbers without one.
internal sealed class MipTerms {
    abstract val columns: IntArray

    class Binary64(override val columns: IntArray, val coefficients: DoubleArray) : MipTerms()
    class Written(override val columns: IntArray, val coefficients: List<SourceNumber>) : MipTerms()
}

// The column of each slot of a sparse row. Slots are hashed only once a column arrives out of order.
internal class MipColumnSlots(private val merges: Boolean) {
    private var columns: IntArray = emptyIntArray()
    private var highest = -1
    private var slots: MutableIntIntMap? = null
    var size = 0
        private set

    // The slot a repeated `column` merges into, or -1.
    fun merged(column: Int): Int {
        if (!merges || column > highest) return -1
        if (size > 0 && columns[size - 1] == column) return size - 1
        val map = slots ?: MutableIntIntMap(maxOf(8, size * 2)).also { built ->
            for (slot in 0 until size) built.put(columns[slot], slot)
            slots = built
        }
        return map.getOrDefault(column, -1)
    }

    fun append(column: Int) {
        val slot = size
        columns = columns.grownFor(slot)
        columns[slot] = column
        slots?.put(column, slot)
        if (column > highest) highest = column
        size = slot + 1
    }

    fun toArray(): IntArray = if (size == columns.size) columns else columns.copyOf(size)
}

internal class MipBinary64Terms(merges: Boolean) {
    private val slots = MipColumnSlots(merges)
    private var coefficients: DoubleArray = emptyDoubleArray()
    private var sums: HashMap<Int, SourceNumber>? = null

    // Whether a sum of repeated columns has no finite binary64 value.
    val overflowed: Boolean get() = sums?.keys.orEmpty().any { !coefficients[it].isFinite() }

    fun add(column: Int, coefficient: Double) {
        val slot = slots.merged(column)
        if (slot >= 0) {
            merge(slot, coefficient)
            return
        }
        coefficients = coefficients.grownFor(slots.size)
        coefficients[slots.size] = coefficient
        slots.append(column)
    }

    // The first addition rounds two binary64 inputs once by itself. A later one rounds the exact sum once, even when
    // an intermediate sum exceeds binary64.
    private fun merge(slot: Int, coefficient: Double) {
        val sums = this.sums ?: HashMap<Int, SourceNumber>().also { this.sums = it }
        val current = coefficients[slot]
        val previous = sums[slot]
        val added = SourceNumber.ofDouble(coefficient)
        if (previous == null) {
            sums[slot] = SourceNumber.ofDouble(current) + added
            coefficients[slot] = current + coefficient
        } else {
            val sum = previous.toFraction() + added.toFraction()
            sums[slot] = SourceNumber.of(sum)
            coefficients[slot] = if (current == 0.0 && coefficient == 0.0) current + coefficient else sum.toDouble()
        }
    }

    fun toTerms(): MipTerms.Binary64 = MipTerms.Binary64(
        slots.toArray(),
        if (slots.size == coefficients.size) coefficients else coefficients.copyOf(slots.size),
    )
}

// Terms whose coefficients stay as written; `plus` adds a repeated column into its first term, and null keeps repeats.
internal class MipWrittenTerms<N>(private val plus: ((N, N) -> N)?) {
    private val slots = MipColumnSlots(merges = plus != null)
    val coefficients = ArrayList<N>()

    fun add(column: Int, coefficient: N) {
        val slot = slots.merged(column)
        if (slot >= 0) {
            coefficients[slot] = checkNotNull(plus)(coefficients[slot], coefficient)
            return
        }
        slots.append(column)
        coefficients.add(coefficient)
    }

    fun columns(): IntArray = slots.toArray()
}

private fun IntArray.grownFor(slot: Int): IntArray =
    if (slot < size) this else copyOf(if (isEmpty()) 4 else size * 2)

private fun DoubleArray.grownFor(slot: Int): DoubleArray =
    if (slot < size) this else copyOf(if (isEmpty()) 4 else size * 2)
