package com.eignex.klause.localsearch

import com.eignex.util.collections.MutableLongIntMap

// Smoothing maps equal weights to equal weights within each baseline. Store the resulting
// values once per class and widen a factor page only when it needs a larger code.
internal class ClauseWeights private constructor(
    private val size: Int,
    private var pages: Array<WeightPage?>?,
    private val ordinary: Values,
    private val implied: Values,
) {
    constructor(size: Int) : this(size, null, Values(1.0), Values(IMPLIED_FACTOR_INITIAL_WEIGHT))

    private var owner = Any()

    val distinctValues: Long get() = ordinary.size.toLong() + implied.size

    fun weight(id: Int, implied: Boolean): Double = values(implied)[pages?.get(id ushr SHIFT)?.get(id and MASK) ?: 0]

    fun bump(id: Int, implied: Boolean, increment: Double) {
        val pageId = id ushr SHIFT
        val index = id and MASK
        val page = pages?.get(pageId)
        val oldCode = page?.get(index) ?: 0
        val values = values(implied)
        val code = values.codeOf(values[oldCode] + increment)
        if (code == oldCode) return
        val directory = pages ?: arrayOfNulls<WeightPage>(((size.toLong() + MASK) ushr SHIFT).toInt()).also {
            pages = it
        }
        val pageSize = minOf(WIDTH, size - (pageId shl SHIFT))
        val writable = page?.writable(owner, code) ?: WeightPage.create(owner, pageSize, code)
        writable[index] = code
        directory[pageId] = writable
    }

    fun relax(scale: Double, keep: Double) {
        ordinary.relax(scale, keep)
        implied.relax(scale * IMPLIED_FACTOR_INITIAL_WEIGHT, keep)
    }

    fun copy(): ClauseWeights {
        val snapshot = ClauseWeights(size, pages?.copyOf(), ordinary.copy(), implied.copy())
        // Neither the snapshot nor this worker can write a page shared between them.
        owner = Any()
        return snapshot
    }

    private fun values(implied: Boolean): Values = if (implied) this.implied else ordinary

    private class Values(private var values: DoubleArray, var size: Int) {
        constructor(default: Double) : this(doubleArrayOf(default), 1)

        private var codes: MutableLongIntMap? = null

        operator fun get(code: Int): Double = values[code]

        fun codeOf(value: Double): Int {
            val bits = value.toRawBits()
            if (bits == values[0].toRawBits()) return 0
            val lookup = codes ?: MutableLongIntMap(size).also { map ->
                for (i in 1 until size) map.put(values[i].toRawBits(), i)
                codes = map
            }
            val existing = lookup.getOrDefault(bits, -1)
            if (existing >= 0) return existing
            if (size == values.size) values = values.copyOf(size * 2)
            values[size] = value
            lookup.put(bits, size)
            return size++
        }

        fun relax(target: Double, keep: Double) {
            for (i in 0 until size) values[i] = target + (values[i] - target) * keep
            codes = null
        }

        fun copy(): Values = Values(values.copyOf(size), size)
    }

    private class WeightPage(private val owner: Any, private val codes: Any) {
        operator fun get(index: Int): Int = when (codes) {
            is ByteArray -> codes[index].toInt() and 0xff
            is ShortArray -> codes[index].toInt() and 0xffff
            else -> (codes as IntArray)[index]
        }

        operator fun set(index: Int, code: Int) {
            when (codes) {
                is ByteArray -> codes[index] = code.toByte()
                is ShortArray -> codes[index] = code.toShort()
                else -> (codes as IntArray)[index] = code
            }
        }

        fun writable(owner: Any, code: Int): WeightPage = when (codes) {
            is ByteArray -> when {
                code > 0xffff -> WeightPage(owner, IntArray(codes.size) { get(it) })
                code > 0xff -> WeightPage(owner, ShortArray(codes.size) { get(it).toShort() })
                this.owner === owner -> this
                else -> WeightPage(owner, codes.copyOf())
            }
            is ShortArray -> when {
                code > 0xffff -> WeightPage(owner, IntArray(codes.size) { get(it) })
                this.owner === owner -> this
                else -> WeightPage(owner, codes.copyOf())
            }
            else -> if (this.owner === owner) this else WeightPage(owner, (codes as IntArray).copyOf())
        }

        companion object {
            fun create(owner: Any, size: Int, code: Int): WeightPage = WeightPage(
                owner,
                when {
                    code <= 0xff -> ByteArray(size)
                    code <= 0xffff -> ShortArray(size)
                    else -> IntArray(size)
                },
            )
        }
    }

    private companion object {
        const val SHIFT = 10
        const val WIDTH = 1 shl SHIFT
        const val MASK = WIDTH - 1
    }
}
