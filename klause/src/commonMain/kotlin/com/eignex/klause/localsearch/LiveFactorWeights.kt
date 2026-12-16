package com.eignex.klause.localsearch

import com.eignex.util.collections.Bits

private const val WEIGHT_PAGE_SIZE = 256
private const val MAX_NARROW_WEIGHT = 65534

internal fun interface FactorWeightSeed {
    fun get(factor: Int): Double
}

internal class LiveFactorWeights(val size: Int, private val seed: FactorWeightSeed) {
    private var dense: DoubleArray? = null
    private var pages: Array<WeightPage?>? = null
    private var ownedPages: Bits? = null

    val array: DoubleArray
        get() {
            dense?.let { return it }
            val out = DoubleArray(size) { this[it] }
            pages = null
            ownedPages = null
            dense = out
            return out
        }

    operator fun get(id: Int): Double {
        dense?.let { return it[id] }
        val page = pages?.get(id / WEIGHT_PAGE_SIZE) ?: return seed.get(id)
        return page.read(id % WEIGHT_PAGE_SIZE, id, seed)
    }

    operator fun set(id: Int, weight: Double) {
        dense?.let {
            it[id] = weight
            return
        }
        val pageId = id / WEIGHT_PAGE_SIZE
        val offset = id % WEIGHT_PAGE_SIZE
        val start = id - offset
        val count = minOf(WEIGHT_PAGE_SIZE, size - start)
        val page = writePage(pageId, count)
        if (page is NarrowWeights && !page.tryWrite(offset, weight)) {
            val wide = DoubleArray(count) { page.read(it, start + it, seed) }
            wide[offset] = weight
            checkNotNull(pages)[pageId] = WideWeights(wide)
        } else if (page is WideWeights) {
            page.values[offset] = weight
        }
    }

    private fun writePage(pageId: Int, count: Int): WeightPage {
        val table = pages ?: arrayOfNulls<WeightPage>((size - 1) / WEIGHT_PAGE_SIZE + 1).also {
            pages = it
            ownedPages = Bits(it.size)
        }
        val owned = checkNotNull(ownedPages)
        val previous = table[pageId]
        if (previous != null && owned[pageId]) return previous
        val page = previous?.copy() ?: NarrowWeights(ShortArray(count))
        table[pageId] = page
        owned.set(pageId)
        return page
    }

    fun restoreSteps(): Sequence<LiveFactorWeights?> = sequence {
        val weights = dense
        if (weights == null) {
            yield(snapshot())
        } else {
            val copy = DoubleArray(size)
            yield(null)
            for (from in weights.indices step INITIALIZATION_BATCH) {
                weights.copyInto(copy, from, from, minOf(from + INITIALIZATION_BATCH, size))
                yield(null)
            }
            yield(of(copy))
        }
    }

    fun snapshot(): LiveFactorWeights {
        val result = LiveFactorWeights(size, seed)
        result.dense = dense?.copyOf()
        pages?.let {
            // Readers keep the old pages; either owner copies a shared page before the next write.
            result.pages = it.copyOf()
            result.ownedPages = Bits(it.size)
            ownedPages?.clear()
        }
        return result
    }

    private sealed interface WeightPage {
        fun read(offset: Int, id: Int, seed: FactorWeightSeed): Double
        fun copy(): WeightPage
    }

    private class NarrowWeights(private val values: ShortArray) : WeightPage {
        override fun read(offset: Int, id: Int, seed: FactorWeightSeed): Double {
            val code = values[offset].toInt() and 0xffff
            return if (code == 0) seed.get(id) else (code - 1).toDouble()
        }

        fun tryWrite(offset: Int, weight: Double): Boolean {
            val value = weight.toInt()
            if (value !in 0..MAX_NARROW_WEIGHT || weight.toRawBits() != value.toDouble().toRawBits()) return false
            values[offset] = (value + 1).toShort()
            return true
        }

        override fun copy(): WeightPage = NarrowWeights(values.copyOf())
    }

    private class WideWeights(val values: DoubleArray) : WeightPage {
        override fun read(offset: Int, id: Int, seed: FactorWeightSeed): Double = values[offset]
        override fun copy(): WeightPage = WideWeights(values.copyOf())
    }

    companion object {
        fun of(values: DoubleArray): LiveFactorWeights =
            LiveFactorWeights(values.size, FactorWeightSeed { 1.0 }).also { it.dense = values }
    }
}
