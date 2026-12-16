package com.eignex.klause.meta.coreguided

import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList

// The coefficients determine polarity. The active words retain source order across weight updates.
internal class CoreSourceSofts(private val coefficients: LongArray) {
    private val words by lazy(LazyThreadSafetyMode.NONE) {
        LongArray(((coefficients.size.toLong() + 63L) ushr 6).toInt())
    }
    private val blocks = IntArrayList()
    private var emptyBlocks = false
    var size: Int = 0
        private set

    fun add(variable: Int) {
        val block = variable ushr 6
        if (words[block] == 0L) blocks.add(block)
        words[block] = words[block] or (1L shl (variable and 63))
        size++
    }

    fun remove(variable: Int) {
        val block = variable ushr 6
        words[block] = words[block] and (1L shl (variable and 63)).inv()
        if (words[block] == 0L) emptyBlocks = true
        size--
    }

    fun cursor(compact: Boolean): Cursor = Cursor(compact && emptyBlocks)

    inner class Cursor(private val compact: Boolean) {
        private var index = 0
        private var write = 0
        private var base = 0
        private var remaining = 0L
        var literal: Int = Lit.NONE
            private set

        fun advance(): Boolean {
            if (remaining == 0L) {
                if (index >= blocks.size) {
                    if (compact) {
                        blocks.truncateTo(write)
                        emptyBlocks = false
                    }
                    return false
                }
                val block = blocks[index++]
                base = block shl 6
                remaining = words[block]
                if (remaining == 0L) {
                    // Report one retired block so a large retirement can stop between blocks.
                    literal = Lit.NONE
                    return true
                }
                if (compact) blocks[write++] = block
            }
            val variable = base + remaining.countTrailingZeroBits()
            remaining = remaining and (remaining - 1L)
            literal = Lit.make(variable, coefficients[variable] > 0L)
            return true
        }
    }
}
