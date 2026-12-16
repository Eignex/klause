package com.eignex.klause.meta.coreguided

import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLong

private val maxSourceCost = bigIntOf(Long.MIN_VALUE).abs()
private const val MAX_SOURCE_MAGNITUDE = 0x8000000000000000uL

// Exact scan bounds can lie outside the source magnitude range.
internal fun sourceMagnitudeBound(value: BigInt): ULong = when {
    value <= BIG_ZERO -> 0uL
    value.fitsLong() -> value.toLong().toULong()
    value == maxSourceCost -> MAX_SOURCE_MAGNITUDE
    else -> ULong.MAX_VALUE
}

internal fun exactSourceMagnitude(magnitude: ULong): BigInt =
    if (magnitude == MAX_SOURCE_MAGNITUDE) maxSourceCost else bigIntOf(magnitude.toLong())

internal class CoreResidualCosts(private val sourceWeights: LongArray, sourceOrder: Boolean) {
    // Frozen source pins introduce selectors in source term order, interleaved with source literals.
    private val sourceSofts = if (sourceOrder) CoreSourceSofts(sourceWeights) else null
    private val literals = IntArrayList()
    private var overrides: MutableIntObjectMap<BigInt>? = null
    private var spent: IntHashSet? = null
    val size: Int get() = (sourceSofts?.size ?: 0) + literals.size - (spent?.size ?: 0)

    fun addSource(literal: Int) {
        val source = sourceSofts
        if (source == null) literals.add(literal) else source.add(Lit.variable(literal))
    }

    fun addAuxiliary(literal: Int, weight: BigInt) {
        literals.add(literal)
        store(literal, weight)
    }

    fun changedWeight(literal: Int): BigInt? = overrides?.get(literal)

    fun sourceMagnitude(literal: Int): ULong {
        val weight = sourceWeights[Lit.variable(literal)]
        return if (weight < 0L) 0uL - weight.toULong() else weight.toULong()
    }

    operator fun get(literal: Int): BigInt =
        changedWeight(literal) ?: exactSourceMagnitude(sourceMagnitude(literal))

    fun update(literal: Int, residual: BigInt) {
        if (residual == BIG_ZERO) {
            overrides?.let {
                if (it.remove(literal) && it.isEmpty()) overrides = null
            }
            val source = sourceSofts
            val variable = Lit.variable(literal)
            if (source != null && variable < sourceWeights.size) {
                source.remove(variable)
            } else {
                val retired = spent ?: IntHashSet().also { spent = it }
                retired.add(literal)
            }
        } else {
            store(literal, residual)
        }
    }

    fun cursor(compact: Boolean = false): Cursor = Cursor(compact)

    inner class Cursor(compact: Boolean) {
        private var source = sourceSofts?.cursor(compact)
        private val retired = spent.takeIf { compact }
        private var index = 0
        private var write = 0
        var literal: Int = Lit.NONE
            private set

        fun next(): Int {
            check(advance() && literal != Lit.NONE)
            return literal
        }

        fun advance(): Boolean {
            val sourceCursor = source
            if (sourceCursor != null && sourceCursor.advance()) {
                literal = sourceCursor.literal
                return true
            }
            source = null
            if (index >= literals.size) {
                if (retired != null) {
                    literals.truncateTo(write)
                    if (write <= index / 4) literals.trim()
                    spent = null
                }
                return false
            }
            literal = literals[index++]
            if (retired != null) {
                if (literal in retired) {
                    literal = Lit.NONE
                } else {
                    literals[write++] = literal
                }
            }
            return true
        }
    }

    private fun store(literal: Int, weight: BigInt) {
        val changed = overrides ?: MutableIntObjectMap<BigInt>().also { overrides = it }
        changed.put(literal, weight)
    }
}
