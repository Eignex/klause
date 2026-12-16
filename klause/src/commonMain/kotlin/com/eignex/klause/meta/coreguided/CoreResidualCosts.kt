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

internal class CoreResidualCosts(private val sourceWeights: LongArray) {
    val literals = IntArrayList()
    private var overrides: MutableIntObjectMap<BigInt>? = null
    private var spent: IntHashSet? = null
    val size: Int get() = literals.size - (spent?.size ?: 0)

    fun addSource(literal: Int) {
        literals.add(literal)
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
            val retired = spent ?: IntHashSet().also { spent = it }
            retired.add(literal)
        } else {
            store(literal, residual)
        }
    }

    // The following maximum scan compacts spent costs without changing insertion order.
    fun isSpent(literal: Int): Boolean = spent?.contains(literal) == true

    fun compact(size: Int) {
        val previousSize = literals.size
        literals.truncateTo(size)
        if (size <= previousSize / 4) literals.trim()
        spent = null
    }

    private fun store(literal: Int, weight: BigInt) {
        val changed = overrides ?: MutableIntObjectMap<BigInt>().also { overrides = it }
        changed.put(literal, weight)
    }
}
