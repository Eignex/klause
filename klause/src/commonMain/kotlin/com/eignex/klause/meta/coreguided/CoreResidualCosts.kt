package com.eignex.klause.meta.coreguided

import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf

internal class CoreResidualCosts(private val sourceWeights: LongArray) {
    val literals = IntArrayList()
    private val overrides = MutableIntObjectMap<BigInt>()
    private var spent = 0
    val size: Int get() = literals.size - spent

    fun addSource(literal: Int) {
        literals.add(literal)
    }

    fun addAuxiliary(literal: Int, weight: BigInt) {
        literals.add(literal)
        overrides.put(literal, weight)
    }

    operator fun get(literal: Int): BigInt =
        overrides[literal] ?: bigIntOf(sourceWeights[Lit.variable(literal)]).abs()

    fun update(literal: Int, residual: BigInt) {
        overrides.put(literal, residual)
        if (residual == BIG_ZERO) spent++
    }

    // The following maximum scan compacts spent costs without changing insertion order.
    fun forgetSpent(literal: Int) {
        overrides.remove(literal)
    }

    fun compact(size: Int) {
        literals.truncateTo(size)
        spent = 0
    }
}
