package com.eignex.klause.formats.opb

import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.plus

// Collect each degree before reducing it so duplicate coefficients and shorter products
// from the preceding degree participate in the same exact sum.
internal class OpbProducts(private val cancellation: ExecutionControl) {
    private val levels = HashMap<Int, MutableMap<Product, BigInt>>()

    fun add(terms: List<OpbTerm>): Boolean {
        for ((coefficient, literals) in terms) {
            if (cancellation.stoppedAfter(literals.size.toLong().coerceAtLeast(1L))) return false
            if (coefficient == BIG_ZERO) continue
            val key = normalized(literals) ?: continue
            accumulate(key, coefficient)
        }
        return true
    }

    private fun accumulate(literals: IntArray, weight: BigInt) {
        val level = levels.getOrPut(literals.size) { linkedMapOf() }
        val product = Product(literals)
        level[product] = (level[product] ?: BIG_ZERO) + weight
    }

    fun reduce(): List<OpbTerm>? {
        val result = ArrayList<OpbTerm>()
        for (degree in (levels.keys.maxOrNull() ?: 0) downTo 0) {
            val level = levels.remove(degree) ?: continue
            for ((product, weight) in level) {
                if (cancellation.stoppedAfter(degree.toLong().coerceAtLeast(1L))) return null
                if (weight == BIG_ZERO) continue
                val literals = product.literals
                val split = if (degree > 1 && level.size > 1) product.complement(level, weight) else -1
                if (split < 0) {
                    result += OpbTerm(weight, literals)
                } else {
                    val common = IntArray(degree - 1) { literals[if (it < split) it else it + 1] }
                    accumulate(common, weight)
                }
            }
        }
        return result
    }

    private fun normalized(literals: IntArray): IntArray? {
        if (literals.size < 2) return literals
        val sorted = literals.sortedArray()
        var size = 1
        for (i in 1 until sorted.size) {
            val literal = sorted[i]
            val previous = sorted[size - 1]
            if (literal == previous) continue
            if (literal == Lit.negate(previous)) return null
            sorted[size++] = literal
        }
        return if (size == sorted.size) sorted else sorted.copyOf(size)
    }

    // Flipping one polarity preserves the order of distinct variables. Update its contribution
    // to the array hash in constant time per probe, then compare the literals on a hash hit.
    private class Product(
        val literals: IntArray,
        private val hash: Int = literals.contentHashCode(),
        private val flip: Int = -1,
    ) {
        fun complement(level: MutableMap<Product, BigInt>, weight: BigInt): Int {
            var place = 1
            for (index in literals.indices.reversed()) {
                val delta = if (Lit.isPositive(literals[index])) place else -place
                val other = Product(literals, hash + delta, index)
                if (level[other] == weight) {
                    level[other] = BIG_ZERO
                    level[this] = BIG_ZERO
                    return index
                }
                place *= 31
            }
            return -1
        }

        private fun literal(index: Int): Int = if (index == flip) Lit.negate(literals[index]) else literals[index]

        override fun hashCode(): Int = hash

        override fun equals(other: Any?): Boolean = other is Product && hash == other.hash &&
            literals.size == other.literals.size && literals.indices.all { literal(it) == other.literal(it) }
    }
}
