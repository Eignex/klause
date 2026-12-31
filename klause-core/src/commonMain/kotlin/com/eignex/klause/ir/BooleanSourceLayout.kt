package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.sortedKeys

// The compact model contains the active source ids in ascending order, then its private
// definitions. Missing source ids are independent decisions, never definition slots.
@InternalKlauseApi
class BooleanSourceLayout private constructor(
    val declared: Int,
    private val sourceIds: IntArray?,
) {
    val active: Int get() = sourceIds?.size ?: declared
    val free: Int get() = declared - active

    fun sourceId(column: Int): Int = sourceIds?.get(column) ?: column

    fun column(id: Int): Int {
        require(id in 0 until declared) { "Boolean variable $id outside [0, $declared)" }
        return sourceIds?.binarySearchInt(id) ?: id
    }

    fun literal(literal: Int): Int {
        val column = column(Lit.variable(literal))
        check(column >= 0)
        return Lit.make(column, Lit.isPositive(literal))
    }

    fun literals(literals: IntArray): IntArray = IntArray(literals.size) { literal(literals[it]) }

    fun including(ids: IntArray?): BooleanSourceLayout {
        if (ids == null) return BooleanSourceLayout(declared, null)
        if (ids.all { column(it) >= 0 }) return this
        val builder = Builder(declared)
        for (id in checkNotNull(sourceIds)) builder.include(id)
        for (id in ids) builder.include(id)
        return builder.build() ?: BooleanSourceLayout(declared, null)
    }

    @InternalKlauseApi
    class Builder(private val declared: Int) {
        private val words = MutableIntLongMap()
        private var size = 0

        init {
            require(declared in 0..Lit.MAX_BOOL_VARS) { "Boolean variable count out of range: $declared" }
        }

        fun include(id: Int) {
            require(id in 0 until declared) { "Boolean variable $id outside [0, $declared)" }
            if (size == declared) return
            val key = id / Long.SIZE_BITS
            val mask = 1L shl (id % Long.SIZE_BITS)
            val word = words.getOrDefault(key, 0L)
            if ((word and mask) == 0L) {
                words.put(key, word or mask)
                size++
            }
        }

        fun includeLiterals(literals: IntArray) {
            for (literal in literals) include(Lit.variable(literal))
        }

        fun build(): BooleanSourceLayout? {
            if (size == declared) return null
            val ids = IntArray(size)
            var next = 0
            for (key in words.sortedKeys()) {
                var bits = words.getOrDefault(key, 0L)
                while (bits != 0L) {
                    ids[next++] = key * Long.SIZE_BITS + bits.countTrailingZeroBits()
                    bits = bits and (bits - 1L)
                }
            }
            return BooleanSourceLayout(declared, ids)
        }
    }
}
