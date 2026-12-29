package com.eignex.klause.ir

import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.sortedKeys

// The compact model contains the active source ids in ascending order, then its private
// definitions. Missing source ids are independent decisions, never definition slots.
internal class BooleanSourceLayout private constructor(
    val declared: Int,
    private val sourceIds: IntArray,
) {
    val active: Int get() = sourceIds.size
    val free: Int get() = declared - active

    fun sourceId(column: Int): Int = sourceIds[column]

    fun column(id: Int): Int {
        require(id in 0 until declared) { "Boolean variable $id outside [0, $declared)" }
        return sourceIds.binarySearchInt(id)
    }

    fun literal(literal: Int): Int {
        val column = column(Lit.variable(literal))
        check(column >= 0)
        return Lit.make(column, Lit.isPositive(literal))
    }

    fun literals(literals: IntArray): IntArray = IntArray(literals.size) { literal(literals[it]) }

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

internal class NumberedBooleanProblem(
    val compact: Problem,
    val layout: BooleanSourceLayout,
) : Problem(
    compact.numBoolVars, compact.numIntVars, compact.declaredIntDomains, compact.factors,
    settings = compact.settings, semantics = compact.semantics, skipFactorValidation = true,
) {
    init {
        require(compact.numIntVars == 0 && compact.numRealVars == 0 && compact.numBoolVars >= layout.active)
    }
}
