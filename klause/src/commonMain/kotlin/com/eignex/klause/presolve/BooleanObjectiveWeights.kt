package com.eignex.klause.presolve

import com.eignex.klause.solver.objective.LinearObjective

internal fun booleanObjectiveWeights(objective: LinearObjective): Map<Int, Long> {
    val weights = objective.boolWeightValues
    val count = weights.count { it != 0L }
    return if (count == 0) emptyMap() else BooleanObjectiveWeights(weights, count)
}

// Each context borrows its objective's owned weights, including in protection-only preparation.
private class BooleanObjectiveWeights(private val weights: LongArray, override val size: Int) :
    AbstractMap<Int, Long>() {

    override fun containsKey(key: Int): Boolean = key in weights.indices && weights[key] != 0L

    override fun get(key: Int): Long? = if (containsKey(key)) weights[key] else null

    override val keys: Set<Int> = object : AbstractSet<Int>() {
        override val size: Int get() = this@BooleanObjectiveWeights.size
        override fun contains(element: Int): Boolean = containsKey(element)
        override fun iterator(): Iterator<Int> = variableIterator()
    }

    override val entries: Set<Map.Entry<Int, Long>> = object : AbstractSet<Map.Entry<Int, Long>>() {
        override val size: Int get() = this@BooleanObjectiveWeights.size

        override fun contains(element: Map.Entry<Int, Long>): Boolean {
            val entry: Map.Entry<*, *> = element
            val variable = entry.key as? Int ?: return false
            val weight = entry.value as? Long ?: return false
            return get(variable) == weight
        }

        override fun iterator(): Iterator<Map.Entry<Int, Long>> {
            val variables = variableIterator()
            return object : Iterator<Map.Entry<Int, Long>> {
                override fun hasNext(): Boolean = variables.hasNext()
                override fun next(): Map.Entry<Int, Long> {
                    val variable = variables.nextInt()
                    return WeightEntry(variable, weights[variable])
                }
            }
        }
    }

    private fun variableIterator(): IntIterator = object : IntIterator() {
        private var next = nextNonzero(0)

        override fun hasNext(): Boolean = next < weights.size

        override fun nextInt(): Int {
            if (!hasNext()) throw NoSuchElementException()
            val variable = next
            next = nextNonzero(variable + 1)
            return variable
        }

        private fun nextNonzero(start: Int): Int {
            var variable = start
            while (variable < weights.size && weights[variable] == 0L) variable++
            return variable
        }
    }

    private class WeightEntry(override val key: Int, override val value: Long) : Map.Entry<Int, Long> {
        override fun equals(other: Any?): Boolean = other is Map.Entry<*, *> && key == other.key && value == other.value
        override fun hashCode(): Int = key.hashCode() xor value.hashCode()
        override fun toString(): String = "$key=$value"
    }
}
