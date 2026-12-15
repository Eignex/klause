package com.eignex.klause.presolve

import com.eignex.klause.solver.objective.LinearObjective

internal fun booleanObjectiveWeights(objective: LinearObjective): Map<Int, Long> {
    val weights = objective.boolWeightValues
    var count = 0
    var hasPositiveWeight = false
    for (weight in weights) {
        if (weight != 0L) count++
        if (weight > 0L) hasPositiveWeight = true
    }
    if (count == 0) return emptyMap()
    val variables = IntArray(count)
    var index = 0
    for (variable in weights.indices) {
        if (weights[variable] != 0L) variables[index++] = variable
    }
    return BooleanObjectiveWeights(weights, variables, hasPositiveWeight) { it }
}

internal fun Map<Int, Long>.hasPositiveBooleanWeight(visit: () -> Boolean): Boolean {
    if (this is BooleanObjectiveWeights<*>) return visit() && hasPositiveWeight
    for (weight in values) {
        if (!visit()) return false
        if (weight > 0L) return true
    }
    return false
}

private fun interface BoxWeight<out V> {
    fun box(weight: Long): V
}

// Each context borrows its objective's owned weights, including in protection-only preparation.
// A generic value lets widened Map callers supply defaults outside the weight type.
private class BooleanObjectiveWeights<V : Any>(
    private val weights: LongArray,
    private val variables: IntArray,
    val hasPositiveWeight: Boolean,
    private val boxWeight: BoxWeight<V>,
) : AbstractMap<Int, V>() {

    override val size: Int get() = variables.size

    override fun containsKey(key: Int): Boolean = key in weights.indices && weights[key] != 0L

    override fun get(key: Int): V? = if (containsKey(key)) boxWeight.box(weights[key]) else null

    override val keys: Set<Int> = object : AbstractSet<Int>() {
        override val size: Int get() = this@BooleanObjectiveWeights.size
        override fun contains(element: Int): Boolean = containsKey(element)
        override fun iterator(): Iterator<Int> = variables.iterator()
    }

    override val entries: Set<Map.Entry<Int, V>> = object : AbstractSet<Map.Entry<Int, V>>() {
        override val size: Int get() = this@BooleanObjectiveWeights.size

        override fun contains(element: Map.Entry<Int, V>): Boolean {
            val entry: Map.Entry<*, *> = element
            val key = entry.key
            return key is Int && get(key)?.equals(element.value) == true
        }

        override fun iterator(): Iterator<Map.Entry<Int, V>> {
            val keys = variables.iterator()
            return object : Iterator<Map.Entry<Int, V>> {
                override fun hasNext(): Boolean = keys.hasNext()
                override fun next(): Map.Entry<Int, V> {
                    val variable = keys.nextInt()
                    return WeightEntry(variable, boxWeight.box(weights[variable]))
                }
            }
        }
    }

    private class WeightEntry<V : Any>(override val key: Int, override val value: V) : Map.Entry<Int, V> {
        override fun equals(other: Any?): Boolean = other is Map.Entry<*, *> && key == other.key && value == other.value
        override fun hashCode(): Int = key.hashCode() xor value.hashCode()
        override fun toString(): String = "$key=$value"
    }
}
