package com.eignex.util.collections

import kotlin.random.Random

/**
 * Set over a bounded ID range with O(1) add/remove and O(1) uniform random sampling.
 * Removing a member swaps the last member into its place. Element IDs must be in `0 until capacity`.
 */
class IntSwapSet private constructor(
    private val elements: IntArrayList?,
    private val position: IntArray?,
    private val compact: CompactIntSwapSet?,
) : MutableIntSet, IntIndexedCollection {
    internal constructor(elements: IntArrayList, position: IntArray) : this(elements, position, null)

    /** Create an empty set for ids in `0 until capacity`. */
    constructor(capacity: Int) : this(IntArrayList(capacity.coerceAtLeast(8)), IntArray(capacity) { -1 })

    /** Factories for alternative storage layouts. */
    companion object {
        /**
         * Create an empty set with a packed membership index and member pages allocated as it fills.
         * Use this when the universe is large and only some of its IDs are present at any one time.
         */
        fun compact(capacity: Int): IntSwapSet {
            require(capacity >= 0)
            return IntSwapSet(null, null, CompactIntSwapSet(capacity))
        }
    }

    private val capacity = position?.size ?: checkNotNull(compact).capacity

    internal val primitiveCapacityBytesInternal: Long
        get() = compact?.primitiveCapacityBytes ?: checkNotNull(elements).primitiveCapacityBytesInternal +
            capacity.toLong() * Int.SIZE_BYTES

    override val size: Int get() = compact?.size ?: checkNotNull(elements).size

    override fun isEmpty(): Boolean = size == 0

    override operator fun contains(value: Int): Boolean =
        value in 0 until capacity && (compact?.contains(value) ?: (checkNotNull(position)[value] >= 0))

    override fun add(value: Int): Boolean {
        require(value in 0 until capacity) { "Value is outside the supported id range" }
        compact?.let { return it.add(value) }
        val positions = checkNotNull(position)
        if (positions[value] >= 0) return false
        val list = checkNotNull(elements)
        val index = list.size
        list.add(value, capacity)
        positions[value] = index
        return true
    }

    override fun remove(value: Int): Boolean {
        if (value !in 0 until capacity) return false
        compact?.let { return it.remove(value) }
        val positions = checkNotNull(position)
        val pos = positions[value]
        if (pos < 0) return false
        val list = checkNotNull(elements)
        val last = list[list.size - 1]
        list[pos] = last
        positions[last] = pos
        list.removeAtSwap(list.size - 1)
        positions[value] = -1
        return true
    }

    /** Member at dense position [index] (`0 until size`). */
    override operator fun get(index: Int): Int = compact?.get(index) ?: checkNotNull(elements)[index]

    /** A uniformly-random member. */
    fun random(rng: Random): Int = this[rng.nextInt(size)]

    override fun toIntArray(): IntArray = compact?.toIntArray() ?: checkNotNull(elements).toIntArray()

    /** Remove all elements. */
    override fun clear() {
        compact?.let {
            it.clear()
            return
        }
        val positions = checkNotNull(position)
        val list = checkNotNull(elements)
        for (i in 0 until list.size) positions[list[i]] = -1
        list.clear()
    }

    override fun forEach(action: IntConsumer) {
        forEach { action.accept(it) }
    }

    /** Invoke [action] for each member. */
    inline fun forEach(action: (Int) -> Unit) {
        for (i in 0 until size) action(this[i])
    }
}
