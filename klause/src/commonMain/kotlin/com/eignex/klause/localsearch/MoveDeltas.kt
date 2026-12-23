package com.eignex.klause.localsearch

import com.eignex.klause.solution.Move
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap

// Marks a compound in the packed lane; a packed primitive move sets at most one of these bits.
private const val COMPOUND_BITS: Long = 3L shl 62
private const val HASH_MULTIPLIER: Long = -0x61c8864680b583ebL

// Score change of each candidate graded for one assignment, in grading order. Primitive moves are held in the
// packed form of MoveSink and storage outlives clear, so grading a candidate allocates nothing once it has grown.
internal class MoveDeltas {
    private val packed = LongArrayList()
    private val operands = LongArrayList()
    private val compounds = ArrayList<Move.Compound>()
    private var deltas = DoubleArray(MOVE_DELTAS_INITIAL_ENTRIES)

    // Entries whose moves share a hash are chained from the latest to the first.
    private val latest = MutableLongIntMap()
    private val earlier = IntArrayList()

    val size: Int get() = packed.size

    // Score change of entry, or NaN while it is ungraded.
    operator fun get(entry: Int): Double = deltas[entry]

    operator fun set(entry: Int, delta: Double) {
        deltas[entry] = delta
    }

    // The entry of move, added ungraded when absent.
    fun entryOf(move: Move): Int = when (move) {
        is Move.BoolFlip -> entryOf(MoveSink.encodeBoolFlip(move.varId), 0L, null)
        is Move.IntSet -> entryOf(MoveSink.encodeIntSet(move.varId), move.newValue, null)
        is Move.RealSet -> entryOf(MoveSink.encodeRealSet(move.varId), move.newValue.toRawBits(), null)
        is Move.Compound -> entryOf(COMPOUND_BITS, move.hashCode().toLong(), move)
    }

    private fun entryOf(key: Long, operand: Long, compound: Move.Compound?): Int {
        val hash = key * HASH_MULTIPLIER + operand
        val head = latest.getOrDefault(hash, -1)
        var entry = head
        while (entry >= 0) {
            val same = if (compound == null) packed[entry] == key && operands[entry] == operand
            else compoundAt(entry) == compound
            if (same) return entry
            entry = earlier[entry]
        }
        val added = size
        if (added == deltas.size) deltas = deltas.copyOf(2 * added)
        deltas[added] = Double.NaN
        // A compound keeps its index in the bits a primitive move uses for its variable.
        packed.add(if (compound == null) key else key or compounds.size.toLong())
        operands.add(operand)
        if (compound != null) compounds.add(compound)
        earlier.add(head)
        latest.put(hash, added)
        return added
    }

    fun moveAt(entry: Int): Move = compoundAt(entry) ?: MoveSink.decode(packed[entry], operands[entry])

    private fun compoundAt(entry: Int): Move.Compound? {
        val key = packed[entry]
        return if (key and COMPOUND_BITS == COMPOUND_BITS) compounds[(key xor COMPOUND_BITS).toInt()] else null
    }

    fun clear() {
        if (size == 0) return
        packed.clear()
        operands.clear()
        compounds.clear()
        latest.clear()
        earlier.clear()
    }
}
