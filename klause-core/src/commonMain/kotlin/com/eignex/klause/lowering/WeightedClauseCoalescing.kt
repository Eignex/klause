@file:Suppress("MatchingDeclarationName")

package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableLongIntMap

@InternalKlauseApi
class CoalescedWeightedClauses(
    val softLiterals: Array<IntArray>,
    val softWeights: LongArray,
    val changed: Boolean,
)

// Groups equal normalized soft clauses and sums their weights exactly, emitting a finalized
// chunk whenever adding into the active accumulator would overflow a signed 64-bit word.
@InternalKlauseApi
class WeightedClauseAccumulator(initialCapacity: Int = 0) {
    private val literalsOut = ArrayList<IntArray>(initialCapacity)
    private val weightsOut = LongArrayList(initialCapacity)
    private val unitSlot = MutableIntIntMap()
    private val binarySlot = MutableLongIntMap()
    private val longHead = MutableIntIntMap()
    private val longNext = IntArrayList(initialCapacity)
    private var mergedAny = false

    fun addNormalized(literals: IntArray, weight: Long, cancellation: ExecutionControl): Boolean {
        require(weight >= 0L) { "weighted clause penalty must be non-negative: $weight" }
        if (weight == 0L) return true
        if (cancellation.stoppedAfter(literals.size.toLong().coerceAtLeast(1L))) return false
        val existing = when (literals.size) {
            1 -> unitSlot.getOrDefault(literals[0], -1)
            2 -> binarySlot.getOrDefault(binaryKey(literals[0], literals[1]), -1)
            else -> findLongClause(literals, clauseHash(literals), cancellation) ?: return false
        }
        if (existing >= 0) {
            mergeWeight(existing, weight)
        } else {
            appendClause(literals, weight)
        }
        return true
    }

    fun build(): CoalescedWeightedClauses = CoalescedWeightedClauses(
        literalsOut.toTypedArray(),
        weightsOut.toLongArray(),
        changed = mergedAny,
    )

    private fun mergeWeight(slot: Int, weight: Long) {
        val current = weightsOut[slot]
        if (weight <= Long.MAX_VALUE - current) {
            weightsOut[slot] = current + weight
            mergedAny = true
            return
        }
        // Keep the smaller weight in the indexed slot so subsequent small weights can still merge,
        // and emit the larger weight (>= 2^62) as a finalized chunk outside the lookup table.
        val large: Long
        val small: Long
        if (weight >= current) {
            large = weight
            small = current
        } else {
            large = current
            small = weight
        }
        weightsOut[slot] = small
        literalsOut.add(literalsOut[slot])
        weightsOut.add(large)
        longNext.add(-1)
    }

    private fun appendClause(literals: IntArray, weight: Long) {
        val slot = literalsOut.size
        literalsOut.add(literals)
        weightsOut.add(weight)
        when (literals.size) {
            1 -> {
                longNext.add(-1)
                unitSlot.put(literals[0], slot)
            }

            2 -> {
                longNext.add(-1)
                binarySlot.put(binaryKey(literals[0], literals[1]), slot)
            }

            else -> {
                val hash = clauseHash(literals)
                longNext.add(longHead.getOrDefault(hash, -1))
                longHead.put(hash, slot)
            }
        }
    }

    private fun findLongClause(literals: IntArray, hash: Int, cancellation: ExecutionControl): Int? {
        var slot = longHead.getOrDefault(hash, -1)
        while (slot >= 0) {
            if (cancellation.stoppedAfter(literals.size.toLong())) return null
            val candidate = literalsOut[slot]
            if (candidate.size == literals.size && candidate.contentEquals(literals)) return slot
            slot = longNext[slot]
        }
        return -1
    }
}

@InternalKlauseApi
fun coalesceWeightedClauses(
    softLiterals: Array<IntArray>,
    softWeights: LongArray,
    cancellation: ExecutionControl,
): CoalescedWeightedClauses? {
    if (cancellation()) return null
    val accumulator = WeightedClauseAccumulator(softWeights.size)
    var dropped = false
    for (index in softWeights.indices) {
        val weight = softWeights[index]
        require(weight >= 0L) { "weighted clause penalty must be non-negative: $weight" }
        if (weight == 0L) {
            dropped = true
            continue
        }
        val raw = softLiterals[index]
        if (cancellation.stoppedAfter(raw.size.toLong().coerceAtLeast(1L))) return null
        val normalized = Lit.distinctOrNull(raw)
        if (normalized == null) {
            dropped = true
            continue
        }
        if (normalized !== raw) dropped = true
        if (!accumulator.addNormalized(normalized, weight, cancellation)) return null
    }
    if (cancellation()) return null
    val result = accumulator.build()
    return if (dropped && !result.changed) {
        CoalescedWeightedClauses(result.softLiterals, result.softWeights, changed = true)
    } else {
        result
    }
}

internal fun binaryKey(first: Int, second: Int): Long =
    (first.toLong() shl Int.SIZE_BITS) or (second.toLong() and 0xFFFF_FFFFL)

private fun clauseHash(literals: IntArray): Int {
    var h = literals.size * HASH_MIX
    for (lit in literals) {
        h = (h xor lit) * HASH_MIX
        h = h xor (h ushr 16)
    }
    return h
}

private const val HASH_MIX: Int = 0x9E3779B9.toInt()
