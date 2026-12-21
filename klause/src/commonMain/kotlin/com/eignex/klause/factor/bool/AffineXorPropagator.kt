package com.eignex.klause.factor.bool

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.util.SharingMemoryObservation

internal class AffineXorPropagator(private val seed: AffineXorSeed) : InterruptiblePropagator {
    override val expensiveBake: Boolean = true

    internal class Cache(seed: AffineXorSeed) {
        val rows = LongArray(seed.localCount * seed.words)
        val reasons = LongArray(seed.localCount * seed.reasonWords)
        val rhs = IntArray(seed.localCount)
        val nonzeroWords = IntArray(seed.localCount)
        val facts = IntArray(seed.freeColumns + 1)
        val seen = IntArray(seed.localCount) { -1 }
        val query = LongArray(seed.words)
        val support = LongArray(seed.reasonWords)
        var value = 0
        var rank = 0
        var valid = false
        var queriedRank = -1
        var trailHead = 0
        var conflict: IntArray? = null
        var fires = 0L
        var resets = 0L
        var inserted = 0L
        var reductions = 0L
        var pins = 0L
        var conflicts = 0L
        var wideReasons = 0L
        var skippedExpressions = 0L
        val initializationWork = seed.initializationWork

        fun observations(): Map<String, Long> = mapOf(
            "Fires" to fires, "Resets" to resets, "InsertedRows" to inserted,
            "Reductions" to reductions, "Pins" to pins, "Conflicts" to conflicts,
            "WideReasons" to wideReasons, "InitializationWork" to initializationWork,
            "ExpressionRowsUpdated" to reductions, "ExpressionRowsSkipped" to skippedExpressions,
        )

        fun sharingMemory(sample: SharingMemoryObservation) {
            sample.owned(rows, rows.size.toLong() * Long.SIZE_BYTES, true)
            sample.owned(reasons, reasons.size.toLong() * Long.SIZE_BYTES, true)
            sample.owned(rhs, rhs.size.toLong() * Int.SIZE_BYTES, true)
            sample.owned(nonzeroWords, nonzeroWords.size.toLong() * Int.SIZE_BYTES, true)
            sample.owned(facts, facts.size.toLong() * Int.SIZE_BYTES, true)
            sample.owned(seen, seen.size.toLong() * Int.SIZE_BYTES, true)
            sample.owned(query, query.size.toLong() * Long.SIZE_BYTES, true)
            sample.owned(support, support.size.toLong() * Long.SIZE_BYTES, true)
        }
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.finiteWork.begin()
        state.finiteWork.checkNow()
        val cache = state.refPayload[factorId] as? Cache ?: run {
            repeat(seed.initializationWork.toInt()) { state.checkFiniteWork() }
            state.finiteWork.checkNow()
            Cache(seed).also { state.refPayload[factorId] = it }
        }
        cache.fires++
        cache.conflict = null
        // Every assigned fact used to eliminate a free coordinate is a premise
        // of the residual system. Rebuild if retraction removed any such fact.
        if (cache.valid) for (local in 0 until seed.localCount) {
            state.checkFiniteWork()
            val previous = cache.seen[local]
            val variable = seed.variables[local]
            if (previous != -1 && (!state.boolAssignedAt(variable) ||
                    previous != if (state.boolValueAt(variable)) 1 else 0)) {
                cache.valid = false
                break
            }
        }
        if (!cache.valid) reset(state, cache)
        for (local in 0 until seed.localCount) {
            state.checkFiniteWork()
            if (!ingestLocal(state, cache, local)) return false
        }
        return deducePins(state, cache)
    }

    // Trail-incremental entry point for in-place attached parity systems: when `cache.valid` holds
    // (undo marks it invalid on parity-variable retraction), scans only the newly pinned trail suffix.
    internal fun propagateIncremental(state: PropagationState, cache: Cache): Boolean {
        state.finiteWork.begin()
        state.finiteWork.checkNow()
        cache.fires++
        cache.conflict = null
        val trail = state.boolPinOrder
        if (!cache.valid) {
            reset(state, cache)
            for (local in 0 until seed.localCount) {
                state.checkFiniteWork()
                if (!ingestLocal(state, cache, local)) return false
            }
            cache.trailHead = trail.size
        } else {
            var cursor = cache.trailHead
            while (cursor < trail.size) {
                state.checkFiniteWork()
                val variable = trail[cursor++]
                val local = seed.localIndex(variable)
                if (local < 0) continue
                if (!ingestLocal(state, cache, local)) {
                    cache.trailHead = cursor
                    return false
                }
            }
            cache.trailHead = cursor
        }
        val consistent = deducePins(state, cache)
        cache.trailHead = trail.size
        return consistent
    }

    private fun ingestLocal(state: PropagationState, cache: Cache, local: Int): Boolean {
        val variable = seed.variables[local]
        if (seed.localCoordinates[local] == Int.MIN_VALUE || cache.seen[local] != -1 ||
            !state.boolAssignedAt(variable)) return true
        expression(state, cache, local)
        cache.value = cache.value xor if (state.boolValueAt(variable)) 1 else 0
        cache.facts[cache.rank] = variable
        cache.support[cache.rank ushr 6] = cache.support[cache.rank ushr 6] xor (1L shl (cache.rank and 63))
        if (!insert(state, cache)) {
            cache.conflicts++
            val width = reasonWidth(state, cache)
            if (width > 64) cache.wideReasons++
            cache.conflict = reason(state, cache, width)
            return false
        }
        cache.seen[local] = if (state.boolValueAt(variable)) 1 else 0
        return true
    }

    private fun deducePins(state: PropagationState, cache: Cache): Boolean {
        if (cache.queriedRank == cache.rank) return true
        for (local in 0 until seed.localCount) {
            state.checkFiniteWork()
            val variable = seed.variables[local]
            if (seed.localCoordinates[local] == Int.MIN_VALUE || state.boolAssignedAt(variable) ||
                cache.nonzeroWords[local] != 0) continue
            support(state, cache, local)
            val width = reasonWidth(state, cache)
            if (width > 64) cache.wideReasons++
            val explanation = reason(state, cache, width)
            val value = cache.rhs[local] != 0
            if (!state.pinBool(variable, value, explanation)) {
                cache.conflicts++
                return false
            }
            cache.seen[local] = if (value) 1 else 0
            cache.pins++
        }
        cache.queriedRank = cache.rank
        return true
    }

    override fun interrupted(state: PropagationState, factorId: Int) {
        // A partial row update cannot become the next fire's affine residual system.
        (state.refPayload[factorId] as? Cache)?.valid = false
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        (state.refPayload[factorId] as? Cache)?.conflict

    private fun reset(state: PropagationState, cache: Cache) {
        for (local in 0 until seed.localCount) {
            state.checkFiniteWork()
            cache.seen[local] = -1
            val coordinate = seed.localCoordinates[local]
            if (coordinate == Int.MIN_VALUE) continue
            val free = if (coordinate < 0) -coordinate - 1 else -1
            var nonzero = 0
            for (word in 0 until seed.words) {
                state.checkFiniteWork()
                val bits = if (coordinate >= 0) seed.dependencies[coordinate][word]
                else if (word == (free ushr 6)) 1L shl (free and 63) else 0L
                cache.rows[local * seed.words + word] = bits
                if (bits != 0L) nonzero++
            }
            for (word in 0 until seed.reasonWords) {
                state.checkFiniteWork()
                cache.reasons[local * seed.reasonWords + word] = 0L
            }
            cache.rhs[local] = if (coordinate >= 0) seed.rhs[coordinate] else 0
            cache.nonzeroWords[local] = nonzero
        }
        cache.rank = 0
        cache.queriedRank = -1
        cache.valid = true
        cache.resets++
    }

    private fun expression(state: PropagationState, cache: Cache, local: Int) {
        for (word in 0 until seed.words) {
            state.checkFiniteWork()
            cache.query[word] = cache.rows[local * seed.words + word]
        }
        support(state, cache, local)
        cache.value = cache.rhs[local]
    }

    private fun support(state: PropagationState, cache: Cache, local: Int) {
        for (word in 0 until seed.reasonWords) {
            state.checkFiniteWork()
            cache.support[word] = cache.reasons[local * seed.reasonWords + word]
        }
    }

    private fun insert(state: PropagationState, cache: Cache): Boolean {
        val column = firstColumn(state, cache)
        if (column < 0) return cache.value == 0
        state.checkFiniteWork()
        check(cache.rank < seed.freeColumns)
        cache.rank++
        cache.inserted++
        for (local in 0 until seed.localCount) {
            state.checkFiniteWork()
            if (seed.localCoordinates[local] == Int.MIN_VALUE) continue
            val offset = local * seed.words
            if (cache.rows[offset + (column ushr 6)] and (1L shl (column and 63)) == 0L) {
                cache.skippedExpressions++
                continue
            }
            var nonzero = 0
            for (word in 0 until seed.words) {
                state.checkFiniteWork()
                val bits = cache.rows[offset + word] xor cache.query[word]
                cache.rows[offset + word] = bits
                if (bits != 0L) nonzero++
            }
            for (word in 0 until seed.reasonWords) {
                state.checkFiniteWork()
                val index = local * seed.reasonWords + word
                cache.reasons[index] = cache.reasons[index] xor cache.support[word]
            }
            state.checkFiniteWork()
            cache.rhs[local] = cache.rhs[local] xor cache.value
            cache.nonzeroWords[local] = nonzero
            cache.reductions++
        }
        return true
    }

    private fun firstColumn(state: PropagationState, cache: Cache): Int {
        for (word in cache.query.indices) {
            state.checkFiniteWork()
            val bits = cache.query[word]
            if (bits != 0L) return word * 64 + bits.countTrailingZeroBits()
        }
        return -1
    }

    private fun reasonWidth(state: PropagationState, cache: Cache): Int {
        var count = 0
        for (bits in cache.support) {
            state.checkFiniteWork()
            count += bits.countOneBits()
        }
        return count
    }

    private fun reason(state: PropagationState, cache: Cache, width: Int): IntArray? {
        if (width == 0) return null
        repeat(width) { state.checkFiniteWork() }
        val result = IntArray(width)
        var next = 0
        for (word in cache.support.indices) {
            state.checkFiniteWork()
            var bits = cache.support[word]
            while (bits != 0L) {
                state.checkFiniteWork()
                val fact = word * 64 + bits.countTrailingZeroBits()
                val variable = cache.facts[fact]
                result[next++] = Lit.make(variable, !state.boolValueAt(variable))
                bits = bits and (bits - 1L)
            }
        }
        return result
    }
}
