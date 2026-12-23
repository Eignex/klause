package com.eignex.klause.propagation

import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact

internal class SharedPb private constructor(
    val compactWeights: LongArray?,
    val compactDegree: Long,
    val exactWeights: Array<BigInt>?,
    val exactDegree: BigInt?,
) {
    val payloadBytes: Long
        get() = compactWeights?.let { OBJECT_BYTES + it.size.toLong() * Long.SIZE_BYTES }
            ?: run {
                val weights = checkNotNull(exactWeights)
                val degree = checkNotNull(exactDegree)
                var bytes = OBJECT_BYTES + weights.size.toLong() * Long.SIZE_BYTES +
                    BIG_INT_OVERHEAD + (degree.magnitudeBitLength().toLong() + 7) / 8
                for (w in weights) bytes += BIG_INT_OVERHEAD + (w.magnitudeBitLength().toLong() + 7) / 8
                bytes
            }

    companion object {
        private const val OBJECT_BYTES = 48L
        private const val BIG_INT_OVERHEAD = 32L

        fun compact(weights: LongArray, degree: Long): SharedPb = SharedPb(weights, degree, null, null)
        fun exact(weights: Array<BigInt>, degree: BigInt): SharedPb = SharedPb(null, 0L, weights, degree)
    }
}

/**
 * A learned nogood in a session-portable form, for sharing across arms of one `Problem`. Order-literal atoms are
 * allocated lazily per session, so their ids differ between sessions: Boolean literals travel as-is and each atom
 * travels as `(intVar, kind, threshold, sign)`, re-allocated by [PropagationSession.importClause]. A learned
 * pseudo-Boolean row carries its Boolean literals with weights and degree.
 */
class SharedClause internal constructor(
    internal val boolLits: IntArray,
    internal val atomQuads: LongArray,
    internal val lbd: Int,
    internal val key: Long = contentKey(LongArray(boolLits.size + atomQuads.size / QUAD) { i ->
        if (i < boolLits.size) boolLits[i].toLong() else {
            val q = (i - boolLits.size) * QUAD
            atomToken(atomQuads[q], atomQuads[q + 1], atomQuads[q + 2], atomQuads[q + 3])
        }
    }),
    internal val pb: SharedPb? = null,
) {
    internal val payloadBytes: Long
        get() = boolLits.size.toLong() * Int.SIZE_BYTES +
            atomQuads.size.toLong() * Long.SIZE_BYTES +
            (pb?.payloadBytes ?: 0L)

    internal companion object {
        const val QUAD = 4
        private const val SEED = 1_125_899_906_842_597L
        private const val PB_SEED = -3_750_763_034_362_895_579L
        private const val MULT = 31L
        private const val MIX_GAMMA = -7_046_029_254_386_353_131L

        fun atomToken(variable: Long, kind: Long, threshold: Long, sign: Long): Long =
            (variable shl 40) xor (kind shl 36) xor (threshold shl 4) xor sign

        fun contentKey(tokens: LongArray, size: Int = tokens.size): Long {
            tokens.sort(0, size)
            var hash = SEED
            for (i in 0 until size) hash = hash * MULT + tokens[i]
            return hash
        }

        fun pbTermToken(lit: Int, weight: Long): Long =
            mix64(lit.toLong() * MIX_GAMMA xor mix64(weight))

        fun pbTermToken(lit: Int, weight: BigInt): Long =
            mix64(lit.toLong() * MIX_GAMMA xor mix64(bigIntScalarHash(weight)))

        fun pbContentKey(tokens: LongArray, size: Int, degree: Long): Long {
            tokens.sort(0, size)
            var hash = PB_SEED * MULT + degree
            for (i in 0 until size) hash = hash * MULT + tokens[i]
            return hash
        }

        fun pbContentKey(tokens: LongArray, size: Int, degree: BigInt): Long {
            tokens.sort(0, size)
            var hash = PB_SEED * MULT + bigIntScalarHash(degree)
            for (i in 0 until size) hash = hash * MULT + tokens[i]
            return hash
        }

        fun compactPb(
            literals: IntArray,
            weights: LongArray,
            degree: Long,
            lbd: Int,
            key: Long? = null,
        ): SharedClause {
            val resolvedKey = key ?: pbContentKey(
                LongArray(literals.size) { pbTermToken(literals[it], weights[it]) },
                literals.size,
                degree,
            )
            return SharedClause(literals, emptyLongArray(), lbd, resolvedKey, SharedPb.compact(weights, degree))
        }

        fun exactPb(
            literals: IntArray,
            weights: Array<BigInt>,
            degree: BigInt,
            lbd: Int,
            key: Long? = null,
        ): SharedClause {
            val resolvedKey = key ?: pbContentKey(
                LongArray(literals.size) { pbTermToken(literals[it], weights[it]) },
                literals.size,
                degree,
            )
            return SharedClause(literals, emptyLongArray(), lbd, resolvedKey, SharedPb.exact(weights, degree))
        }

        private fun bigIntScalarHash(value: BigInt): Long =
            if (value.fitsLong()) value.toLongExact()
            else mix64((value.magnitudeBitLength().toLong() shl 32) xor value.hashCode().toLong())

        private fun mix64(value: Long): Long {
            var z = value
            z = (z xor (z ushr 30)) * -4_658_895_280_553_007_687L
            z = (z xor (z ushr 27)) * -7_723_592_293_110_705_685L
            return z xor (z ushr 31)
        }
    }
}

/**
 * Clause sharing at restart boundaries, where an imported clause's literals are not all false. `null` on
 * [com.eignex.klause.backtrack.BacktrackParams.clauseExchange] means no sharing.
 */
interface ClauseExchange {
    /** Import nogoods published since this arm last looked and export its new glue, at a level-0 restart. */
    fun onRestart(session: PropagationSession)

    /**
     * Import at the post-seed root before traversal. A fresh session needs the whole current pool, including its
     * own clauses from earlier sessions; a retained session keeps its learned store and duplicate suppression.
     */
    fun onSearchStart(session: PropagationSession) {}

    /**
     * Export-only hook for a search that ends off a restart boundary, such as a
     * [com.eignex.klause.backtrack.BacktrackParams.cancellation] slice. The trail may not be at root, so it must
     * not import: an imported clause's literals could all be false mid-search.
     */
    fun onSearchEnd(session: PropagationSession) {}

    /** Observe retained state at a cooperative pause without exchanging clauses or draining use credit. */
    fun onSearchPause(session: PropagationSession) {}

    /** Release worker-private exchange state when the owning search is retired, after its final use drain.
     *  [onSearchEnd] and [onSearchPause] retain that state for resumption. */
    fun onSearchClose(session: PropagationSession) {}

    /** Publish a globally valid nogood, such as an LP Farkas certificate, bypassing the LBD glue filter. */
    fun publishGlobal(clause: SharedClause) {}
}

internal fun exportCompactPbRow(
    literals: IntArray,
    weights: LongArray,
    degree: Long,
    limit: Long,
    lbd: Int,
    maxLen: Int,
    tokens: LongArray,
    alreadyShared: ((Long) -> Boolean?)?,
    out: MutableList<SharedClause>,
): Boolean {
    val n = literals.size
    if (n == 0 || maxLen <= 0) return true
    if (n <= maxLen) {
        for (k in 0 until n) tokens[k] = SharedClause.pbTermToken(literals[k], weights[k])
        val key = SharedClause.pbContentKey(tokens, n, degree)
        if (alreadyShared != null) {
            when (alreadyShared(key)) {
                true -> return true
                null -> return false
                false -> Unit
            }
        }
        out.add(SharedClause.compactPb(literals.copyOf(), weights.copyOf(), degree, lbd, key))
        return true
    }
    if (limit < 0L) return true
    // Weights are sorted descending; the shortest prefix exceeding `limit` implies the disjunction of its literals.
    var sum = 0L
    var projected = 0
    for (k in 0 until maxLen) {
        val w = weights[k]
        if (w < 0L) return true
        if (sum > limit - w) {
            projected = k + 1
            break
        }
        sum += w
    }
    if (projected == 0) return true
    for (k in 0 until projected) tokens[k] = literals[k].toLong()
    val key = SharedClause.contentKey(tokens, projected)
    if (alreadyShared != null) {
        when (alreadyShared(key)) {
            true -> return true
            null -> return false
            false -> Unit
        }
    }
    out.add(SharedClause(literals.copyOf(projected), emptyLongArray(), minOf(lbd, projected), key))
    return true
}

internal fun exportExactPbRow(
    literals: IntArray,
    weights: Array<BigInt>,
    degree: BigInt,
    limit: BigInt,
    lbd: Int,
    maxLen: Int,
    tokens: LongArray,
    alreadyShared: ((Long) -> Boolean?)?,
    out: MutableList<SharedClause>,
): Boolean {
    val n = literals.size
    if (n == 0 || maxLen <= 0) return true
    if (n <= maxLen) {
        for (k in 0 until n) tokens[k] = SharedClause.pbTermToken(literals[k], weights[k])
        val key = SharedClause.pbContentKey(tokens, n, degree)
        if (alreadyShared != null) {
            when (alreadyShared(key)) {
                true -> return true
                null -> return false
                false -> Unit
            }
        }
        out.add(SharedClause.exactPb(literals.copyOf(), weights.copyOf(), degree, lbd, key))
        return true
    }
    if (limit < BIG_ZERO) return true
    var sum = BIG_ZERO
    var projected = 0
    for (k in 0 until maxLen) {
        sum += weights[k]
        if (sum > limit) {
            projected = k + 1
            break
        }
    }
    if (projected == 0) return true
    for (k in 0 until projected) tokens[k] = literals[k].toLong()
    val key = SharedClause.contentKey(tokens, projected)
    if (alreadyShared != null) {
        when (alreadyShared(key)) {
            true -> return true
            null -> return false
            false -> Unit
        }
    }
    out.add(SharedClause(literals.copyOf(projected), emptyLongArray(), minOf(lbd, projected), key))
    return true
}
