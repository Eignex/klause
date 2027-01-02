package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink
import com.eignex.klause.ir.structural.StructuralKeyBuilder

/**
 * A canonical identity for a constraint up to variable identity: same factor type, same constants
 * (coefficients, bounds, polarities), and the same multiset of variables — independent of internal
 * ordering — compare equal. [equals] / [hashCode] are structural and [compareTo] is a total order, so
 * keys serve as hash-bucket keys and can be sorted into a canonical multiset. Built with `StructuralKey.of`.
 */
class StructuralKey @InternalKlauseApi constructor(private val kind: FactorKind, private val payload: LongArray) :
    Comparable<StructuralKey> {

    override fun equals(other: Any?): Boolean =
        this === other || (other is StructuralKey && kind == other.kind && payload.contentEquals(other.payload))

    // Memoised because keys are hashed repeatedly across presolve rounds. `0` means not yet computed; a
    // key that genuinely hashes to 0 simply recomputes.
    private var cachedHash = 0

    override fun hashCode(): Int {
        var h = cachedHash
        if (h == 0) {
            h = 31 * kind.ordinal + payload.contentHashCode()
            cachedHash = h
        }
        return h
    }

    /** A stable, injective rendering (`kind:p0,p1,…`) for diagnostics; distinct keys render distinctly. */
    override fun toString(): String = "${kind.ordinal}:" + payload.joinToString(",")

    @InternalKlauseApi
    fun writeTo(sink: (Long) -> Unit) {
        sink(kind.ordinal.toLong())
        sink(payload.size.toLong())
        for (word in payload) sink(word)
    }

    override fun compareTo(other: StructuralKey): Int {
        if (kind != other.kind) return kind.ordinal - other.kind.ordinal
        val shared = minOf(payload.size, other.payload.size)
        for (i in 0 until shared) {
            if (payload[i] != other.payload[i]) return if (payload[i] < other.payload[i]) -1 else 1
        }
        return payload.size - other.payload.size
    }

    @InternalKlauseApi
    companion object {
        // Every variable-length segment is length-prefixed, so distinct factors never collide.
        fun of(kind: FactorKind, block: StructuralKeyBuilder.() -> Unit): StructuralKey =
            StructuralKey(kind, words(block))

        // A kindless fragment for StructuralKeyBuilder.words, so a factor builds the variable-independent
        // part of its key once instead of on every remapped copy symmetry refinement keys.
        fun words(block: StructuralKeyBuilder.() -> Unit): LongArray = StructuralKeyBuilder().apply(block).buildWords()
    }
}

@InternalKlauseApi
fun materializeKey(kind: FactorKind, expectedWords: Int = 0, build: (KeySink) -> Unit): StructuralKey =
    StructuralKey(kind, StructuralKeyBuilder(expectedWords).also(build).buildWords())
