package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.arrays.argsortByIntKey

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
            StructuralKeyBuilder().apply(block).build(kind)

        // A kindless fragment for StructuralKeyBuilder.words, so a factor builds the variable-independent
        // part of its key once instead of on every remapped copy symmetry refinement keys.
        fun words(block: StructuralKeyBuilder.() -> Unit): LongArray = StructuralKeyBuilder().apply(block).buildWords()
    }
}

// The factor-type discriminator of a `StructuralKey`; two keys of different kinds never compare equal.
@InternalKlauseApi
enum class FactorKind {
    CLAUSE,
    CARDINALITY,
    PSEUDO_BOOLEAN,
    XOR,
    LINEAR,
    REIFIED_PSEUDO_BOOLEAN,
    REIFIED_CARDINALITY,
    ALL_DIFFERENT,
    GLOBAL_CARDINALITY,
    NVALUE,
    INVERSE,
    SORT,
    ELEMENT,
    TABLE,
    MDD,
    CIRCUIT,
    CUMULATIVE,
    DIFFN,
    DISJUNCTIVE,
    ARRAY_MIN_MAX,
    PRODUCT,
    POWER,
    GAUSSIAN_XOR,
    LEX_LESS,
    INCREASING,
    SYMMETRY_HANDLING,
    OBJECTIVE_BOUND,
    COMPARISON_CLAUSE,
    ABS,
    GRID_ABS,
    EXACT_SEARCH_ROW,
    DIV_MOD,
    GRID_ARRAY_MIN_MAX,
    GRID_PRODUCT,
    GRID_POWER,
    REAL_FINITE_DOMAIN,
    ALL_DIFFERENT_TUPLES,
    EXACT_REAL_EQUALITY,
    ROOTED_TREE,
    REAL_FUNCTION,
    REIFIED,
    BIN_PACKING,
    CONFLICT_TABLE,
    BOX_PACKING,
    VALUE_PRECEDE_CHAIN,
}

// Payload builder for `StructuralKey.of`. Appends scalars and length-prefixed array segments into a
// primitive `long` buffer to avoid per-word boxing in symmetry refinement's inner loop.
@InternalKlauseApi
class StructuralKeyBuilder(expectedWords: Int = 0) {
    // Caller estimates avoid growth and a final copy peaking at roughly three times a large payload.
    private var buf = LongArray(expectedWords.coerceAtLeast(STRUCTURAL_KEY_INITIAL_CAPACITY))
    private var size = 0

    private fun reserve(entries: Int, wordsPerEntry: Int = 1) {
        val capacity = structuralKeyCapacity(buf.size, size, entries, wordsPerEntry)
        if (capacity > buf.size) buf = buf.copyOf(capacity)
    }

    private fun append(word: Long) {
        reserve(1)
        buf[size++] = word
    }

    fun int(value: Int) = append(value.toLong())

    fun long(value: Long) = append(value)

    fun bool(value: Boolean) = append(if (value) 1L else 0L)

    fun enum(value: Enum<*>) = append(value.ordinal.toLong())

    fun ints(xs: IntArray) {
        append(xs.size.toLong())
        reserve(xs.size)
        for (x in xs) buf[size++] = x.toLong()
    }

    fun longs(xs: LongArray) {
        append(xs.size.toLong())
        reserve(xs.size)
        xs.copyInto(buf, size)
        size += xs.size
    }

    fun sortedInts(xs: IntArray) {
        append(xs.size.toLong())
        reserve(xs.size)
        val sorted = xs.copyOf()
        sorted.sort()
        for (x in sorted) buf[size++] = x.toLong()
    }

    fun pairsByKey(keys: IntArray, valueOf: (Int) -> Long) {
        append(keys.size.toLong())
        reserve(keys.size, wordsPerEntry = 2)
        var firstInversion = 1
        while (firstInversion < keys.size && keys[firstInversion - 1] <= keys[firstInversion]) firstInversion++
        if (firstInversion >= keys.size) {
            for (i in keys.indices) {
                buf[size++] = keys[i].toLong()
                buf[size++] = valueOf(i)
            }
            return
        }
        val order = if (keys.size <= INDEX_SORT_INSERTION_MAX) {
            IntArray(keys.size) { it }.also { sortIndicesByKey(it, keys) }
        } else {
            argsortByIntKey(keys.size) { keys[it] }
        }
        for (i in order) {
            buf[size++] = keys[i].toLong()
            buf[size++] = valueOf(i)
        }
    }

    fun words(fragment: LongArray) {
        reserve(fragment.size)
        fragment.copyInto(buf, size)
        size += fragment.size
    }

    // An exactly-filled buffer is handed over rather than duplicated: on a payload that is a whole tuple
    // set or transition table, that copy is the difference between one and two resident copies.
    fun build(kind: FactorKind): StructuralKey = StructuralKey(kind, exactWords())

    fun buildWords(): LongArray = exactWords()

    private fun exactWords(): LongArray = if (size == buf.size) buf else buf.copyOf(size)
}

private fun sortIndicesByKey(order: IntArray, keys: IntArray) {
    for (i in 1 until order.size) {
        val cur = order[i]
        val key = keys[cur]
        var j = i - 1
        while (j >= 0 && keys[order[j]] > key) {
            order[j + 1] = order[j]
            j--
        }
        order[j + 1] = cur
    }
}

@InternalKlauseApi
fun structuralKeyCapacity(capacity: Int, size: Int, entries: Int, wordsPerEntry: Int = 1): Int {
    val required = size + entries.toLong() * wordsPerEntry
    if (required <= capacity) return capacity
    check(required <= Int.MAX_VALUE) { "Structural key requires $required words" }
    // Keep room for later appends without requesting an array of Int.MAX_VALUE elements.
    val growth = minOf(capacity, (Int.MAX_VALUE - capacity) / 2)
    return maxOf(required.toInt(), capacity + growth)
}
