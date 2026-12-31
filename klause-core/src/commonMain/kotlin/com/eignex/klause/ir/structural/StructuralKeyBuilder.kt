package com.eignex.klause.ir.structural

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.rows.columnOrder

// Structural keys: initial buffer size, grown dynamically on overflow.
internal const val STRUCTURAL_KEY_INITIAL_CAPACITY: Int = 16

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
class StructuralKeyBuilder(expectedWords: Int = 0) : KeySink {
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

    override fun int(value: Int) = append(value.toLong())

    override fun long(value: Long) = append(value)

    override fun constInts(xs: IntArray) = ints(xs)
    override fun constLongs(xs: LongArray) = longs(xs)
    override fun constWords(fragment: LongArray) = words(fragment)
    override fun intVar(id: Int) = int(id)
    override fun intVarOrSelf(id: Int) = int(id)
    override fun intVars(ids: IntArray) = ints(ids)
    override fun sortedIntVars(ids: IntArray) = sortedInts(ids)
    override fun realVar(id: Int) = int(id)
    override fun termVar(ref: Int) = int(ref)
    override fun sortedTermVars(a: Int, b: Int) {
        int(minOf(a, b))
        int(maxOf(a, b))
    }
    override fun boolVar(id: Int) = int(id)
    override fun sortedBoolVars(ids: IntArray) = sortedInts(ids)
    override fun boolLit(lit: Int) = int(lit)
    override fun boolLits(lits: IntArray) = ints(lits)
    override fun sortedBoolLits(lits: IntArray) = sortedInts(lits)
    override fun pairsByVarKeyCoalescing(varKeys: IntArray, valueOf: (Int) -> Long) = pairsByKey(varKeys, valueOf)

    fun ints(xs: IntArray) {
        append(xs.size.toLong())
        reserve(xs.size)
        for (x in xs) buf[size++] = x.toLong()
    }

    fun longs(xs: LongArray) {
        append(xs.size.toLong())
        words(xs)
    }

    fun sortedInts(xs: IntArray) {
        ints(xs.sortedArray())
    }

    fun pairsByKey(keys: IntArray, valueOf: (Int) -> Long) {
        append(keys.size.toLong())
        reserve(keys.size, wordsPerEntry = 2)
        val order = columnOrder(keys)
        for (position in keys.indices) {
            val i = order?.get(position) ?: position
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
    fun buildWords(): LongArray = if (size == buf.size) buf else buf.copyOf(size)
}

internal fun structuralKeyCapacity(capacity: Int, size: Int, entries: Int, wordsPerEntry: Int = 1): Int {
    val required = size + entries.toLong() * wordsPerEntry
    if (required <= capacity) return capacity
    check(required <= Int.MAX_VALUE) { "Structural key requires $required words" }
    // Keep room for later appends without requesting an array of Int.MAX_VALUE elements.
    val growth = minOf(capacity, (Int.MAX_VALUE - capacity) / 2)
    return maxOf(required.toInt(), capacity + growth)
}
