package com.eignex.klause.ir.structural

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.rows.columnOrder
import com.eignex.klause.util.rows.mergeColumns
import com.eignex.util.collections.LongConsumer

// Tables and diagrams have a known word count and can stream their payloads in declaration order.
@InternalKlauseApi
interface OrderedKeySink {
    fun int(value: Int)
    fun constInts(xs: IntArray) {
        int(xs.size)
        for (x in xs) int(x)
    }

    fun constLongs(xs: LongArray) {
        int(xs.size)
        constWords(xs)
    }

    // A pre-built fragment with no variable ids inside, spliced verbatim.
    fun constWords(fragment: LongArray)

    // A negative sentinel, such as an absent count variable, is carried verbatim.
    fun intVarOrSelf(id: Int)
    fun intVars(ids: IntArray)
}

@InternalKlauseApi
class StreamingKeySink(private val sink: LongConsumer) : OrderedKeySink {
    fun header(kind: FactorKind, size: Int) {
        int(kind.ordinal)
        int(size)
    }

    override fun int(value: Int) = sink.accept(value.toLong())
    override fun intVarOrSelf(id: Int) = int(id)
    override fun intVars(ids: IntArray) = constInts(ids)

    override fun constWords(fragment: LongArray) {
        for (word in fragment) sink.accept(word)
    }
}

// One declaration of a factor's structural key drives materialization and hashing after a variable
// remap. The hashing sink remaps variable and literal methods, keeping constants and scalars verbatim.
@InternalKlauseApi
interface KeySink : OrderedKeySink {
    fun long(value: Long)
    fun bool(value: Boolean) = int(if (value) 1 else 0)
    fun enum(value: Enum<*>) = int(value.ordinal)

    fun intVar(id: Int)

    fun sortedIntVars(ids: IntArray)

    fun realVar(id: Int)

    fun termVar(ref: Int)

    fun sortedTermVars(a: Int, b: Int)

    fun boolVar(id: Int)

    fun sortedBoolVars(ids: IntArray)

    fun boolLit(lit: Int)

    fun boolLits(lits: IntArray)

    fun sortedBoolLits(lits: IntArray)

    // Ordered by remapped key. Sums the values of keys sharing an image, mirroring a factor whose `remap` merges
    // same-variable terms, so the hash matches `remap().structuralKey()` even when the map collapses two variables.
    fun pairsByVarKeyCoalescing(varKeys: IntArray, valueOf: (Int) -> Long)
}

@InternalKlauseApi
val EMPTY_LONG_PAIRS = CoalescedLongPairs(IntArray(0), LongArray(0), 0)

@InternalKlauseApi
class CoalescedLongPairs(private val images: IntArray, private val sums: LongArray, val count: Int) {
    fun emitTo(sink: KeySink) {
        sink.int(count)
        for (k in 0 until count) {
            sink.int(images[k])
            sink.long(sums[k])
        }
    }
}

// A structural remapping may merge aliases or assign synthetic full-width column IDs.
// Sort by the image and coalesce exact contributions so equivalent mapped rows share a key.
@InternalKlauseApi
inline fun coalesceMappedLongPairs(
    vars: IntArray,
    mapVar: (Int) -> Int,
    valueOf: (Int) -> Long,
): CoalescedLongPairs {
    if (vars.isEmpty()) return EMPTY_LONG_PAIRS
    val columns = IntArray(vars.size) { mapVar(vars[it]) }
    val images = IntArray(vars.size)
    val sums = LongArray(vars.size)
    val count = mergeColumns(
        columns, columnOrder(columns), images,
        place = { to, from -> sums[to] = valueOf(from) },
        add = { to, from -> sums[to] += valueOf(from) },
        isZero = { sums[it] == 0L },
    )
    return CoalescedLongPairs(images, sums, count)
}
