package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink
import com.eignex.klause.ir.structural.coalesceMappedLongPairs

// Equals `remap(mapping).structuralKey().hashCode()` without allocating the remapped factor or key.
@InternalKlauseApi
inline fun hashRemappedKey(kind: FactorKind, mapping: VarRemap, build: (KeySink) -> Unit): Int =
    HashingKeySink(kind, mapping).also(build).hash()

// Mirrors StructuralKeyBuilder's word layout: `contentHashCode` over the payload words, then
// `31*kind.ordinal + h`, so the fold matches `remap(mapping).structuralKey().hashCode()`.
@InternalKlauseApi
class HashingKeySink(private val kind: FactorKind, private val mapping: VarRemap) : KeySink {
    private var h = 1

    private fun word(w: Long) {
        h = 31 * h + (w xor (w ushr Int.SIZE_BITS)).toInt()
    }

    override fun int(value: Int) = word(value.toLong())
    override fun long(value: Long) = word(value)

    override fun constWords(fragment: LongArray) {
        for (w in fragment) word(w)
    }

    override fun intVar(id: Int) = word(mapping.int(id).toLong())

    override fun intVarOrSelf(id: Int) = word((if (id >= 0) mapping.int(id) else id).toLong())

    override fun intVars(ids: IntArray) {
        word(ids.size.toLong())
        for (x in ids) word(mapping.int(x).toLong())
    }

    override fun sortedIntVars(ids: IntArray) = sortedImages(ids) { mapping.int(it) }

    override fun realVar(id: Int) = word(mapping.real(id).toLong())

    override fun termVar(ref: Int) = word(Term.remap(ref, mapping).toLong())

    override fun sortedTermVars(a: Int, b: Int) {
        val x = Term.remap(a, mapping)
        val y = Term.remap(b, mapping)
        word(minOf(x, y).toLong())
        word(maxOf(x, y).toLong())
    }

    override fun boolVar(id: Int) = word(mapping.bool(id).toLong())

    override fun sortedBoolVars(ids: IntArray) = sortedImages(ids) { mapping.bool(it) }

    override fun boolLit(lit: Int) = word(mapping.lit(lit).toLong())

    override fun boolLits(lits: IntArray) {
        word(lits.size.toLong())
        for (l in lits) word(mapping.lit(l).toLong())
    }

    override fun sortedBoolLits(lits: IntArray) = sortedImages(lits) { mapping.lit(it) }

    // Mirrors `sortedInts` on the remapped array.
    private inline fun sortedImages(ids: IntArray, image: (Int) -> Int) {
        val images = IntArray(ids.size) { image(ids[it]) }
        images.sort()
        constInts(images)
    }

    override fun pairsByVarKeyCoalescing(varKeys: IntArray, valueOf: (Int) -> Long) =
        coalesceMappedLongPairs(varKeys, mapping::int, valueOf).emitTo(this)

    fun hash(): Int = 31 * kind.ordinal + h
}
