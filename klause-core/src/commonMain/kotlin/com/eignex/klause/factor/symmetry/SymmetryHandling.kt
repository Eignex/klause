package com.eignex.klause.factor.symmetry

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.toSortedIntArray

/**
 * Whole-group symmetry handling as one propagator-only factor: it carries the verified automorphism [generators],
 * and symmetry propagation enforces every generator's lex-leader at each search node, covering the full group
 * without one lex factor per element.
 *
 * Each generator is a kind-preserving permutation `(intImage, boolImage)` over the current variable ids; an
 * identity entry fixes the variable. The factor watches only the group's support. Its local-search projection is
 * inert: symmetry breaking is backtrack-only.
 */
class SymmetryHandling @InternalKlauseApi constructor(
    /** The generators, each `(intImage, boolImage)` over the current variable ids. */
    val generators: List<Pair<IntArray, IntArray>>,
    @InternalKlauseApi
    val lexOrder: IntArray?,
) : Factor {

    /** Construct a restriction comparing integer coordinates before Boolean coordinates. */
    constructor(generators: List<Pair<IntArray, IntArray>>) : this(generators, null)

    init {
        require(generators.isNotEmpty()) { "SymmetryHandling needs at least one generator" }
        if (lexOrder != null) {
            val degree = generators.first().first.size + generators.first().second.size
            val seen = BooleanArray(degree)
            require(lexOrder.size == degree && lexOrder.all { v ->
                (v in 0 until degree && !seen[v]).also { if (it) seen[v] = true }
            })
        }
    }

    override val variables: VarList = MixedVars(spanInts = support { it.first }, boolVars = support { it.second })

    private inline fun support(image: (Pair<IntArray, IntArray>) -> IntArray): IntArray {
        val moved = IntHashSet()
        for (g in generators) {
            val map = image(g)
            for (v in map.indices) if (map[v] != v) moved.add(v)
        }
        return if (moved.isEmpty()) emptyIntArray() else moved.toSortedIntArray()
    }

    override fun remap(mapping: VarRemap): Factor {
        // Conjugate each generator by the remap: σ' = m ∘ σ ∘ m⁻¹. A remap that is not injective on a
        // generator's support, or merges a fixed coordinate into a moved one, cannot carry the permutation,
        // so that generator is dropped — sound, since dropping a symmetry break only forgoes pruning.
        val remapped = generators.mapNotNull { conjugate(it, mapping) }
        if (remapped.isEmpty()) {
            val identity = IntArray(mapping.intCount) { it } to IntArray(mapping.boolCount) { it }
            return SymmetryHandling(listOf(identity))
        }
        val nInt = generators.first().first.size
        val nBool = generators.first().second.size
        val original = lexOrder ?: IntArray(nInt + nBool) { it }
        val degree = mapping.intCount + mapping.boolCount
        val mapped = IntArrayList(degree)
        val present = BooleanArray(degree)
        for (v in original) {
            val target = when {
                v < nInt && v < mapping.intCount -> mapping.int(v).takeIf { it in 0 until mapping.intCount }
                v >= nInt && v - nInt < mapping.boolCount ->
                    mapping.bool(v - nInt).takeIf { it in 0 until mapping.boolCount }?.plus(mapping.intCount)
                else -> null
            } ?: continue
            if (!present[target]) {
                present[target] = true
                mapped.add(target)
            }
        }
        for (v in 0 until degree) {
            if (!present[v]) mapped.add(v)
        }
        val remappedOrder = mapped.toIntArray()
        val order = if (lexOrder == null && remappedOrder.indices.all { remappedOrder[it] == it }) {
            null
        } else {
            remappedOrder
        }
        return SymmetryHandling(remapped, order)
    }

    private fun conjugate(g: Pair<IntArray, IntArray>, mapping: VarRemap): Pair<IntArray, IntArray>? {
        val newInt = conjugateOne(g.first, mapping::int, mapping.intCount) ?: return null
        val newBool = conjugateOne(g.second, mapping::bool, mapping.boolCount) ?: return null
        return newInt to newBool
    }

    private fun conjugateOne(perm: IntArray, imageOf: (Int) -> Int, outSize: Int): IntArray? {
        val out = IntArray(outSize) { it }
        val moved = BooleanArray(outSize)
        val ok = mapMovedCoordinates(perm, imageOf, out, moved) &&
            noFixedMergedIntoMoved(perm, imageOf, outSize, moved) &&
            isBijection(out)
        return if (ok) out else null
    }

    private fun mapMovedCoordinates(
        perm: IntArray,
        imageOf: (Int) -> Int,
        out: IntArray,
        moved: BooleanArray,
    ): Boolean {
        for (v in perm.indices) {
            val img = perm[v]
            if (img == v) continue
            if (v >= out.size || img >= out.size) return false
            val nv = imageOf(v)
            val nImg = imageOf(img)
            if (nv !in out.indices || nImg !in out.indices || moved[nv]) return false
            moved[nv] = true
            out[nv] = nImg
        }
        return true
    }

    private fun noFixedMergedIntoMoved(
        perm: IntArray,
        imageOf: (Int) -> Int,
        outSize: Int,
        moved: BooleanArray,
    ): Boolean {
        for (v in 0 until outSize) {
            if (v < perm.size && perm[v] != v) continue
            val nw = imageOf(v)
            if (nw in moved.indices && moved[nw]) return false
        }
        return true
    }

    private fun isBijection(out: IntArray): Boolean {
        val seen = BooleanArray(out.size)
        for (x in out) {
            if (seen[x]) return false
            seen[x] = true
        }
        return true
    }

    // Builder form rather than the allocation-free KeySink: the key encodes generator permutation arrays,
    // not plain variable references, so the sink's var/const split doesn't model it.
    override fun structuralKey(): StructuralKey = StructuralKey.of(FactorKind.SYMMETRY_HANDLING) {
        int(generators.size)
        for (g in generators) {
            ints(g.first)
            ints(g.second)
        }
        if (lexOrder != null) {
            int(-1)
            ints(lexOrder)
        }
    }
}
