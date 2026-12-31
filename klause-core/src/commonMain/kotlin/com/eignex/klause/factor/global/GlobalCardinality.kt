package com.eignex.klause.factor.global

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.OptionalFactor
import com.eignex.klause.factor.global.internals.GccCover
import com.eignex.klause.factor.litVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.util.arrays.emptyIntArray

/**
 * Global Cardinality Constraint (GCC). Covers the MiniZinc variants in one factor:
 *
 *  - `global_cardinality(xs, cover, counts)` — `counts(k) = #{i : xs(i) = cover(k)}`. Use
 *    [countVars] (`size = cover.size`) and [closed] = `false`.
 *  - `global_cardinality_low_up(xs, cover, lo, up)` — `lo(k) ≤ #{i : xs(i) = cover(k)} ≤ up(k)`.
 *    Use [countLow] / [countHigh] (constant arrays) and [countVars] = `null`.
 *  - `_closed` variants additionally require every `xs(i) ∈ cover` — i.e. no value outside
 *    the cover set may appear. Pass [closed] = `true`.
 *
 * Exactly one of ([countVars], [countLow]+[countHigh]) is non-null — the constructor
 * validates. Repeated cover entries each constrain the same occurrence count.
 *
 * Propagation uses definite and possible occurrences. With one open cover entry
 * and mandatory inputs, their bounds filter each input by its occurrence multiplicity.
 * The flow-based projection has one node per distinct cover value, bounded by the
 * intersection of its count intervals. It is reduced to standard max-flow via the super-source/super-sink
 * construction, solved by blocking flows (Dinic), then the residual graph is split into SCCs.
 * Any `xᵢ → cover_k` edge with zero flow whose endpoints sit in different SCCs cannot extend to a
 * feasible solution and is pruned from `dom(xᵢ)`.
 *
 * Régin, "Generalized arc consistency for global cardinality constraint", AAAI 1996,
 * https://mlanthology.org/aaai/1996/regin1996aaai-generalized
 */
class GlobalCardinality(
    /** Variable ids the constraint ranges over. An empty array gives every cover value a count of zero. */
    val xs: IntArray,
    /** Values whose occurrence counts are bounded. */
    val cover: LongArray,
    val countVars: IntArray? = null,
    val countLow: IntArray? = null,
    val countHigh: IntArray? = null,
    val closed: Boolean = false,
    /** Per-xs presence literals; empty for the non-opt fast path. Absent positions
     *  contribute nothing to any cover-value count and don't trip the closed check. */
    override val presents: IntArray = emptyIntArray(),
) : Factor,
    OptionalFactor {

    init {
        require(cover.isNotEmpty() || xs.isEmpty()) { "gcc: empty cover" }
        if (countVars != null) {
            require(countVars.size == cover.size) { "gcc: countVars size mismatch" }
            require(countLow == null && countHigh == null) { "gcc: pass either countVars OR countLow+countHigh" }
        } else {
            require(countLow != null && countHigh != null) { "gcc: missing countLow/countHigh" }
            require(countLow.size == cover.size && countHigh.size == cover.size) { "gcc: lo/hi size mismatch" }
        }
        require(presents.isEmpty() || presents.size == xs.size) {
            "gcc: presents must be empty or match xs arity"
        }
    }

    override fun remap(mapping: VarRemap): Factor = GlobalCardinality(
        mapping.ints(xs),
        cover,
        countVars?.let(mapping::ints),
        countLow,
        countHigh,
        closed,
        mapping.lits(presents),
    )

    // Counts are order-independent in xs, so xs is keyed as a set. Every distinguishing field is encoded,
    // since a coarser key would let a symmetry swap two non-equivalent GCCs.
    override fun structuralKey(): StructuralKey = StructuralKey.of(FactorKind.GLOBAL_CARDINALITY) {
        bool(closed)
        bool(presents.isEmpty())
        if (presents.isEmpty()) sortedInts(xs) else pairsByKey(xs) { presents[it].toLong() }
        bool(countVars != null)
        int(cover.size)
        for (i in cover.indices.sortedBy { cover[it] }) {
            long(cover[i])
            if (countVars != null) {
                int(countVars[i])
            } else {
                int(requireNotNull(countLow)[i])
                int(requireNotNull(countHigh)[i])
            }
        }
    }

    // Count variables live in a second value universe that one map cannot relabel.
    override fun remapValues(valueMap: (Long) -> Long): Factor? {
        if (countVars != null) return null
        return GlobalCardinality(
            xs,
            LongArray(cover.size) { valueMap(cover[it]) },
            null,
            countLow,
            countHigh,
            closed,
            presents,
        )
    }

    override val variables: VarList = MixedVars(
        spanInts = run {
            val cv = countVars
            if (cv != null) xs + cv else xs
        },
        boolVars = presents.litVars(),
    )

    @InternalKlauseApi
    val coverGroups = GccCover(cover, countLow, countHigh)
}
