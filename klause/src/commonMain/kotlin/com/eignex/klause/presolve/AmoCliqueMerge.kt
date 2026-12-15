package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.internals.maximalPersistentAmoCliques
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

// Materialises each maximal at-most-one clique of the conflict graph (binary clauses and
// `Cardinality(max = 1)` exclusions) as one `Cardinality(clique, 0, 1)` and drops the pure at-most-ones it
// strictly subsumes, collapsing `O(k²)` binary clauses into one `O(k)` constraint.
// Solution-set preserving: every pair in a maximal clique already had an exclusion edge, so the new
// at-most-one adds no exclusion and eliminates no variable. A `Cardinality` with a positive lower bound is
// never dropped, since the at-most-one does not imply it. A new at-most-one is emitted only when at least
// two constraints drop, so the factor count never grows.
internal object AmoCliqueMerge {

    // Size 2 is already a single binary clause.
    private const val MIN_CLIQUE_SIZE = 3

    // Per factor visited and per literal compared against a candidate clique, in simplex-operation units.
    private const val MATCH_WORK_WEIGHT = 5L
    private const val INDEX_WORK_PER_LITERAL = 48L
    private const val GRAPH_WORK_PER_MEMBERSHIP = 24L
    private const val FOOTPRINT_WORK_PER_LITERAL = 32L

    fun mergeAmoCliques(
        problem: Problem,
        cancellation: ExecutionControl = ExecutionControl.Never,
        source: Boolean = false,
    ): PassDelta {
        val factors = problem.factors
        val fundGraph: ((Long) -> Boolean)? = if (source) {
            { memberships -> cancellation.payWork(memberships * GRAPH_WORK_PER_MEMBERSHIP) }
        } else null
        val cliques = maximalPersistentAmoCliques(factors.asList(), cancellation, fundGraph)
            .filter { it.size >= MIN_CLIQUE_SIZE }
        if (cliques.isEmpty() || cancellation()) return PassDelta()

        // Index cliques by member literal so each factor is matched only against the cliques that could
        // contain its footprint, rather than all of them.
        val litToCliques = MutableIntObjectMap<IntArrayList>()
        for (ci in cliques.indices) {
            if ((ci and 0x3F) == 0 && cancellation()) return PassDelta()
            val clique = cliques[ci]
            if (!cancellation.payIndexing(clique.size)) return PassDelta()
            for (l in clique) litToCliques.getOrPut(l) { IntArrayList() }.add(ci)
        }

        // A clause whose literal set equals a clique is that clique's at-least-one; combined with the
        // clique's at-most-one it forms an exactly-one. Indexed by literal set for O(1) lookup per clique.
        val atLeastOne = HashMap<Set<Int>, Int>()
        // Per clique: the factor index that already materialises it as a pure at-most-one (identical
        // literal set), or -1; and the strictly-smaller pure at-most-ones it subsumes (candidates to drop).
        val materialisingAmo = IntArray(cliques.size) { -1 }
        val subsumed = Array(cliques.size) { IntArrayList() }
        for (i in factors.indices) {
            if ((i and 0x3F) == 0 && cancellation()) return PassDelta()
            val f = factors[i]
            if (f is Clause && f.literals.size >= MIN_CLIQUE_SIZE) {
                if (!cancellation.payIndexing(f.literals.size)) return PassDelta()
                atLeastOne.getOrPut(f.literals.toHashSet()) { i }
            }
            cancellation.charge(MATCH_WORK_WEIGHT)
            val fp = footprint(f) { literals ->
                if (source && !cancellation.payWork(literals * FOOTPRINT_WORK_PER_LITERAL)) return PassDelta()
            } ?: continue
            val cand = litToCliques[fp.first()] ?: continue
            val matchWork = MATCH_WORK_WEIGHT * cand.size * fp.size
            if (source) {
                if (!cancellation.payWork(matchWork)) return PassDelta()
            } else {
                cancellation.charge(matchWork)
            }
            for (k in 0 until cand.size) {
                val ci = cand[k]
                val c = cliques[ci]
                if (!c.containsAll(fp)) continue
                if (fp.size == c.size) materialisingAmo[ci] = i else subsumed[ci].add(i)
            }
        }

        val dropped = IntHashSet()
        val added = ArrayList<Factor>()
        for (ci in cliques.indices) {
            if ((ci and 0x3F) == 0 && cancellation()) return PassDelta()
            val c = cliques[ci]
            val amo = materialisingAmo[ci]
            val subs = subsumed[ci]
            val alo = atLeastOne[c] ?: -1
            val lits = c.toIntArray().also { it.sort() } // deterministic literal order
            when {
                // At-most-one + at-least-one over the same literals ⇒ exactly-one. Fold both (and any
                // subsumed at-most-ones) into a single Cardinality(1, 1). Requires an at-most-one to
                // exist — materialised, or one we would otherwise emit (≥ 2 subsumed).
                alo >= 0 && (amo >= 0 || subs.size >= 2) -> {
                    dropped.add(alo)
                    if (amo >= 0) dropped.add(amo)
                    for (k in 0 until subs.size) dropped.add(subs[k])
                    added.add(Cardinality(lits, min = 1, max = 1))
                }

                // The clique already exists as an at-most-one: keep it, drop only the strictly-smaller subsumed.
                amo >= 0 -> for (k in 0 until subs.size) dropped.add(subs[k])

                // Emit the at-most-one only when it collapses ≥ 2 constraints (net factor reduction).
                subs.size >= 2 -> {
                    for (k in 0 until subs.size) dropped.add(subs[k])
                    added.add(Cardinality(lits, min = 0, max = 1))
                }
            }
        }

        if (cancellation() || (dropped.isEmpty() && added.isEmpty())) return PassDelta()
        return PassDelta(droppedIndices = dropped.toIntArray(), addedFactors = added)
    }

    private fun ExecutionControl.payIndexing(literals: Int): Boolean = payWork(literals * INDEX_WORK_PER_LITERAL)

    private fun ExecutionControl.payWork(work: Long): Boolean {
        if (accounting == null) return true
        if (!fitsPresolveEntry(work)) {
            presolveBudget()?.activeInvocation?.interrupted = true
            return false
        }
        charge(work)
        return true
    }

    // The pairwise footprint must fully represent the factor before a containing clique can replace it.
    // Positive lower bounds and repeated literals can impose stronger constraints than pairwise exclusion.
    private inline fun footprint(f: Factor, fund: (Int) -> Unit): Set<Int>? = when {
        f is Clause && f.literals.size == 2 -> {
            fund(2)
            hashSetOf(Lit.negate(f.literals[0]), Lit.negate(f.literals[1]))
        }

        f is Cardinality && f.min == 0 && f.max == 1 && !f.hasRepeatedLiterals -> {
            fund(f.literals.size)
            f.literals.toHashSet()
        }

        else -> null
    }
}
