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
    private const val FOOTPRINT_WORK_PER_LITERAL = 32L

    fun mergeAmoCliques(
        problem: Problem,
        cancellation: ExecutionControl = ExecutionControl.Never,
        source: Boolean = false,
    ): PassDelta {
        val factors = problem.factors
        val fundWork = cancellation.workFunding()
        val fundMatch: (Long) -> Boolean = if (source) fundWork else { work ->
            cancellation.charge(work)
            true
        }
        val cliques = maximalPersistentAmoCliques(factors.asList(), cancellation, fundWork.takeIf { source })
            .filter { it.size >= MIN_CLIQUE_SIZE }
        if (cancellation() || cliques.isEmpty()) return PassDelta()

        // Index cliques by member literal so each factor is matched only against the cliques that could
        // contain its footprint, rather than all of them.
        val litToCliques = MutableIntObjectMap<IntArrayList>()
        for (ci in cliques.indices) {
            if ((ci and 0x3F) == 0 && cancellation()) return PassDelta()
            val clique = cliques[ci]
            if (!fundWork(clique.size * INDEX_WORK_PER_LITERAL)) return PassDelta()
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
                if (!fundWork(f.literals.size * INDEX_WORK_PER_LITERAL)) return PassDelta()
                atLeastOne.getOrPut(f.literals.toHashSet()) { i }
            }
            if (!fundMatch(MATCH_WORK_WEIGHT)) return PassDelta()
            val fp = footprint(f) { literals ->
                if (source && !fundWork(literals * FOOTPRINT_WORK_PER_LITERAL)) return PassDelta()
            } ?: continue
            val cand = litToCliques[fp.first()] ?: continue
            val matchWork = MATCH_WORK_WEIGHT * cand.size * fp.size
            if (!fundMatch(matchWork)) return PassDelta()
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
            // A new at-most-one requires at least two subsumed factors to keep a net reduction.
            if (amo < 0 && subs.size < 2) continue
            val exactlyOne = alo >= 0
            if (exactlyOne) {
                dropped.add(alo)
                if (amo >= 0) dropped.add(amo)
            }
            for (k in 0 until subs.size) dropped.add(subs[k])
            if (exactlyOne || amo < 0) {
                val lits = c.toIntArray().also { it.sort() }
                added.add(Cardinality(lits, min = if (exactlyOne) 1 else 0, max = 1))
            }
        }

        if (cancellation() || (dropped.isEmpty() && added.isEmpty())) return PassDelta()
        return PassDelta(droppedIndices = dropped.toIntArray(), addedFactors = added)
    }

    private fun ExecutionControl.workFunding(): (Long) -> Boolean {
        val meter = accounting ?: return { true }
        val grant = admission
        val budget = presolveBudget()
        return { work ->
            val available = grant?.quotaAvailable ?: budget?.remaining()
            if (available != null && work >= available) {
                budget?.activeInvocation?.interrupted = true
                false
            } else {
                meter.charge(work)
                true
            }
        }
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
