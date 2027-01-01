package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.linear.ExactOrderedTerms
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times

/**
 * Fixes open guards of linear rows from the bounds the trail already holds.
 *
 * A guard follows when a bound on its own term, or the activity its columns' bounds allow, puts the whole term on one
 * side of the row. Rows over proportional terms share one entry, so an activity is computed once for all of them.
 */
internal class BoundImplications {
    private val terms = ArrayList<GuardedTerm>()
    private val termIndex = HashMap<ExactOrderedTerms, Int>()
    private val termsByColumn = ArrayList<IntArrayList>()
    private val pendingTerms = IntArrayList()

    // Asserted relations below this index have been read.
    private var visited = 0

    val isEmpty: Boolean get() = terms.isEmpty()

    // [literal] follows once every value the term can take satisfies [relation].
    fun register(literal: Int, relation: NormalizedLinearRelation) {
        if (relation.ordered.isEmpty()) return
        val normalized = normalizeSmtTerm(relation.ordered)
        val index = termIndex.getOrPut(normalized.ordered) {
            val added = terms.size
            terms.add(GuardedTerm(normalized.ordered))
            normalized.ordered.forEach { column, _ ->
                while (termsByColumn.size <= column) termsByColumn.add(IntArrayList())
                termsByColumn[column].add(added)
            }
            added
        }
        val term = terms[index]
        term.consequences.add(
            Consequence(
                literal, if (normalized.scale.signum() < 0) relation.op.mirrored() else relation.op,
                normalized.bound(relation.rhs), relation.strict,
            ),
        )
        mark(index)
    }

    fun retract(assertedCount: Int) {
        if (visited > assertedCount) visited = assertedCount
    }

    fun propagate(
        context: SearchContext,
        core: IncrementalLiraCore,
        lp: LpPropagator,
        stop: ExecutionControl,
        imply: (Int, SearchExplanation) -> ComponentResult,
    ): ComponentResult {
        while (visited < core.assertedCount) {
            val relation = core.assertedRelation(visited)
            if (!relation.ordered.isEmpty()) {
                val result = follow(context, relation, core.assertedPremise(visited), stop, imply)
                if (result !is ComponentResult.Consistent) return result
                if (relation.ordered.size == 1 && relation.op != LinearOp.NE) {
                    termsByColumn.getOrNull(relation.ordered.columnAt(0))?.let { touched ->
                        for (i in 0 until touched.size) mark(touched[i])
                    }
                }
            }
            visited++
        }
        while (!pendingTerms.isEmpty()) {
            val term = terms[pendingTerms[pendingTerms.size - 1]]
            if (term.hasOpen(context)) {
                stop.charge(2L * term.ordered.size)
                if (stop()) return ComponentResult.Indeterminate
                val lower = activity(term.ordered, upper = false, lp)
                val upper = activity(term.ordered, upper = true, lp)
                val result = settle(context, term, lower, upper, imply)
                if (result !is ComponentResult.Consistent) return result
            }
            term.pending = false
            pendingTerms.truncateTo(pendingTerms.size - 1)
        }
        return ComponentResult.Consistent
    }

    private fun mark(index: Int) {
        if (terms[index].pending) return
        terms[index].pending = true
        pendingTerms.add(index)
    }

    private fun follow(
        context: SearchContext,
        relation: NormalizedLinearRelation,
        premise: SearchAtomPremise,
        stop: ExecutionControl,
        imply: (Int, SearchExplanation) -> ComponentResult,
    ): ComponentResult {
        if (relation.op == LinearOp.NE) return ComponentResult.Consistent
        val normalized = normalizeSmtTerm(relation.ordered)
        val term = terms[termIndex[normalized.ordered] ?: return ComponentResult.Consistent]
        stop.charge(term.consequences.size.toLong())
        val op = if (normalized.scale.signum() < 0) relation.op.mirrored() else relation.op
        val side = TermSide(normalized.bound(relation.rhs), relation.strict && op != LinearOp.EQ, premise)
        return settle(context, term, side.takeIf { op != LinearOp.LE }, side.takeIf { op != LinearOp.GE }, imply)
    }

    private fun settle(
        context: SearchContext,
        term: GuardedTerm,
        lower: TermSide?,
        upper: TermSide?,
        imply: (Int, SearchExplanation) -> ComponentResult,
    ): ComponentResult {
        if (lower == null && upper == null) return ComponentResult.Consistent
        for (consequence in term.consequences) {
            if (context.boolValue(consequence.literal ushr 1) != null) continue
            val premise = consequence.follows(lower, upper) ?: continue
            val reason = context.explainAtoms(premise, SearchDecision.Bool(consequence.literal)) ?: continue
            val implied = imply(consequence.literal, reason)
            if (implied !is ComponentResult.Consistent) return implied
        }
        return ComponentResult.Consistent
    }

    private fun activity(ordered: ExactOrderedTerms, upper: Boolean, lp: LpPropagator): TermSide? {
        val state = lp.state ?: return null
        var total = BigFraction.ZERO
        var strict = false
        ordered.forEach { column, coefficient ->
            val active = state.activeSide(column, upper == (coefficient.signum() > 0)) ?: return null
            total += coefficient * active.side.number.value
            strict = strict || active.side.strict
        }
        return TermSide(total, strict) {
            val premises = ArrayList<SearchAtomPremise>(ordered.size)
            ordered.forEach { column, coefficient ->
                premises += lp.activeBoundPremise(column, upper == (coefficient.signum() > 0))
                    ?: SearchAtomPremise.Unavailable
            }
            SearchAtomPremise.All(premises)
        }
    }

    private class GuardedTerm(val ordered: ExactOrderedTerms) {
        val consequences = ArrayList<Consequence>()
        var pending = false

        fun hasOpen(context: SearchContext): Boolean =
            consequences.any { context.boolValue(it.literal ushr 1) == null }
    }

    private class TermSide(val value: BigFraction, val strict: Boolean, cite: () -> SearchAtomPremise) {
        constructor(value: BigFraction, strict: Boolean, premise: SearchAtomPremise) : this(value, strict, { premise })

        val premise by lazy(LazyThreadSafetyMode.NONE, cite)
    }

    private class Consequence(
        val literal: Int,
        val op: LinearOp,
        val bound: BigFraction,
        val strict: Boolean,
    ) {
        fun follows(lower: TermSide?, upper: TermSide?): SearchAtomPremise? = when (op) {
            LinearOp.LE -> upper?.takeIf { beyond(it, LinearOp.LE, strict) }?.premise

            LinearOp.GE -> lower?.takeIf { beyond(it, LinearOp.GE, strict) }?.premise

            LinearOp.NE -> (
                upper?.takeIf { beyond(it, LinearOp.LE, strict = true) }
                    ?: lower?.takeIf { beyond(it, LinearOp.GE, strict = true) }
                )?.premise

            LinearOp.EQ -> if (lower != null && upper != null && lower.value.compareTo(bound) == 0 &&
                upper.value.compareTo(bound) == 0
            ) {
                SearchAtomPremise.All(listOf(lower.premise, upper.premise))
            } else {
                null
            }
        }

        private fun beyond(side: TermSide, op: LinearOp, strict: Boolean): Boolean =
            op.holds(side.value.compareTo(bound), strict && !side.strict)
    }
}
