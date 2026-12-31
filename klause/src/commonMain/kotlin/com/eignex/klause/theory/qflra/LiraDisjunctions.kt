package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.asFraction
import com.eignex.klause.ir.exactComparison
import com.eignex.klause.ir.linearRows
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.theory.encodingSourceRealCount
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus

internal class LiraDisjunctions(
    private val model: Problem,
    private val bools: IntArray,
    private val rowIndex: StaticSourceRowIndex,
) {
    private val sourceRealCount = model.encodingSourceRealCount
    val atoms = HashMap<Int, List<DisjunctAtom>>()
    val owner = Any()
    var impliedDisjunct = false
        private set

    fun register(index: Int, context: SearchContext): List<DisjunctAtom>? {
        val rows = model.factors[index].linearRows
        val disjuncts = ArrayList<DisjunctAtom>(rows.size)
        for ((rowOffset, row) in rows.withIndex()) {
            val address = RowAddress(index, rowOffset)
            disjuncts += registerDisjunct(row, context, address) ?: return null
        }
        atoms[index] = disjuncts
        return disjuncts
    }

    private fun nameableDisjunct(row: LinearRow): Boolean {
        if (row.booleanVariables().isNotEmpty() || (0 until row.size).any { term ->
                val ref = row.ref(term)
                Term.isReal(ref) && Term.realVar(ref) >= sourceRealCount
            }
        ) {
            return false
        }
        val comparison = row.exactComparison(model.numRealVars, truth = true) { false }
        return comparison.ordered.isNotEmpty() && (comparison.op == LinearOp.LE || comparison.op == LinearOp.GE)
    }

    fun sourceBoundTerm(column: Int, coefficient: BigFraction): SourceBoundTerm {
        val source = if (column < model.numRealVars) {
            SearchRealValue(column)
        } else {
            SearchIntValue(column - model.numRealVars)
        }
        return SourceBoundTerm(source, coefficient)
    }

    private fun registerDisjunct(row: LinearRow, context: SearchContext, address: RowAddress): DisjunctAtom? {
        if (!nameableDisjunct(row)) {
            val atom = context.registerAtom(
                NamedDisjunctDecision(owner, address, holds = true),
                NamedDisjunctDecision(owner, address, holds = false),
            ) ?: return null
            return DisjunctAtom(atom.positive, atom.negative, address)
        }
        val comparison = row.exactComparison(model.numRealVars, truth = true) { false }
        val ordered = comparison.ordered
        val terms = List(ordered.size) { sourceBoundTerm(ordered.columnAt(it), ordered.coefficientAt(it)) }
        // An integral activity has no value strictly between consecutive integers, so the row and its
        // complement are both non-strict and share their names with source integer branching.
        var integral = !comparison.strict
        if (integral) {
            for (index in 0 until ordered.size) {
                if (ordered.columnAt(index) < model.numRealVars || !ordered.coefficientAt(index).isInteger) {
                    integral = false
                    break
                }
            }
        }
        return when (comparison.op) {
            LinearOp.LE -> {
                val split = if (integral) {
                    SourceBoundAtom.integerSplit(context, terms, comparison.bound)
                } else {
                    SourceBoundAtom.rationalSplit(context, terms, comparison.bound, comparison.strict)
                }
                split?.let { DisjunctAtom(it.positive, it.negative, address) }
            }

            LinearOp.GE -> {
                val split = if (integral) {
                    val ceiling = comparison.bound.ceilInteger()
                    SourceBoundAtom.integerSplit(context, terms, (ceiling - BIG_ONE).asFraction())
                } else {
                    SourceBoundAtom.rationalSplit(context, terms, comparison.bound, !comparison.strict)
                }
                split?.let { DisjunctAtom(it.negative, it.positive, address) }
            }

            // An equality is two bounds and a disequality a union of two, so neither is one exact pair.
            LinearOp.EQ, LinearOp.NE -> null
        }
    }

    // The shared engine sees each disjunct only as an atom, so the disjunction itself is held here; a
    // learned clause carrying it could be forgotten by a database reduction. Reports whether it implied a disjunct,
    // whose row reaches this component only when the engine delivers the implication.
    inline fun enforce(context: SearchContext, onConflict: (SearchExplanation) -> Unit): ComponentResult {
        impliedDisjunct = false
        for ((factorIndex, disjuncts) in atoms) {
            val rows = model.factors[factorIndex].linearRows
            if (rows.any { pureBoolRowHolds(it, bools) == true }) continue
            if (disjuncts.any { context.truth(it.holds) == true }) continue
            val undecided = disjuncts.filter {
                context.truth(it.holds) == null && pureBoolRowHolds(rows[it.address.row], bools) != false
            }
            if (undecided.size > 1) continue
            val open = undecided.singleOrNull()
            val reason = reason(rows, disjuncts, open, context) ?: return ComponentResult.Indeterminate
            if (open == null) {
                onConflict(reason)
                return ComponentResult.Conflict(reason)
            }
            val implied = context.imply(open.holds.literal, reason)
            if (implied !is ComponentResult.Consistent) return implied
            impliedDisjunct = true
        }
        return ComponentResult.Consistent
    }

    fun reason(
        rows: List<LinearRow>,
        disjuncts: List<DisjunctAtom>,
        open: DisjunctAtom?,
        context: SearchContext,
    ): SearchExplanation? {
        val leaves = ArrayList<SearchAtomPremise>(disjuncts.size)
        for (disjunct in disjuncts) {
            if (disjunct === open) continue
            if (context.truth(disjunct.fails) == true) {
                leaves.add(SearchAtomPremise.Asserted(SearchDecision.Theory(disjunct.fails)))
            } else if (pureBoolRowHolds(rows[disjunct.address.row], bools) == false) {
                for (variable in rows[disjunct.address.row].booleanVariables()) {
                    leaves.add(
                        SearchAtomPremise.Asserted(
                            SearchDecision.Bool(Lit.make(variable, bools[variable] == LIRA_TRUE)),
                        ),
                    )
                }
            } else {
                leaves.add(SearchAtomPremise.Asserted(SearchDecision.Theory(disjunct.fails)))
            }
        }
        return context.explainAtoms(
            SearchAtomPremise.All(leaves),
            open?.let { SearchDecision.Theory(it.holds) },
        )
    }

    fun isIndexGuardedResolved(guarded: IndexGuardedDisjunction, context: SearchContext): Boolean {
        val lo = context.intLowerBound(guarded.intVar) ?: return false
        val hi = context.intUpperBound(guarded.intVar) ?: return false
        return lo > guarded.value || hi < guarded.value ||
            (lo == guarded.value && hi == guarded.value && rowIndex.sourceAssertionLevels[guarded.preparedIndex] >= 0)
    }
}
