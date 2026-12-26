package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.complemented
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.ExactComparison
import com.eignex.klause.lp.ExactOrderedTerms
import com.eignex.klause.lp.ExactRowForm
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.engine.ExactLpWitness
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.exactForm
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.stats.SourceLpWorkStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.util.numbers.BigFraction

internal fun LinearRow.booleanVariables(): Set<Int> = buildSet {
    if (activator != LinearRow.ALWAYS) add(activator)
    for (k in 0 until this@booleanVariables.size) {
        if (Term.isBool(ref(k))) add(Lit.variable(Term.lit(ref(k))))
    }
}

// Each normalized multi-column term gets one slack column, so every asserted atom is a bound on a single column;
// Dutertre and de Moura, "A Fast Linear-Arithmetic Solver for DPLL(T)", CAV 2006,
// https://doi.org/10.1007/11817963_11.
internal class LiveQfLraSystem(
    private val source: Problem,
    lp: LpPropagator,
    rowForms: List<List<ExactRowForm>> = source.factors.map { factor ->
        factor.linearRows.map { it.exactForm(source.numRealVars) }
    },
    strictMargin: Boolean = false,
    private val preparationStop: ExecutionControl = ExecutionControl.Never,
    solveContext: () -> LpSolveContext = { LpSolveContext.Production },
    lpTuning: LpTuning = LpTuning.DEFAULT,
    onWork: (SourceLpWorkStats) -> Unit = {},
) {
    internal val core: IncrementalLiraCore = IncrementalLiraCore(
        lp = lp,
        modelKey = source,
        marginPosition = if (strictMargin) MarginPosition.Trailing else MarginPosition.None,
        solveContext = solveContext,
        lpTuning = lpTuning,
        onWork = onWork,
    ).also { it.registerStaticProblemColumns(source) }

    val marginColumnIndex: Int get() = core.marginColumnIndex
    val pointColumns: Int get() = core.structuralCount
    val usesStrictMargin: Boolean get() = core.usesStrictMargin
    val hasDeclaredFixed: Boolean get() = core.hasDeclaredFixed

    fun isDeclaredFixed(column: Int): Boolean = core.isDeclaredFixed(column)

    private val initialTerms: List<ExactOrderedTerms> = buildList {
        val seen = HashSet<ExactOrderedTerms>()
        val strictSeen = if (core.usesStrictMargin) HashSet<ExactOrderedTerms>() else null
        fun addStrict(ordered: ExactOrderedTerms, positive: ExactOrderedTerms, reversed: Boolean) {
            val seenStrict = strictSeen ?: return
            if (ordered.isEmpty() || !seenStrict.add(ordered)) return
            preparationStop.charge(16L * (ordered.size + 1L))
            if (preparationStop.pollStop()) return
            val canonical = core.preInternStrictMarginTerm(ordered, positive, reversed)?.ordered ?: return
            if (canonical.size != 1 && seen.add(canonical)) add(canonical)
        }
        for ((factorIndex, forms) in rowForms.withIndex()) {
            val linearForm = source.factors[factorIndex].linearForm
            val rows = linearForm?.rows.orEmpty()
            for ((rowIndex, form) in forms.withIndex()) {
                val row = rows[rowIndex]
                preparationStop.charge(row.size.toLong() + 1L)
                if (preparationStop.pollStop()) return@buildList
                val includeInitial = core.usesStrictMargin ||
                    (linearForm !is LinearForm.Disjunction && row.activator == LinearRow.ALWAYS &&
                        !form.hasBooleanTerms)
                if (!includeInitial) continue
                val ordered = form.ordered
                preparationStop.charge(16L * (ordered.size + 1L))
                val canonical = core.preInternTerm(ordered).ordered
                if (canonical.size != 1 && seen.add(canonical)) add(canonical)
                if (core.usesStrictMargin && ordered.isNotEmpty()) {
                    fun includeSide(relation: LinearOp, strict: Boolean, hasReals: Boolean) {
                        when (relation) {
                            LinearOp.LE -> if (strict) addStrict(ordered, ordered, reversed = false)
                            LinearOp.GE -> if (strict) addStrict(ordered.negated(), ordered, reversed = true)
                            LinearOp.NE -> if (hasReals) {
                                addStrict(ordered, ordered, reversed = false)
                                addStrict(ordered.negated(), ordered, reversed = true)
                            }
                            LinearOp.EQ -> Unit
                        }
                    }
                    includeSide(form.relation, form.strict, form.hasReals)
                    if (row.activator != LinearRow.ALWAYS) {
                        includeSide(form.relation.complemented(), !form.strict, form.hasReals)
                    }
                }
            }
        }
    }

    fun releasePoint() = core.releasePoint()

    fun hasPositiveMargin(point: List<BigFraction>?): Boolean = core.hasPositiveMargin(point)

    fun retainCertifiedPoint(witness: ExactLpWitness): List<BigFraction> = core.retainCertifiedPoint(witness)

    fun acceptsPoint(point: List<BigFraction>, stop: ExecutionControl): Boolean = core.acceptsPoint(point, stop)

    fun checkedPointSatisfies(
        comparison: ExactComparison,
        direction: LinearOp?,
        stop: ExecutionControl,
    ): Boolean = core.checkedPointSatisfies(comparison, direction, stop)

    fun install(): Boolean = core.install(initialTerms, preparationStop)

    fun assertRow(row: ExactRationalInequality, premise: SearchAtomPremise): Boolean = core.assertRow(row, premise)

    fun assertComparison(comparison: ExactComparison, direction: LinearOp?, premise: SearchAtomPremise): Boolean =
        core.assertComparison(comparison, direction, premise)

    fun assertComparisons(
        comparisons: List<PremisedSmtComparison>,
        stop: ExecutionControl,
        committed: (Int) -> Unit,
    ): Boolean = core.assertComparisons(comparisons, stop, committed)

    fun affineInputSides(comparison: ExactComparison, stop: ExecutionControl): List<PartialLinearSide?>? =
        core.affineInputSides(comparison, stop)

    fun affineImplication(comparison: ExactComparison, stop: ExecutionControl): PartialLinearImplication? =
        core.affineImplication(comparison, stop)

    fun disequalitySide(comparison: ExactComparison): DerivedDisequalitySide? = core.disequalitySide(comparison)

    fun entailingPremise(row: ExactRationalInequality): SearchAtomPremise? = core.entailingPremise(row)

    fun assertAtom(atom: SourceBoundAtom, premise: SearchAtomPremise): Boolean = core.assertAtom(atom, premise)

    fun sourceTerms(atom: SourceBoundAtom): Map<Int, BigFraction>? = core.sourceTerms(atom)
}

internal data class PremisedSmtComparison(val comparison: ExactComparison, val premise: SearchAtomPremise)

internal data class DerivedDisequalitySide(val direction: LinearOp, val premise: SearchAtomPremise)
