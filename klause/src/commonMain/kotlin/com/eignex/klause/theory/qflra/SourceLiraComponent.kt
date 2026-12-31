package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.linear.ExactRowForm
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchBranchProposal
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchModel
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.litTruth
import com.eignex.klause.theory.encodingSourceRealCount
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction

/** Loads the linear relations of a source model into one [IncrementalLiraComponent] and reads its point back. */
class SourceLiraComponent internal constructor(
    private val source: PreparedExactLiraSource,
    private val finiteIntVars: IntArray,
    private val modelContribution: ((ExactLiraAssignment, SearchModel) -> Unit)?,
) : SearchComponent,
    SearchBrancher,
    SearchBranchProposal,
    AutoCloseable {
    override val branchKind: SearchBranchKind get() = SearchBranchKind.Arithmetic

    private val model: Problem = source.model
    private val linear = IncrementalLiraComponent().apply { implyOpenGuards() }
    private val booleanColumns = IntArray(model.numBoolVars) { -1 }
    private val clauses = ArrayList<IntArray>()
    private val disjunctions = ArrayList<List<Alternative>>()

    // One side of a named split: asserting [holds] enforces the row it stands for.
    private class Alternative(val literal: Int, val holds: SearchDecision, val fails: SearchDecision)

    internal fun solveWith(
        context: LpSolveContext,
        tuning: LpTuning = LpTuning.DEFAULT,
        observer: LpCertificationObserver? = null,
    ) = linear.solveWith(context, tuning, observer)

    internal fun solveWith(tuning: LpTuning, observer: LpCertificationObserver? = null) =
        solveWith(LpSolveContext.Production.copy(tuning = tuning.engine), tuning, observer)

    internal val pointHints = SearchCandidateHints(linear::preferredTruth)

    override fun initialize(context: SearchContext): ComponentResult {
        val opened = linear.initialize(context)
        if (opened !is ComponentResult.Consistent) return opened
        for (variable in 0 until model.numRealVars) {
            linear.addRealVariable(finite(model.realLower[variable]), finite(model.realUpper[variable]))
        }
        for (variable in 0 until model.numIntVars) {
            linear.addIntVariable(
                model.intBounds.lowerAsBigInteger(variable), model.intBounds.upperAsBigInteger(variable),
            )
        }
        for ((index, factor) in model.factors.withIndex()) {
            if (context.cancelled()) return ComponentResult.Indeterminate
            context.executionControls.cancellation.charge(source.exactForms[index].size + 1L)
            val loaded = when {
                factor is Clause -> clauses.add(factor.literals)
                factor.linearForm is LinearForm.Disjunction -> loadDisjunction(index, context)
                else -> checkNotNull(factor.linearForm).rows.withIndex().all { (position, row) ->
                    loadRow(row, source.exactForms[index][position])
                }
            }
            if (!loaded) return ComponentResult.Indeterminate
        }
        val stop = context.executionControls.cancellation
        return if (linear.beginQuery(context, stop, useDifferences = linear.pureDifferences)) {
            ComponentResult.Consistent
        } else {
            ComponentResult.Indeterminate
        }
    }

    private fun finite(bound: Double): BigFraction? = if (bound.isFinite()) BigFraction.ofDouble(bound) else null

    private fun loadRow(row: LinearRow, form: ExactRowForm): Boolean {
        if (row.activator != LinearRow.ALWAYS) {
            val terms = columnTerms(form)
            return linear.addGuardedRow(
                Lit.make(row.activator, true), terms, form.relation, columnBound(form), form.strict, reified = true,
            )
        }
        if (form.booleanLiterals.size != 1) {
            return linear.addRow(columnTerms(form), form.relation, columnBound(form), form.strict)
        }
        // Each side of the literal keeps the row over the numeric columns alone, so a difference stays one.
        val literal = form.booleanLiterals[0]
        return loadSide(form, literal, form.rhs - form.booleanCoefficients[0]) &&
            loadSide(form, literal xor 1, form.rhs)
    }

    private fun loadSide(form: ExactRowForm, literal: Int, bound: BigFraction): Boolean {
        if (form.ordered.isEmpty()) {
            if (!form.relation.holds(-bound.signum(), form.strict)) clauses.add(intArrayOf(literal xor 1))
            return true
        }
        return linear.addGuardedRow(literal, numericTerms(form), form.relation, bound, form.strict, reified = false)
    }

    private fun numericTerms(form: ExactRowForm): List<SourceBoundTerm> = List(form.ordered.size) { index ->
        val column = form.ordered.columnAt(index)
        SourceBoundTerm(
            if (column < model.numRealVars) SearchRealValue(column) else SearchIntValue(column - model.numRealVars),
            form.ordered.coefficientAt(index),
        )
    }

    private fun columnTerms(form: ExactRowForm): List<SourceBoundTerm> {
        if (!form.hasBooleanTerms) return numericTerms(form)
        return numericTerms(form) + form.booleanLiterals.indices.map { index ->
            val literal = form.booleanLiterals[index]
            val coefficient = form.booleanCoefficients[index]
            val column = booleanColumn(Lit.variable(literal))
            SourceBoundTerm(
                if (model.numIntVars == 0) SearchRealValue(column) else SearchIntValue(column),
                if (Lit.isPositive(literal)) coefficient else coefficient.negated(),
            )
        }
    }

    private fun columnBound(form: ExactRowForm): BigFraction {
        var bound = form.rhs
        for (index in form.booleanLiterals.indices) {
            if (!Lit.isPositive(form.booleanLiterals[index])) bound -= form.booleanCoefficients[index]
        }
        return bound
    }

    // The 0/1 column tied to a Boolean. A model without integers keeps it real, so its leaves stay continuous.
    private fun booleanColumn(variable: Int): Int {
        if (booleanColumns[variable] >= 0) return booleanColumns[variable]
        val integral = model.numIntVars > 0
        val column = if (integral) {
            linear.addIntVariable(BIG_ZERO, BIG_ONE)
        } else {
            linear.addRealVariable(BigFraction.ZERO, BigFraction.ONE)
        }
        val term = listOf(
            SourceBoundTerm(if (integral) SearchIntValue(column) else SearchRealValue(column), BigFraction.ONE),
        )
        linear.addGuardedRow(Lit.make(variable, true), term, LinearOp.GE, BigFraction.ONE, reified = false)
        linear.addGuardedRow(Lit.make(variable, false), term, LinearOp.LE, BigFraction.ZERO, reified = false)
        booleanColumns[variable] = column
        return column
    }

    private fun loadDisjunction(factor: Int, context: SearchContext): Boolean {
        val alternatives = ArrayList<Alternative>()
        for ((position, row) in checkNotNull(model.factors[factor].linearForm).rows.withIndex()) {
            val form = source.exactForms[factor][position]
            when {
                row.activator != LinearRow.ALWAYS -> return false

                form.ordered.isEmpty() && form.booleanLiterals.size <= 1 -> {
                    val literal = form.booleanLiterals.firstOrNull()
                    val whenFalse = form.relation.holds(-form.rhs.signum(), form.strict)
                    val whenTrue = if (literal == null) whenFalse else {
                        form.relation.holds(-(form.rhs - form.booleanCoefficients[0]).signum(), form.strict)
                    }
                    if (whenTrue && whenFalse) return true
                    if (whenTrue || whenFalse) {
                        val satisfying = checkNotNull(literal)
                        alternatives += alternative(if (whenTrue) satisfying else satisfying xor 1)
                    }
                }

                form.relation == LinearOp.EQ -> {
                    val variable = context.allocateBoolean() ?: return false
                    val selector = alternative(Lit.make(variable, true))
                    if (!linear.addGuardedRow(
                            selector.literal, columnTerms(form), LinearOp.EQ, columnBound(form), reified = false,
                        )
                    ) return false
                    alternatives += selector
                }

                else -> {
                    val terms = columnTerms(form)
                    val bound = columnBound(form)
                    val upper = form.relation != LinearOp.GE
                    val lower = form.relation != LinearOp.LE
                    val strict = form.strict || form.relation == LinearOp.NE
                    if (upper) alternatives += side(terms, bound, upper = true, strict, context) ?: return false
                    if (lower) alternatives += side(terms, bound, upper = false, strict, context) ?: return false
                }
            }
        }
        clauses += IntArray(alternatives.size) { alternatives[it].literal }
        disjunctions += alternatives
        return true
    }

    private fun alternative(literal: Int) =
        Alternative(literal, SearchDecision.Bool(literal), SearchDecision.Bool(literal xor 1))

    private fun side(
        terms: List<SourceBoundTerm>,
        bound: BigFraction,
        upper: Boolean,
        strict: Boolean,
        context: SearchContext,
    ): Alternative? {
        val split = SourceBoundAtom.boundSplit(context, terms, bound, upper, strict) ?: return null
        linear.registerSplit(split.positive)
        linear.registerSplit(split.negative)
        val holds = if (upper) split.positive else split.negative
        val fails = if (upper) split.negative else split.positive
        return Alternative(holds.literal, SearchDecision.Theory(holds), SearchDecision.Theory(fails))
    }

    override fun assertBoolean(literal: Int, context: SearchContext): ComponentResult =
        linear.assertBoolean(literal, context)

    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
        linear.assert(decision, context)

    override fun retract(decisionLevel: Int) = linear.retract(decisionLevel)

    override fun onRestart(context: SearchContext) = linear.onRestart(context)

    override fun propagate(context: SearchContext): ComponentResult {
        while (clauses.isNotEmpty()) {
            val added = context.addLemma(SearchExplanation(clauses.last()))
            if (added !is ComponentResult.Consistent) return added
            clauses.removeAt(clauses.lastIndex)
        }
        return linear.propagate(context)
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        if (finiteIntVars.any { isUnfixed(it, context) }) return null
        for (alternatives in disjunctions) {
            if (alternatives.any { context.litTruth(it.literal) == true }) continue
            val open = alternatives.filter { context.litTruth(it.literal) == null }
            val chosen = open.firstOrNull { linear.literalHoldsAtPoint(it.literal) } ?: open.firstOrNull()
                ?: return null
            return listOf(chosen.holds, chosen.fails)
        }
        return linear.nextBranch(context)
    }

    private fun isUnfixed(variable: Int, context: SearchContext): Boolean {
        val lower = context.intLowerBound(variable)
        return lower == null || lower != context.intUpperBound(variable)
    }

    override fun check(context: SearchContext): ComponentCheck {
        val complete = (0 until model.numBoolVars).none { context.boolValue(it) == null } &&
            finiteIntVars.none { isUnfixed(it, context) } &&
            disjunctions.all { alternatives -> alternatives.any { context.litTruth(it.literal) == true } }
        return if (complete) linear.check(context) else ComponentCheck.Indeterminate
    }

    override fun contributeModel(model: SearchModel, context: SearchContext) {
        val source = this.model
        val ints = Array(source.numIntVars) { linear.currentIntValue(it) ?: return }
        val reals = List(source.encodingSourceRealCount) { linear.currentRealValue(it) ?: return }
        val bools = BooleanArray(source.numBoolVars) { context.boolValue(it) == true }
        modelContribution?.invoke(ExactLiraAssignment(bools, ints, reals), model)
    }

    override fun close() = linear.close()
}
