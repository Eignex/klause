package com.eignex.klause.theory

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveCursor
import com.eignex.klause.lp.engine.LpSolveStep
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchExecutionControlAdapter
import com.eignex.klause.solver.search.SearchExecutionControls
import com.eignex.klause.solver.search.SearchNodeDisposition
import com.eignex.klause.solver.search.SearchNodePolicy
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.selectedFactorProjections
import com.eignex.klause.theory.AbsRealCompletion.Result
import com.eignex.klause.theory.qflra.PreparedExactLiraComponentFactory
import com.eignex.klause.theory.qflra.prepareExactLiraSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.counting
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

// Completes the real coordinates of a fixed discrete point by an exact search over the linear encodings of the
// source's real relations: a witness holds every relation exactly, and a refutation shows that no such point exists.
internal class AbsRealCompletion(
    private val source: Problem,
    private val encoders: PreparedFactorProjections = source.selectedFactorProjections(),
) {
    // The number of real coordinates of the source, which every point of the search assigns.
    val realCount: Int get() = source.numRealVars

    sealed interface Result {
        class Witness(val reals: List<BigFraction>) : Result
        data object Refuted : Result
        data object Undecided : Result
    }

    class Completed(val result: Result, val work: Long)

    fun complete(
        sample: Sample,
        cancellation: ExecutionControl,
        controls: SearchExecutionControls? = null,
        solveContext: LpSolveContext = LpSolveContext.Production,
    ): Completed {
        var work = 0L
        val counted = cancellation.counting { units ->
            work = if (units > Long.MAX_VALUE - work) Long.MAX_VALUE else work + units
        }
        val search = encoding(sample, counted)?.let { prepareSearch(sample, it, counted) }
        val found = search?.openSearch(null, counted, controls ?: SearchExecutionControlAdapter(counted), solveContext)
            ?.use { cursor -> (cursor.advance() as LpSolveStep.Completed).value } ?: Result.Undecided
        return Completed(if (counted()) Result.Undecided else found, work)
    }

    // The minimization of `sum(costs(r) * x(r))` over the source reals at `sample`'s discrete coordinates.
    fun optimize(
        sample: Sample,
        costs: List<BigFraction>,
        solveContext: LpSolveContext = LpSolveContext.Production,
    ): RealLeafOptimization = RealLeafOptimization(this, sample, costs, solveContext)

    // The completion model at `sample`'s discrete coordinates, or null when an encoder declines or `cancellation` stops
    // the encoding.
    fun encoding(sample: Sample, cancellation: ExecutionControl): Problem? =
        encoders.finiteLinearModel(sample, cancellation)

    fun prepareSearch(sample: Sample, encoding: Problem, stop: ExecutionControl): PreparedLeafRealSearch? {
        val factors = ArrayList<Factor>()
        factors.addAll(encoding.factors)
        for (id in 0 until source.numBoolVars) {
            if (stop()) return null
            stop.charge(1)
            factors += Clause(intArrayOf(Lit.make(id, sample.boolValue(id))))
        }
        for (id in 0 until source.numIntVars) {
            if (stop()) return null
            stop.charge(1)
            factors += ExactSearchRow.of(intArrayOf(Term.ofIntVar(id)), listOf(BigFraction.ONE), LinearOp.EQ,
                BigFraction.of(sample.exactIntValue(id), BIG_ONE))
        }
        val model = encoding.rebindEncoding(encoding, factors.toTypedArray(), null)
        val factory = prepareExactLiraSource(model, stop) ?: return null
        return PreparedLeafRealSearch(factory, model.numBoolVars, source.numRealVars)
    }
}

internal class PreparedLeafRealSearch(
    private val base: PreparedExactLiraComponentFactory,
    private val booleanCount: Int,
    private val realCount: Int,
) {
    fun openSearch(
        cutoff: ExactSearchRow?,
        cancellation: ExecutionControl,
        controls: SearchExecutionControls = SearchExecutionControlAdapter(cancellation),
        solveContext: LpSolveContext = LpSolveContext.Production,
    ): LpSolveCursor<Result> = LpSolveCursor {
        var work = 0L
        val counted = cancellation.counting { units ->
            work = if (units > Long.MAX_VALUE - work) Long.MAX_VALUE else work + units
        }
        val metered = object : SearchExecutionControls by controls {
            override val cancellation: ExecutionControl = counted
        }
        val factory = if (cutoff == null) base else base.withTrailingFactor(cutoff, counted)
            ?: return@LpSolveCursor Result.Undecided
        factory.open { assignment, values ->
            assignment.ints.forEachIndexed { id, value ->
                values.contribute(SearchExactIntValue(SourceIntId(id)), value)
            }
            assignment.reals.forEachIndexed { id, value ->
                values.contribute(SearchExactRealValue(SourceRealId(id)), value)
            }
        }.use { component ->
            component.solveWith(solveContext)
            val session = SearchComponentSet(listOf(component)).session(cancellation = counted,
                atoms = SearchAtomRegistry(booleanCount), executionControls = metered)
            when (session.initialize()) {
                is ComponentResult.Conflict -> Result.Refuted
                ComponentResult.Indeterminate -> Result.Undecided
                ComponentResult.Consistent -> {
                    val run = session.openRun(booleanCount, nodePolicy = object : SearchNodePolicy {
                        override fun beforeBranch(context: SearchContext): SearchNodeDisposition =
                            if (shouldPause(work)) SearchNodeDisposition.Pause else SearchNodeDisposition.Expand
                    })
                    run.pauseBeforeDecision = { shouldPause(work) }
                    var result = run.next()
                    while (result == SearchRunEvent.Paused) {
                        pauseAt(work)
                        if (counted()) return@LpSolveCursor Result.Undecided
                        result = run.next()
                    }
                    when (val found = result) {
                        SearchRunEvent.Exhausted -> Result.Refuted
                        is SearchRunEvent.Indeterminate, SearchRunEvent.Paused -> Result.Undecided
                        is SearchRunEvent.Satisfied -> {
                            val reals = List(realCount) { id ->
                                found.model.valueOf(SearchExactRealValue(SourceRealId(id)))
                                    ?: return@LpSolveCursor Result.Undecided
                            }
                            if (counted()) Result.Undecided else Result.Witness(reals)
                        }
                    }
                }
            }
        }
    }
}

// Whether a fixed discrete point needs a search to complete the reals: an absolute value, a finite membership, a
// leaf-enforced extremum or a product with unguarded finite choices states a disjunction that no single linear
// relaxation decides.
internal fun Problem.requiresRealCompletionSearch(): Boolean = factors.any {
    (it is Abs && it.isReal) || it is RealFiniteDomain || (it is ArrayMinMax && it.isReal && it.leafEnforced) ||
        (it is Product && it.isReal && it.finiteChoices != null && !it.finiteChoices.hasGuards)
}

// Whether a fixed discrete point's reals can have an optimum off the leaf LP: a relation the completion search needs,
// or a disjunction, disequality or strict row over a real, whose sides the LP states as one closed region.
internal fun Problem.statesRealChoices(): Boolean = requiresRealCompletionSearch() || factors.any { factor ->
    factor.variables.reals.isNotEmpty() && (factor.linearForm is LinearForm.Disjunction ||
        factor.linearRows.any { it.strict || it.relation == LinearOp.NE })
}
