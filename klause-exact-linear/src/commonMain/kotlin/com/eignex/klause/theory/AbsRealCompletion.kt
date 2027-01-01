package com.eignex.klause.theory

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.relaxation.LeafRealResult
import com.eignex.klause.lp.relaxation.provesUnbounded
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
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
import com.eignex.klause.solver.validation.RealOptimizationResult
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.theory.AbsRealCompletion.Result
import com.eignex.klause.theory.qflra.PreparedExactLiraComponentFactory
import com.eignex.klause.theory.qflra.prepareExactLiraSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.WorkCursor
import com.eignex.klause.util.work.counting
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.numbers.BigFraction

// Completes the real coordinates of a fixed discrete point by an exact search over the linear encodings of the
// source's real relations: a witness holds every relation exactly, and a refutation shows that no such point exists.
internal class AbsRealCompletion(
    private val source: Problem,
    private val encoders: PreparedFactorProjections = source.selectedEncoderProjections(),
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
            ?.complete() ?: Result.Undecided
        return Completed(if (counted()) Result.Undecided else found, work)
    }

    // A witness attains an objective that reads only the fixed coordinates.
    fun checkedLeaf(
        sample: Sample,
        stop: ExecutionControl,
        context: LpSolveContext,
        realArithmetic: (ExecutionControl) -> ExactRationalArithmetic,
        controls: SearchExecutionControls? = null,
        charge: (Long) -> Unit,
    ): LeafRealResult? {
        val completed = complete(sample, stop, controls, context)
        charge(completed.work)
        return when (val result = completed.result) {
            Result.Refuted -> LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray())
            Result.Undecided -> null
            is Result.Witness -> verified(sample, result.reals, realArithmetic, controls?.cancellation)?.let {
                LeafRealResult(LpVerdict.ATTAINED_OPTIMUM, it.reals, result.reals)
            }
        }
    }

    // An unproved ray still supplies a point. Only optimizing search consumes the direction.
    fun checkedOptimum(
        sample: Sample,
        result: RealOptimizationResult,
        realArithmetic: (ExecutionControl) -> ExactRationalArithmetic,
        objective: LinearObjective? = null,
    ): LeafRealResult? {
        val reals = when (result) {
            RealOptimizationResult.Refuted -> return LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray())
            is RealOptimizationResult.Optimum -> result.reals
            is RealOptimizationResult.Unbounded -> result.reals
            is RealOptimizationResult.Undecided -> result.incumbent ?: return null
        }
        val point = verified(sample, reals, realArithmetic) ?: return null
        if (result is RealOptimizationResult.Optimum) {
            return LeafRealResult(LpVerdict.ATTAINED_OPTIMUM, point.reals, reals)
        }
        if (result is RealOptimizationResult.Unbounded && objective != null &&
            source.provesUnbounded(objective, point, result.direction)
        ) return LeafRealResult(LpVerdict.UNBOUNDED, point.reals, reals, result.direction)
        return LeafRealResult(LpVerdict.FEASIBLE, point.reals, reals,
            unattainedInfimum = (result as? RealOptimizationResult.Undecided)?.infimum)
    }

    private fun verified(
        sample: Sample,
        reals: List<BigFraction>,
        realArithmetic: (ExecutionControl) -> ExactRationalArithmetic,
        stop: ExecutionControl? = null,
    ): Sample? {
        val point = sample.copy(reals = DoubleArray(reals.size) { reals[it].toDouble() }, exactReals = reals)
        val checked = verifyRealCoordinates(source, point, stop ?: ExecutionControl.Never, realArithmetic)
        return point.takeIf { checked is Verification.Accepted }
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
        val factors = factorsFixing(source, sample, encoding, stop) ?: return null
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
    ): WorkCursor<Result> = WorkCursor {
        var work = 0L
        val counted = cancellation.counting { units ->
            work = if (units > Long.MAX_VALUE - work) Long.MAX_VALUE else work + units
        }
        val metered = object : SearchExecutionControls by controls {
            override val cancellation: ExecutionControl = counted
        }
        val factory = if (cutoff == null) base else base.withTrailingFactor(cutoff, counted)
            ?: return@WorkCursor Result.Undecided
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
                        if (counted()) return@WorkCursor Result.Undecided
                        result = run.next()
                    }
                    when (val found = result) {
                        SearchRunEvent.Exhausted -> Result.Refuted
                        is SearchRunEvent.Indeterminate, SearchRunEvent.Paused -> Result.Undecided
                        is SearchRunEvent.Satisfied -> {
                            val reals = List(realCount) { id ->
                                found.model.valueOf(SearchExactRealValue(SourceRealId(id)))
                                    ?: return@WorkCursor Result.Undecided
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
@InternalKlauseApi
fun Problem.requiresRealCompletionSearch(): Boolean = factors.any {
    (it is Abs && it.isReal) || it is RealFiniteDomain || (it is ArrayMinMax && it.isReal && it.leafEnforced) ||
        (it is Product && it.isReal && it.finiteChoices?.hasGuards == false)
}

// Whether a fixed discrete point's reals can have an optimum off the leaf LP: a relation the completion search needs,
// or a disjunction, disequality or strict row over a real, whose sides the LP states as one closed region.
@InternalKlauseApi
fun Problem.statesRealChoices(): Boolean = requiresRealCompletionSearch() || factors.any { factor ->
    factor.variables.reals.isNotEmpty() && (factor.linearForm is LinearForm.Disjunction ||
        factor.linearRows.any { it.strict || it.relation == LinearOp.NE })
}
