package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.projection.selectedFactorProjections
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.PlannedSearch
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.neighborhood.ExactNeighborhood
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCompletion
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCondition
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodResult
import com.eignex.klause.solver.neighborhood.coordinateValues
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheorySolveState
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.finiteLinear
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.search.SearchLearnedDbParams
import com.eignex.klause.solver.validation.verifyOpenWitness
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.EncodedTheoryFactor
import com.eignex.klause.theory.qflra.ExactLiraSearchComponent
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import kotlin.coroutines.cancellation.CancellationException

internal class OpenExactNeighborhood(
    private val model: Problem,
    private val params: TheoryParams,
    private val objective: LinearObjective? = null,
    preparedSource: PreparedSourcePlan? = null,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
    private val invocation: () -> EngineInvocation? = { null },
) : ExactNeighborhoodCompletion, AutoCloseable {
    private val basePreparation = preparedSource
    private val witnessProjection = PropagationProblem(model,
        preparedSource?.factorProjections?.forEngineView(model) ?: model.selectedFactorProjections())
    private var prepared: PreparedSourcePlan? = null
    private var components: PreparedSearchComponents? = null
    private var encodingPreparationWork = 0L

    private fun prepare(stop: ExecutionControl): PreparedSearchComponents? {
        components?.let { return it }
        if (stop()) return null
        val construction = object : ExecutionControl() {
            override fun isCancelled(): Boolean = stop()
            override fun deadline() = stop.deadline()
            override val accounting: WorkMeter = WorkMeter { units ->
                encodingPreparationWork += units
                stop.charge(units)
            }
        }
        val retained = prepared ?: basePreparation?.takeUnless { it.decline == PreparedPlanDecline.RESOURCE }
        val source = (retained ?: model.prepareExecutionPlan(
            basePreparation?.factorProjections?.providers ?: model.selectedFactorProjections().providers,
            objective, cancellation = construction,
        )).prepareConditionedLinearQuery(construction) ?: return null
        if (stop()) return null
        val projection = requireNotNull(source.execution.finiteLinear)
        val working = projection.model
        val plan = projection.ownership
        val selected = PreparedSearchComponents(source, plan.cpSourceDomains(working))
        if (stop()) return null
        prepared = source
        components = selected
        return selected
    }

    private val queries = RetainedLinearQueries(model, params, objective, open = ::open)
    val exhausted: Boolean get() = queries.exhausted
    val declined: Boolean get() = queries.declined
    val work: Long get() = queries.work
    val stats: SolveStats get() = queries.stats
    val preparationWork: Long get() = encodingPreparationWork + (components?.preparationWork ?: 0)
    val sourcePrepared: Boolean get() = components?.sourcePrepared == true

    init {
        require(preparedSource == null || preparedSource.belongsTo(model)) {
            "completion preparation belongs to a different source"
        }
    }

    private fun open(stop: ExecutionControl, state: OpenTheorySolveState): PlannedSearch? {
        val source = prepare(stop) ?: return null
        if (!source.prepareSource(stop)) return null
        return source.open(maxChecks = params.maxLeaves, cancellation = stop,
            learnedDb = SearchLearnedDbParams(params.maxLearnedClauses, params.lbdGlue),
            smtStats = state.smt, theorySolveStop = stop).also { planned ->
            if (lpTuning != LpTuning.DEFAULT) {
                (planned.theory as? ExactLiraSearchComponent)?.solveWith(
                    LpSolveContext.Production.copy(tuning = lpTuning.engine),
                    lpTuning,
                )
            }
        }
    }

    fun <T> withCondition(condition: ExactNeighborhoodCondition, cancellation: ExecutionControl, action: () -> T): T =
        queries.withCondition(condition, cancellation, action)

    fun checkPoint(sample: Sample, cancellation: ExecutionControl): Verification<Sample, Unit> =
        queries.checkPoint(sample, cancellation)

    override fun check(
        condition: ExactNeighborhoodCondition,
        cancellation: ExecutionControl,
    ): ExactNeighborhoodResult {
        val result = queries.check(condition, cancellation)
        if (result !is ExactNeighborhoodResult.Witness) return result
        val stop = params.timeout.withAccounting(cancellation) or params.cancellation or cancellation
        if (stop()) return ExactNeighborhoodResult.Undecided
        val sample = result.sample
        val checked = try {
            if (sample.exactInts?.any { !it.fitsLong() } == true ||
                model.factors.any { it is ExactSearchRow || it is EncodedTheoryFactor }
            ) {
                verifyRealCoordinates(model, sample, stop)
            } else {
                verifyOpenWitness(model, sample, stop, witnessProjection)
            }
        } catch (_: CancellationException) {
            return ExactNeighborhoodResult.Undecided
        }
        val authoritative = if (checked is Verification.Indeterminate && !stop()) checkPoint(sample, stop) else checked
        if (authoritative !is Verification.Accepted || stop()) return ExactNeighborhoodResult.Undecided
        sample.witnessCertificate = invocation()?.let { binding ->
            require(binding.model.matches(ModelIdentity.of(model, objective)) &&
                (binding.sourceModel.sameModel(ModelIdentity.of(model)) || binding.preparedPlan.model === model)) {
                "neighborhood witness invocation has a different source objective"
            }
            EvidenceCertificate.published(CompletedEnginePublication.Witness(binding, sample,
                binding.linearObjective?.evaluateExact(sample)?.toDouble()))
        }
        return result
    }

    override fun close() = queries.close()

    fun search(
        adaptive: Boolean,
        seed: Long = 0,
        maximumMoves: Long = Long.MAX_VALUE,
        completion: ExactNeighborhoodCompletion = this,
        maximumImprovementMoves: Long? = null,
        nativeWork: () -> Long = { work },
        completionStats: () -> SolveStats = { stats },
        onClose: () -> Unit = ::close,
    ): ExactNeighborhood =
        ExactNeighborhood(model.numBoolVars, centers(), completion, objective,
            coordinateValues = model::coordinateValues, adaptive = adaptive, seed = seed,
            nodeBudget = params.nodeBudget?.allowance, maximumMoves = minOf(maximumMoves, params.maxFlips),
            maximumInstructions = params.maxInstructions ?: Long.MAX_VALUE,
            maximumImprovementMoves = maximumImprovementMoves, nativeWork = nativeWork,
            completionStats = completionStats, onClose = onClose,
            prepareBooleanCenter = if (completion === this) queries::prepareBooleanCenter else null,
            rootBooleanValue = queries::rootBooleanValue)

    private fun centers(): List<BigFraction> {
        val centers = MutableList(model.numIntVars + model.numRealVars) { BigFraction.ZERO }
        for (id in 0 until model.numIntVars) {
            val bounds = model.intBounds
            if (bounds.hasLower(id)) centers[id] = greater(centers[id], BigFraction.ofLong(bounds.lower(id)))
            if (bounds.hasUpper(id)) centers[id] = lesser(centers[id], BigFraction.ofLong(bounds.upper(id)))
        }
        for (id in 0 until model.numRealVars) {
            val coordinate = model.numIntVars + id
            BigFraction.ofDouble(model.realLower[id])?.let { centers[coordinate] = greater(centers[coordinate], it) }
            BigFraction.ofDouble(model.realUpper[id])?.let { centers[coordinate] = lesser(centers[coordinate], it) }
        }
        for (factor in model.factors) {
            for (row in factor.linearRows) {
                if (row.size != 1 || row.activator >= 0 || row.relation != LinearOp.EQ) continue
                val constants = row.constants as? IntegralConstants ?: continue
                val coefficient = constants.exactCoeff(0)
                if (coefficient == bigIntOf(0)) continue
                val value = BigFraction.of(constants.exactBound, coefficient)
                val ref = row.ref(0)
                if (Term.isInt(ref) && value.isInteger) centers[Term.intVar(ref)] = value
                if (Term.isReal(ref)) centers[model.numIntVars + Term.realVar(ref)] = value
            }
        }
        return centers
    }
}

internal fun LinearObjective.below(value: BigFraction): ExactSearchRow = objectiveBoundRow(value, strict = true)

internal fun LinearObjective.atMost(value: BigFraction): ExactSearchRow = objectiveBoundRow(value, strict = false)

private fun LinearObjective.objectiveBoundRow(value: BigFraction, strict: Boolean): ExactSearchRow {
    val refs = ArrayList<Int>()
    val coefficients = ArrayList<BigFraction>()
    for (id in boolWeightValues.indices) {
        if (boolWeightValues[id] != 0L) {
            refs += Term.ofLit(Lit.make(id, true))
            coefficients += BigFraction.ofLong(boolWeightValues[id])
        }
    }
    for (id in intCoefficientValues.indices) {
        if (intCoefficientValues[id] != 0L) {
            refs += Term.ofIntVar(id)
            coefficients += BigFraction.ofLong(intCoefficientValues[id])
        }
    }
    for (id in realCoefficientValues.indices) {
        if (realCoefficientValues[id] != 0.0) {
            refs += Term.ofRealVar(id)
            coefficients += requireNotNull(BigFraction.ofDouble(realCoefficientValues[id]))
        }
    }
    return ExactSearchRow.of(refs.toIntArray(), coefficients, LinearOp.LE,
        value - BigFraction.ofLong(constant), strict = strict)
}

private fun greater(left: BigFraction, right: BigFraction): BigFraction = if (left >= right) left else right

private fun lesser(left: BigFraction, right: BigFraction): BigFraction = if (left <= right) left else right
