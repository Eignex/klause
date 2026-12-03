package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SparseSourceLp
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.SparseSourceLpRowPolicy
import com.eignex.klause.lp.admittedSourcePoint
import com.eignex.klause.lp.engine.CertifiedLpBound
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpCertifierCost
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpPaidBranchBound
import com.eignex.klause.lp.engine.LpPhaseMetrics
import com.eignex.klause.lp.engine.LpProbeBranch
import com.eignex.klause.lp.engine.LpProbeMetrics
import com.eignex.klause.lp.engine.LpRootGuidancePhase
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal data class LinearAuthorityLpShape(
    val inputRows: Int, val rows: Int, val columns: Int, val admitted: Boolean,
    val sparse: Boolean = false, val phase: String? = null,
    val prepared: Boolean = true,
)

internal data class LinearAuthorityLpResult(
    val result: CertifiedLpResult,
    val boundWeights: List<BigFraction>?,
    val conflictWeights: List<BigFraction>?,
)

internal class LinearAuthorityLpGuidance(
    val result: LinearAuthorityLpResult,
    val point: List<BigFraction>?,
    val workingRows: Int,
    val paused: Boolean,
    val coordinateConflictWeights: List<BigFraction>? = null,
    val phase: LpRootGuidancePhase? = null,
    val termination: LpFloatTermination? = null,
    val nativePointPresent: Boolean? = null,
)

internal fun ExactLpBounds.projectGuidance(value: Double): BigFraction? {
    if (!value.isFinite()) return null
    val lower = this.lower?.number?.value
    val upper = this.upper?.number?.value
    return when {
        fixed -> checkNotNull(lower)
        lower != null && value <= lower.toDouble() -> lower
        upper != null && value >= upper.toDouble() -> upper
        else -> BigFraction.ofDouble(value)
    }
}

internal class LinearAuthorityLp(
    private val budget: SourceLpBudget,
    private val onShape: (LinearAuthorityLpShape) -> Unit = {},
    retain: Boolean = false,
    private val guidancePolicy: SparseSourceLpPolicy = SparseSourceLpPolicy(),
    private val onCutMetric: (String, Long) -> Unit = { _, _ -> },
    private val onPhase: (LpPhaseMetrics) -> Unit = {},
) : AutoCloseable {
    private var session = if (retain) LinearAuthoritySession(budget, onCutMetric) else null
    private var guidanceRows: List<ExactRationalInequality>? = null
    private var guidanceInactive: Set<Int> = emptySet()
    private var guidancePacked: LinearAuthorityModel? = null
    private var residualCompletion: LinearResidualCompletion? = null
    private var objectiveCompletion: LinearResidualCompletion? = null
    val preparations: Long get() = session?.preparations ?: 0L
    val reuses: Long get() = session?.reuses ?: 0L
    val callerAllocationDeclined: Boolean get() = session?.callerAllocationDeclined == true
    fun directionalGains(
        columns: IntArray, splits: LongArray, allowance: Long, cancellation: ExecutionControl,
        roundoffUlps: Int, checkedReference: BigFraction?, observe: (LpProbeMetrics) -> Unit,
    ) = session?.directionalGains(columns, splits, allowance, cancellation, roundoffUlps, checkedReference, observe)

    fun directionalGain(
        branch: LpProbeBranch, allowance: Long, cancellation: ExecutionControl,
        observe: (LpProbeMetrics) -> Unit,
    ) = session?.directionalGain(branch, allowance, cancellation, observe)

    fun liftPaidAlternative(
        parent: LinearAuthorityQuery,
        paid: LpPaidBranchBound,
        endpoint: BigFraction,
        cancellation: ExecutionControl,
    ): List<BigFraction>? {
        val emitted = session?.directionalRows(parent.context.scope) ?: return null
        val packed = guidancePacked?.takeIf {
            guidanceRows === parent.closureRows && guidanceInactive == parent.inactive
        } ?: return null
        val branch = paid.branch
        val sign = if (branch.upper) BigFraction.ONE else BigFraction.MINUS_ONE
        val row = ExactRationalInequality(intArrayOf(branch.column), listOf(sign), sign * endpoint)
        val child = LinearAuthorityModel.prepare(parent.closureRows + row, parent.costs.size, cancellation,
            parent.inactive) ?: return null
        // The split must change a coordinate side without changing the emitted row mapping.
        if (child.coordinateConflictWeights != null || child.rowIds != packed.rowIds) return null
        val dual = paid.bound.dualMultipliers ?: return null
        val expanded = emitted.sourceRowWeights(dual.map { it.negated() }, cancellation) ?: return null
        return child.lift(expanded, parent.costs.map { it.negated() }, cancellation)
    }

    fun invalidateGuidance() = session?.invalidateGuidance() ?: Unit
    private val observer = object : LpCertificationObserver {
        override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
            onCutMetric("${certifier.name}_${if (success) "CERTIFIED" else "DECLINED"}", 1L)
            if (cost is LpCertifierCost.Metered) onCutMetric("${certifier.name}_Work", cost.work)
        }
        override fun observePhase(metrics: LpPhaseMetrics) = onPhase(metrics)
        override fun observeExactInput(accepted: Boolean) = Unit
        override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) {
            onCutMetric("ComponentSolved", metrics.componentSolves.toLong())
            onCutMetric("ComponentReused", metrics.componentReuses.toLong())
            onCutMetric("ColdFactors", metrics.initialRefactorizations.toLong())
            onCutMetric("WarmFactors", metrics.warmStartRefactorizations.toLong())
            onCutMetric("BasisBuildWork", metrics.basisBuildWork)
            onCutMetric("BasisBuildDeclined", metrics.basisBuildDeclines)
            onCutMetric("BasisBuildUnmeasured", metrics.basisBuildUnmeasured)
            onCutMetric("FactorEntriesBuilt", metrics.factorEntriesBuilt)
        }
        override fun observeContinuation(metrics: ExactContinuationMetrics) {
            budget.observe(continuation = metrics.work)
            for ((phase, work) in metrics.workByPhase) {
                onCutMetric("Continuation${phase.name}_Work", work)
                onCutMetric("Continuation${phase.name}_Allocation", metrics.allocationByPhase[phase] ?: 0L)
            }
            onCutMetric("Continuation_${metrics.decline?.name ?: "COMPLETED"}", 1L)
        }
    }
    fun solve(
        rows: List<ExactRationalInequality>,
        costs: List<BigFraction>,
        constant: BigFraction,
        cancellation: ExecutionControl,
        inactive: Set<Int> = emptySet(),
        onDecline: (String) -> Unit = {},
        claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
    ): LinearAuthorityLpResult? {
        val retained = session
        var prepared: LinearAuthorityModel? = null
        return budget.runPrepared(cancellation, prepare = { token ->
            LinearAuthorityModel.prepare(rows, costs.size, token, inactive)?.also { prepared = it }
                ?.input(costs, constant)
        }, onDecline = onDecline) { token ->
            val packed = checkNotNull(prepared)
            val workingRows = packed.rows
            val zero = ExactLpNumber.of(0L)
            val objective = ExactLpObjective(
                costs.map(ExactLpNumber::of) + List(workingRows.size) { zero },
                ExactLpNumber.of(constant),
            )
            fun model() = ExactLpModel(
                costs.indices.map { column ->
                    workingRows.mapIndexedNotNull { index, row ->
                        row.columns.indexOf(column).takeIf { it >= 0 }?.let {
                            ExactLpEntry(index, ExactLpNumber.of(row.coefficients[it]))
                        }
                    }
                },
                workingRows.map { ExactLpNumber.of(it.rhs) },
                (if (retained == null) packed.columns else packed.columns.map {
                    it.copy(bounds = ExactLpBounds())
                }) + workingRows.map {
                    ExactLpColumn(ExactLpBounds(ExactLpSide(zero, it.strict)), integral = false)
                },
                workingRows.map { ExactLpRow(strict = it.strict) },
                objective,
            )
            val owner = if (retained != null) retained.bind(packed, objective, token, ::model)
                ?: return@runPrepared null else LpScopedSolver(LpExactState(model()), token, context = budget.context,
                iterationLimit = 1024, workLimit = 2_000_000L)
            val preparation = owner.metrics.preparationWork
            val refinement = owner.refinementCache.work
            try {
                val solved = owner.solve(token = token, observer = observer, claim = claim)
                val result = solved?.takeIf { result ->
                    result.exactPrimal?.admittedSourcePoint() != false &&
                        result.lowerBound?.let { listOf(it).admittedSourcePoint() } != false
                } ?: return@runPrepared null
                val boundWeights = result.bound?.dualMultipliers?.map { it.negated() }
                    ?.let { packed.lift(it, costs.map { cost -> cost.negated() }, token) }
                val conflict = result.rationalConflict
                val conflictMultipliers = if (conflict != null) {
                    MutableList(workingRows.size) { BigFraction.ZERO }.also { weights ->
                        for (id in conflict.rows.indices) weights[conflict.rows[id]] += conflict.multipliers[id]
                    }
                } else result.farkasRay?.map { BigFraction.ofLong(it).negated() }
                val conflictWeights = conflictMultipliers?.let {
                    packed.lift(it, List(costs.size) { BigFraction.ZERO }, token)
                }
                LinearAuthorityLpResult(result, boundWeights, conflictWeights)
            } finally {
                budget.observe(preparation = owner.metrics.preparationWork - preparation,
                    floatWork = owner.lastMetrics.workOps, refinement = owner.refinementCache.work - refinement)
                if (retained == null) budget.closeOwner(owner)
            }
        }.also {
            val workingRows = prepared?.rows?.size ?: rows.size
            onShape(LinearAuthorityLpShape(rows.size, workingRows, costs.size,
                budget.admitsDimensions(costs.size, workingRows.toLong()), prepared = prepared != null))
        }
    }

    fun advance(
        rows: List<ExactRationalInequality>,
        costs: List<BigFraction>,
        constant: BigFraction,
        scope: SourceScope,
        cancellation: ExecutionControl,
        inactive: Set<Int>,
        unconditionalRows: Boolean,
        paid: LpPaidBranchBound? = null,
        checkPaid: ((BigFraction, List<BigFraction>) -> Boolean)? = null,
    ): LinearAuthorityLpGuidance? {
        val retained = session ?: LinearAuthoritySession(budget, onCutMetric).also { session = it }
        if (cancellation()) {
            retained.close()
            return null
        }
        val packed = guidancePacked?.takeIf {
            guidanceRows === rows && guidanceInactive == inactive && it.columns.size == costs.size
        } ?: LinearAuthorityModel.prepare(rows, costs.size, cancellation, inactive)?.also {
            guidanceRows = rows
            guidanceInactive = inactive
            guidancePacked = it
        } ?: return null
        packed.coordinateConflictWeights?.let { weights ->
            retained.invalidateGuidance()
            val result = CertifiedLpResult(null, null, null, null, null, false, { null })
            return LinearAuthorityLpGuidance(LinearAuthorityLpResult(result, null, null), null,
                packed.rows.size, false, weights)
        }
        var phase: String? = null
        var workingRows = packed.rows.size
        var sourceAlreadyChecked = false
        val policy = if (unconditionalRows) guidancePolicy else
            guidancePolicy.copy(rowPolicy = SparseSourceLpRowPolicy.IDENTITY)
        val offered: ((ExactLpModel, SparseSourceLp, ExecutionControl) -> CertifiedLpBound?)? =
            if (paid == null || checkPaid == null) null else { model, prepared, token ->
                val bound = reusePaidBound(paid, model, prepared, packed, costs, token, checkPaid)
                sourceAlreadyChecked = bound != null
                bound
            }
        return retained.advance(
            packed, costs, constant, scope, cancellation, policy, observer, paidBound = offered,
        ) guideResult@{ guide, prepared, token ->
            guide.maxLuFill?.let {
                onCutMetric("QueryFillSamples", 1L)
                onCutMetric("QueryMaxFillRatioMicrosSum", (it * 1_000_000.0).toLong())
            }
            phase = guide.phase.name
            workingRows = prepared.emittedRowCount
            val bound = guide.bound?.takeIf { listOf(it.value).admittedSourcePoint() }
            val weights = bound?.takeUnless { sourceAlreadyChecked }?.dualMultipliers?.map { it.negated() }
                ?.let { prepared.sourceRowWeights(it, token) }
                ?.let { packed.lift(it, costs.map { cost -> cost.negated() }, token) }
            val conflict = guide.conflict
            val conflictWeights = conflict?.let {
                val multipliers = MutableList(prepared.emittedRowCount) { BigFraction.ZERO }
                for (id in it.rows.indices) multipliers[it.rows[id]] += it.multipliers[id]
                prepared.sourceRowWeights(multipliers, token)
                    ?.let { expanded -> packed.lift(expanded, List(costs.size) { BigFraction.ZERO }, token) }
            }
            val result = CertifiedLpResult(null, bound, null, null, conflict, false, { null },
                conflictSupport = guide.conflictSupport)
            val raw = guide.primal
            val point = raw?.indices?.map { column ->
                if (token()) return@guideResult null
                packed.columns[column].bounds.projectGuidance(raw[column]) ?: return@guideResult null
            }
            LinearAuthorityLpGuidance(LinearAuthorityLpResult(result, weights, conflictWeights), point,
                workingRows, guide.paused, phase = guide.phase, termination = guide.termination,
                nativePointPresent = raw != null)
        }.also {
            onShape(LinearAuthorityLpShape(rows.size, workingRows, costs.size, it != null,
                sparse = true, phase = phase))
        }
    }

    private fun reusePaidBound(
        paid: LpPaidBranchBound,
        current: ExactLpModel,
        prepared: SparseSourceLp,
        packed: LinearAuthorityModel,
        costs: List<BigFraction>,
        token: ExecutionControl,
        check: (BigFraction, List<BigFraction>) -> Boolean,
    ): CertifiedLpBound? {
        val funding = budget.funding ?: return null
        val matched = paid.match(current, token) { work ->
            if (work >= funding.availableWork) false else {
                budget.observe(preparation = work)
                true
            }
        }
        if (!matched) {
            onCutMetric("PaidChildModelDeclined", 1L)
            return null
        }
        val bound = paid.bound
        val bytes = 192L + 64L * (prepared.emittedRowCount.toLong() + costs.size)
        if (bytes > funding.remainingAllocation || token() || funding.paused) return null
        funding.charge(0L, bytes)
        if (!listOf(bound.value).admittedSourcePoint()) return null
        val weights = bound.dualMultipliers?.map { it.negated() }
            ?.let { prepared.sourceRowWeights(it, token) }
            ?.let { packed.lift(it, costs.map { cost -> cost.negated() }, token) } ?: return null
        if (!check(bound.value, weights) || token()) return null
        onCutMetric("PaidChildBoundConsumed", 1L)
        return bound
    }

    override fun close() {
        guidanceRows = null
        guidanceInactive = emptySet()
        guidancePacked = null
        residualCompletion?.close()
        residualCompletion = null
        objectiveCompletion?.close()
        objectiveCompletion = null
        session?.close()
    }

    fun recover(
        coordinates: List<SourceCoordinate>, point: List<BigFraction>, rows: List<ExactRationalInequality>,
        inactive: Set<Int>, cancellation: ExecutionControl, observe: (String, Long) -> Unit,
        progress: LinearPrimalRecoveryProgress,
    ): List<BigFraction>? = session?.withGuidance(cancellation) { token ->
        recoverLinearPrimal(coordinates, point, rows, inactive, token, complete = { residual, columns, active ->
            val retained = residualCompletion ?: LinearResidualCompletion(budget, guidancePolicy).also {
                residualCompletion = it
            }
            retained.complete(residual, columns.size, active, observe) {
                LinearAuthorityLp(budget, { shape ->
                    onShape(shape)
                    if (shape.prepared) {
                        observe("PrimalRecoveryComponentMaxColumns", shape.columns.toLong())
                        observe("PrimalRecoveryComponentMaxRows", shape.rows.toLong())
                        if (!shape.admitted) observe("PrimalRecoveryComponentDimension", 1L)
                    }
                }).use { completion ->
                    completion.solve(residual, List(columns.size) { BigFraction.ZERO }, BigFraction.ZERO, active,
                        onDecline = { observe("PrimalRecoveryExactAdmission$it", 1L) },
                        claim = LpClaim.FEASIBLE_COMPLETION)
                        ?.result?.exactPrimal?.take(columns.size)
                }
            }.also { progress.pending = retained.paused }
        }, observe = { stage, count ->
            if (stage == "PrimalRecoveryWork") budget.observe(refinement = count)
            if (stage == "PrimalRecoveryAllocation") budget.funding?.charge(0L, count)
            observe(stage, count)
        }, progress = progress)
    }

    fun refine(
        coordinates: List<SourceCoordinate>, point: List<BigFraction>, rows: List<ExactRationalInequality>,
        inactive: Set<Int>, costs: List<BigFraction>, cancellation: ExecutionControl, observe: (String, Long) -> Unit,
    ): List<BigFraction>? = session?.withGuidance(cancellation) { token ->
        refineLinearPrimal(coordinates, point, rows, inactive, costs, token, complete = { residual, objective, active ->
            val retained = objectiveCompletion ?: LinearResidualCompletion(budget, guidancePolicy,
                guidancePolicy.floating).also { objectiveCompletion = it }
            retained.complete(residual, objective.size, active, { stage, count ->
                observe(stage.replace("PrimalRecovery", "PrimalRefinement"), count)
            }, costs = objective, small = { null })
        }, observe = { stage, count ->
            if (stage == "PrimalRefinementWork") budget.observe(refinement = count)
            if (stage == "PrimalRefinementAllocation") budget.funding?.charge(0L, count)
            observe(stage, count)
        })
    }

    fun combination(
        rows: List<ExactRationalInequality>,
        coefficients: List<BigFraction>,
        rhs: BigFraction,
        strict: Boolean,
        cancellation: ExecutionControl,
    ): List<BigFraction>? {
        if (session != null) return LinearAuthorityLp(budget, onShape, onPhase = onPhase).use {
            it.combination(rows, coefficients, rhs, strict, cancellation)
        }
        val count = rows.size
        val constraints = ArrayList<ExactRationalInequality>()
        fun equality(values: List<BigFraction>, bound: BigFraction) {
            val ids = values.indices.filter { !values[it].isZero }.toIntArray()
            constraints += ExactRationalInequality(ids, ids.map { values[it] }, bound)
            constraints += ExactRationalInequality(ids, ids.map { values[it].negated() }, bound.negated())
        }
        for (column in coefficients.indices) {
            equality(rows.map { row ->
                row.columns.indexOf(column).let {
                    if (it < 0) BigFraction.ZERO else row.coefficients[it]
                }
            } + if (strict) listOf(BigFraction.ZERO) else emptyList(), coefficients[column])
        }
        equality(rows.map { it.rhs } + if (strict) listOf(BigFraction.ZERO) else emptyList(), rhs)
        val variables = count + if (strict) 1 else 0
        for (id in 0 until variables) {
            constraints += ExactRationalInequality(intArrayOf(id),
                listOf(BigFraction.MINUS_ONE), BigFraction.ZERO)
        }
        if (strict) {
            val selected = rows.indices.filter { rows[it].strict }
            if (selected.isEmpty()) return null
            constraints += ExactRationalInequality((selected + count).toIntArray(),
                List(selected.size) { BigFraction.MINUS_ONE } + BigFraction.ONE, BigFraction.ZERO)
            constraints += ExactRationalInequality(intArrayOf(count), listOf(BigFraction.ONE), BigFraction.ONE)
        }
        val result = solve(constraints, List(variables) {
            if (strict && it == count) BigFraction.MINUS_ONE else BigFraction.ZERO
        }, BigFraction.ZERO, cancellation,
            claim = if (strict) LpClaim.ATTAINED_OPTIMUM else LpClaim.FEASIBLE_COMPLETION) ?: return null
        val point = result.result.exactPrimal ?: return null
        if (strict && point[count] <= BigFraction.ZERO) return null
        return point.take(count)
    }
}
