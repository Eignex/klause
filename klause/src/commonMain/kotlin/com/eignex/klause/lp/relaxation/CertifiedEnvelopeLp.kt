package com.eignex.klause.lp.relaxation

import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactBasisMetrics
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundTrail
import com.eignex.klause.lp.engine.LpCertificationGrant
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpCertifierCost
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.LpRefinementLimits
import com.eignex.klause.lp.engine.LpRefinementRequest
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.ProductionLpCertificationPolicy
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.engine.certifyBoundConflict
import com.eignex.klause.lp.engine.certifyLpResult
import com.eignex.klause.lp.engine.verifyRationalCertificate
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction

// The adapter's lifetime is one immutable source/query scope. No envelope or certificate escapes it.
internal class CertifiedEnvelopeLp private constructor(
    private var state: LpExactState,
    val variables: Int,
    private val control: ExecutionControl,
    private val projection: EnvelopeLpProjection,
    private val remainingWork: (() -> Long)?,
) : AutoCloseable {
    private var witness = 0L
    private var owner: LpScopedSolver? = null
    private var closed = false

    // Numerical stages enforce their grants internally and report cost through metrics.
    private val numericalControl = if (remainingWork == null) control else object : ExecutionControl(control) {
        override val accounting: WorkMeter? get() = null
    }
    val rows: Int get() = state.model.m

    fun interval(column: Int): EnvelopeInterval {
        val bounds = state.model.column(column).bounds
        return EnvelopeInterval(bounds.lower?.number?.value, bounds.upper?.number?.value)
    }

    fun positive(column: Int): Boolean {
        val lower = state.model.column(column).bounds.lower ?: return false
        return lower.number.value.signum() > 0 || (lower.strict && lower.number.value.isZero)
    }

    fun narrow(column: Int, interval: EnvelopeInterval): Boolean {
        require(column in 0 until variables)
        control.charge(1L)
        if (closed || control()) return false
        val next = LpBoundTrail(state)
        val lo = interval.lower
        if (lo != null && !next.assertBound(column, false, ExactLpSide(ExactLpNumber.of(lo)), witness++, control)) {
            return false
        }
        val hi = interval.upper
        if (hi != null && !next.assertBound(column, true, ExactLpSide(ExactLpNumber.of(hi)), witness++, control)) {
            return false
        }
        return adopt(next.state)
    }

    fun solve(column: Int? = null, upper: Boolean = false): CertifiedLpResult? {
        require(column == null || column in 0 until variables)
        control.charge(state.model.numVars.toLong())
        if (closed || control()) return null
        val objective = ExactLpObjective(List(state.model.numVars) { id ->
            ExactLpNumber.of(if (id != column) 0L else if (upper) -1L else 1L)
        })
        val next = LpBoundTrail(state)
        if (!next.replaceObjective(objective, control)) return null
        val projected = projection.project(next.state) { witness++ }
        if (!adopt(projected)) return null
        if (state.conflict == null) {
            if (column != null && unboundedDirection(column, upper)) return null
            directPoint(column, upper)?.let { return it }
        }
        val numerical = owner ?: LpScopedSolver(state, numericalControl).also { owner = it }
        val claim = if (column == null) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM
        return if (remainingWork == null) numerical.solve(token = control, claim = claim).also {
            state = numerical.state
        } else solveFunded(numerical, claim, remainingWork)
    }

    private fun solveFunded(
        numerical: LpScopedSolver,
        claim: LpClaim,
        remaining: () -> Long,
    ): CertifiedLpResult? {
        certifyBoundConflict(state, control, ProductionLpCertificationPolicy, null, claim)?.let { return it }
        val ready = measurePreparation(numerical) { numerical.prepare(numericalControl, remaining()) }
        if (!ready || control()) return null
        val grant = remaining()
        if (grant <= 0L) return null
        val attempt = try {
            numerical.solveFloat(token = numericalControl, allowance = LpFloatAllowance(grant, iterations = 0))
        } finally {
            control.charge(numerical.lastMetrics.workOps)
            control.charge(numerical.lastMetrics.preparationOps)
            state = numerical.state
        } ?: return null
        if (control()) return null
        val model = workingModel(state) ?: return null
        if (control()) return null
        return certifyLpResult(model, attempt.first, attempt.second, cancellation = numericalControl,
            observer = EnvelopeCertificationMeter(control), claim = claim,
            refinement = LpRefinementRequest(numerical, numerical.refinementCache, LpRefinementLimits()),
            certificationGrant = { LpCertificationGrant(remaining(), Long.MAX_VALUE) })
            .takeUnless { control() }
    }

    fun append(rows: List<ExactRationalInequality>): Boolean {
        if (rows.isEmpty()) return true
        remainingWork?.let { return appendFunded(rows, it) }
        for (row in rows) {
            control.charge(row.columns.size.toLong() + 1L)
            if (closed || control()) return false
            val addition = scopedRow(row, state.rows.lastId + 1L)
            val numerical = owner
            if (numerical != null) {
                if (!numerical.append(addition, false, control)) return false
                state = numerical.state
            } else {
                val next = LpBoundTrail(state)
                if (!next.append(addition, false, control)) return false
                state = next.state
            }
            if (!projection.append(row)) {
                close()
                return false
            }
        }
        return true
    }

    private fun appendFunded(rows: List<ExactRationalInequality>, remaining: () -> Long): Boolean {
        val editWork = variables.toLong() + state.model.numVars + rows.sumOf { it.columns.size.toLong() + 1L }
        if (closed || control() || editWork >= remaining()) return false
        control.charge(editWork)
        val additions = rows.mapIndexed { index, row -> scopedRow(row, state.rows.lastId + index + 1L) }
        val numerical = owner
        if (numerical != null) {
            if (!measurePreparation(numerical) { numerical.append(emptyList(), additions, false, numericalControl) }) {
                return false
            }
            state = numerical.state
        } else {
            val next = LpBoundTrail(state)
            if (!next.append(emptyList(), additions, false, control)) return false
            state = next.state
        }
        for (row in rows) {
            if (!projection.append(row)) {
                close()
                return false
            }
        }
        return true
    }

    private fun scopedRow(row: ExactRationalInequality, id: Long): LpScopedRow = LpScopedRow(
        id,
        ExactLpRowTerms.fromColumns(row.columns) { ExactLpNumber.of(row.coefficients[it]) },
        ExactLpNumber.of(row.rhs),
        ExactLpColumn(ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L), row.strict)), integral = false),
        ExactLpRow(strict = row.strict),
    )

    override fun close() {
        if (closed) return
        closed = true
        owner?.close()
        owner = null
    }

    private fun adopt(next: LpExactState): Boolean {
        if (closed || control()) return false
        val numerical = owner
        if (numerical != null && !measurePreparation(numerical) { numerical.adopt(next, numericalControl) }) {
            return false
        }
        state = next
        return true
    }

    private inline fun <T> measurePreparation(numerical: LpScopedSolver, action: () -> T): T {
        val remaining = remainingWork ?: return action()
        numerical.restrictPreparation(LpCertificationGrant(remaining(), Long.MAX_VALUE))
        val before = numerical.metrics
        return try {
            action()
        } finally {
            val used = numerical.metrics
            control.charge((used.measuredPreparationWork - before.measuredPreparationWork).coerceAtLeast(0L))
        }
    }

    private fun unboundedDirection(column: Int, upper: Boolean): Boolean {
        val bounds = state.model.column(column).bounds
        if ((if (upper) bounds.upper else bounds.lower) != null) return false
        for (entry in state.model.columnEntries(column)) {
            control.charge(1L)
            if (control()) return true
            val sign = entry.number.value.signum()
            if (if (upper) sign > 0 else sign < 0) return false
        }
        // Every row is a*x + s = b with s unbounded above; this direction only increases its slack.
        return true
    }

    private fun directPoint(column: Int?, upper: Boolean): CertifiedLpResult? {
        val source = state
        val proposed = ArrayList<BigFraction>(variables)
        for (id in 0 until variables) {
            control.charge(1L)
            if (control()) return null
            proposed += proposalValue(source.model.column(id).bounds)
        }
        if (column != null) {
            val bounds = source.model.column(column).bounds
            proposed[column] = (if (upper) bounds.upper else bounds.lower)?.number?.value ?: return null
        }
        if (control()) return null
        if (projection.accepts(proposed)) checkedPoint(source, proposed, column)?.let { return it }
        if (control()) return null
        var trial = LpBoundTrail(source)
        var changed: Int? = null
        if (column != null) {
            val bounds = source.model.column(column).bounds
            val endpoint = (if (upper) bounds.upper else bounds.lower)?.number ?: return null
            if (!trial.assertBound(column, !upper, ExactLpSide(endpoint), witness++, control)) return null
            changed = column
        }
        val point = ArrayList<BigFraction>(variables)
        for (id in 0 until variables) {
            control.charge(1L)
            val projected = changed?.let { projection.project(trial.state, it) { witness++ } } ?: trial.state
            if (control() || projected.conflict != null) return null
            trial = LpBoundTrail(projected)
            val bounds = projected.model.column(id).bounds
            val value = proposalValue(bounds)
            val side = ExactLpSide(ExactLpNumber.of(value))
            changed = null
            if (bounds.lower?.number?.value != value) {
                if (!trial.assertBound(id, false, side, witness++, control)) return null
                changed = id
            }
            if (bounds.upper?.number?.value != value) {
                if (!trial.assertBound(id, true, side, witness++, control)) return null
                changed = id
            }
            point += value
        }
        return checkedPoint(source, point, column)
    }

    private fun checkedPoint(source: LpExactState, point: List<BigFraction>, column: Int?): CertifiedLpResult? {
        val defaults = ReconstructionLimits()
        fun limits() = remainingWork?.let { defaults.copy(maxWork = minOf(defaults.maxWork, it())) } ?: defaults
        val checked = if (column == null && remainingWork != null) {
            verifyRationalCertificate(source, point, ray = null, cancellation = control, limits = limits())
        } else {
            val model = workingModel(source)
            if (model == null || control()) return null
            verifyRationalCertificate(model, sourcePrimal = point, duals = List(model.m) { BigFraction.ZERO },
                cancellation = control, limits = limits())
        }
        control.charge(checked.metrics.work)
        if (control() || checked.witness == null ||
            (column != null && checked.bound?.value != checked.witness.objective)) return null
        return CertifiedLpResult(null, checked.bound, checked.witness, null, null, false, { null },
            reconstruction = checked.metrics)
    }

    private fun workingModel(source: LpExactState): LpModel? {
        val meter = LpProjectionMeter(workLimit = remainingWork?.invoke() ?: Long.MAX_VALUE, cancellation = control)
        return try {
            source.ownerWorkingModel(meter)
        } finally {
            control.charge(meter.work)
        }
    }

    private fun proposalValue(bounds: ExactLpBounds): BigFraction {
        val lo = bounds.lower
        val hi = bounds.upper
        return when {
            lo != null && lo.strict && hi != null -> (lo.number.value + hi.number.value) *
                BigFraction.ofLong(2).reciprocal()
            hi != null && hi.strict && lo != null -> (lo.number.value + hi.number.value) *
                BigFraction.ofLong(2).reciprocal()
            lo != null && (lo.number.value > BigFraction.ZERO || lo.strict) ->
                lo.number.value + if (lo.strict) BigFraction.ONE else BigFraction.ZERO
            hi != null && (hi.number.value < BigFraction.ZERO || hi.strict) ->
                hi.number.value - if (hi.strict) BigFraction.ONE else BigFraction.ZERO
            else -> BigFraction.ZERO
        }
    }

    companion object {
        fun prepare(
            bounds: List<EnvelopeInterval>,
            rows: List<ExactRationalInequality>,
            control: ExecutionControl,
            remainingWork: (() -> Long)? = null,
        ): CertifiedEnvelopeLp? {
            control.charge(bounds.size.toLong() + rows.size)
            if (control()) return null
            val columns = List(bounds.size) { ArrayList<ExactLpEntry>() }
            for ((index, row) in rows.withIndex()) {
                control.charge(row.columns.size.toLong() + 1L)
                if (control()) return null
                for (entry in row.columns.indices) {
                    columns[row.columns[entry]] += ExactLpEntry(index, ExactLpNumber.of(row.coefficients[entry]))
                }
            }
            val zero = ExactLpNumber.of(0L)
            val model = ExactLpModel(
                columns,
                rows.map { ExactLpNumber.of(it.rhs) },
                bounds.map { interval ->
                    ExactLpColumn(ExactLpBounds(
                        interval.lower?.let { ExactLpSide(ExactLpNumber.of(it)) },
                        interval.upper?.let { ExactLpSide(ExactLpNumber.of(it)) },
                    ), integral = false)
                } + rows.map { ExactLpColumn(ExactLpBounds(ExactLpSide(zero, it.strict)), integral = false) },
                rows.map { ExactLpRow(strict = it.strict) },
                ExactLpObjective(List(bounds.size + rows.size) { zero }),
            )
            if (control()) return null
            val projection = EnvelopeLpProjection(bounds.size, control)
            for (row in rows) if (!projection.append(row)) return null
            return CertifiedEnvelopeLp(LpExactState(model), bounds.size, control, projection, remainingWork)
        }
    }
}

private class EnvelopeCertificationMeter(private val control: ExecutionControl) : LpCertificationObserver {
    override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
        if (cost is LpCertifierCost.Metered) control.charge(cost.work)
    }

    override fun observeExactInput(accepted: Boolean) = Unit
    override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) = Unit
    override fun observeBasisVerification(metrics: ExactBasisMetrics) = control.charge(metrics.work)
    override fun observeContinuation(metrics: ExactContinuationMetrics) = control.charge(metrics.work)
}
