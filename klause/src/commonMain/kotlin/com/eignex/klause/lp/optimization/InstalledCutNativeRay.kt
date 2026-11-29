package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLp
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.SparseSourceLpPreparation
import com.eignex.klause.lp.SparseSourceLpMetrics
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.reconstructRational
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.abs
import kotlin.time.TimeSource.Monotonic

internal class InstalledCutNativeRay(
    private val coordinates: List<SourceCoordinate>,
    cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private val funding = SourceLpFunding(40_000_000L, 96L * 1024 * 1024)
    private val budget = SourceLpBudget(maxOperations = 2, funding = funding)
    private val stop = cancellation or ExecutionControl { funding.paused }
    private val policy = SparseSourceLpPolicy(quantum = 1_000_000L)

    fun recover(
        rows: List<ExactRationalInequality>, target: ExactRationalInequality,
        check: (List<BigFraction>) -> Boolean,
    ): List<BigFraction>? {
        val started = Monotonic.markNow()
        funding.grant(Long.MAX_VALUE)
        try {
            val costs = MutableList(coordinates.size) { BigFraction.ZERO }
            target.columns.forEachIndexed { index, column -> costs[column] = target.coefficients[index] }
            val candidate = budget.runSparse(stop, prepare = { token ->
                val packed = LinearAuthorityModel.prepare(rows, costs.size, token)
                    ?: return@runSparse SparseSourceLpPreparation(null, null, SparseSourceLpMetrics(0, 0, 0, 0, 0))
                SparseSourceLp.prepare(packed.rows, packed.columns, costs, BigFraction.ZERO, policy, token)
            }) { prepared, token ->
                val allowance = policy.funded(funding.remainingWork.coerceAtLeast(1L))
                val owner = LpScopedSolver(LpExactState(prepared.model), token, context = budget.context,
                    iterationLimit = allowance.iterations, workLimit = allowance.work)
                try {
                    if (!owner.enablePrimalDirectionDiagnostic(token)) return@runSparse null
                    repeat(32) {
                        if (token()) return@runSparse null
                        val attempt = owner.advanceFloat(policy.quantum, allowance, token, retainFundingStop = true)
                        budget.observe(floatWork = owner.lastMetrics.workOps)
                        if (owner.floatPaused) return@repeat
                        owner.lastFloatTermination?.let { observe("NativeRayTermination${it.name}", 1) }
                        if (owner.lastFloatTermination != LpFloatTermination.UNBOUNDED_CANDIDATE) return@runSparse null
                        val solver = attempt?.first ?: return@runSparse null
                        val ray = solver.recessionDirection ?: owner.diagnosticPrimalDirection
                            ?: return@runSparse null
                        return@runSparse if (ray.size >= coordinates.size) ray.copyOf(coordinates.size) else null
                    }
                    null
                } finally {
                    budget.observe(preparation = owner.metrics.preparationWork)
                    budget.closeOwner(owner)
                }
            } ?: return null
            if (stop() || candidate.any { !it.isFinite() }) return null
            observe("NativeRayCandidate", 1)
            val native = coordinates.indices.filter { candidate[it] != 0.0 }.joinToString(",") {
                "${coordinates[it].kind.name}/${coordinates[it].id}:${candidate[it]}"
            }
            println("FINITE_CUT_PROJECT_NATIVE_RAY candidate=$native")
            val largest = coordinates.indices.maxOf {
                if (coordinates[it].kind == SourceCoordinate.Kind.Real) abs(candidate[it]) else 0.0
            }
            if (largest == 0.0) return null
            for (scale in listOf(1.0, largest).distinct()) {
                for (tolerance in listOf(0.0, 1e-11, 1e-9, 1e-7)) {
                    val rational = candidate.mapIndexed { index, value ->
                        budget.observe(refinement = 1)
                        if (stop()) return null
                        if (coordinates[index].kind != SourceCoordinate.Kind.Real) BigFraction.ZERO
                        else reconstruct(value / scale, tolerance)
                    }
                    if (rational.any { it == null }) continue
                    val direction = rational.filterNotNull()
                    if (check(direction) && !stop()) {
                        observe("NativeRayReconstructed", 1)
                        return direction
                    }
                }
            }
            observe("NativeRayReconstructionDeclined", 1)
            return null
        } finally {
            observe("NativeRayWork", funding.spent)
            observe("NativeRayAllocation", funding.allocated)
            observe("NativeRayNanos", started.elapsedNow().inWholeNanoseconds)
        }
    }

    private fun reconstruct(value: Double, tolerance: Double): BigFraction? {
        if (tolerance == 0.0) return BigFraction.ofDouble(value)
        val proposed = reconstructRational(value, tolerance = tolerance,
            onStep = { budget.observe(refinement = 1) }) ?: return null
        return BigFraction.of(bigIntOf(proposed.numerator), bigIntOf(proposed.denominator))
    }
}
