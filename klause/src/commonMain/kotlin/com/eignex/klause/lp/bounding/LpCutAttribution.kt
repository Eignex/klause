package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.cut.CutContext
import com.eignex.klause.lp.cut.CutSeparator
import com.eignex.klause.lp.cut.SharedCut
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.LpDeductionCertificate
import com.eignex.klause.lp.engine.TableauCutRequest
import com.eignex.klause.lp.engine.TableauCutSolver
import com.eignex.klause.lp.engine.hasIntegralObjective
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.result.LpCutRecipe
import com.eignex.klause.solver.result.LpPhaseStats
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

internal fun LpEngine.beginCutAttribution(route: LpRoute) {
    sink.lp.cutLifecycle.recipe = route
    sink.lp.cutLifecycle.kind = when {
        params.lpPlan.componentOwnership -> LpCutRecipe.COMPONENT
        ordinaryCutSeparation -> LpCutRecipe.ORDINARY
        else -> LpCutRecipe.STRUCTURAL
    }
}

internal fun LpEngine.constructCuts(separator: CutSeparator, context: CutContext): List<Cut> =
    sink.lp.cutLifecycle.measure(separator.family, "CONSTRUCTION") {
        separator.separate(context).map { it.withFamily(separator.family) }.also { cuts ->
            sink.lp.cutLifecycle.event(separator.family, "CONSTRUCTION", "CANDIDATE", cuts.size.toLong())
        }
    }

// One extraction serves both families. Each requested family records it inclusively, as families sharing a solve
// do, and records only its own rounding as construction.
internal fun LpEngine.constructTableauCuts(
    simplex: TableauCutSolver,
    gomory: Boolean,
    mir: Boolean,
    maxCuts: Int,
    cancellation: ExecutionControl,
): List<Cut> {
    if (!gomory && !mir) return emptyList()
    val lifecycle = sink.lp.cutLifecycle
    val families = listOfNotNull(CutFamily.GOMORY.takeIf { gomory }, CutFamily.MIR.takeIf { mir })
    val started = TimeSource.Monotonic.markNow()
    var completed = false
    val cuts = try {
        simplex.tableauCuts(TableauCutRequest(if (gomory) maxCuts else 0, if (mir) maxCuts else 0,
            cancellation, ::noteRootOverhead)).also { completed = true }
    } finally {
        if (!completed) {
            val failed = LpPhaseStats(calls = 1L, nanos = started.elapsedNow().inWholeNanoseconds,
                outcomes = mapOf("FAILED" to 1L))
            for (family in families) lifecycle.observe(family, "EXTRACTION", failed)
        }
    }
    val metrics = cuts.metrics
    val source = when {
        metrics.factorizations > 0 -> "FACTORIZED"
        metrics.declinedFactorizations > 0 -> "DECLINED"
        metrics.liveRows > 0 -> "LIVE"
        else -> "NO_ROWS"
    }
    val extraction = LpPhaseStats(calls = 1L, nanos = metrics.extractionNanos, work = metrics.extractionWork,
        outcomes = mapOf(source to 1L))
    for (family in families) {
        val mirFamily = family == CutFamily.MIR
        val familyCuts = cuts.family(mirFamily)
        val nanos = if (mirFamily) metrics.mirNanos else metrics.gomoryNanos
        lifecycle.observe(family, "EXTRACTION", extraction)
        lifecycle.observe(family, "CONSTRUCTION", LpPhaseStats(calls = 1L, nanos = nanos,
            outcomes = mapOf("COMPLETED" to 1L)))
        lifecycle.event(family, "CONSTRUCTION", "CANDIDATE", familyCuts.size.toLong())
    }
    return cuts.gomory.map { it.withFamily(CutFamily.GOMORY) } + cuts.mir.map { it.withFamily(CutFamily.MIR) }
}

internal fun LpEngine.mapGlobalCut(cut: Cut, relaxation: LpRelaxation): Cut? =
    sink.lp.cutLifecycle.measure(cut.family, "VERIFICATION") {
        SharedCut.fromCut(cut, relaxation)?.toCut(relaxation).also {
            sink.lp.cutLifecycle.event(cut.family, "VERIFICATION", if (it == null) "DECLINED" else "MAPPED")
        }
    }

internal fun LpEngine.activateCutAttribution(relaxation: LpRelaxation) {
    val families = relaxation.sourceMap?.parentFamilies().orEmpty()
    sink.lp.cutLifecycle.families = families.values.toSet()
    noteNodeOverhead(families.size.toLong())
}

internal fun LpEngine.observeCutUse(
    relaxation: LpRelaxation,
    certificate: LpDeductionCertificate?,
    outcome: String,
) {
    if (certificate == null) return
    val families = relaxation.sourceMap?.parentFamilies() ?: return
    for ((row, family) in families) {
        if (params.cancellation()) break
        if (certificate.dualNonzeroRow(row)) sink.lp.cutLifecycle.event(family, "CHECKED_USE", outcome)
    }
    noteNodeOverhead(families.size.toLong())
}

internal fun LpEngine.observeCutRayUse(relaxation: LpRelaxation, ray: LongArray) {
    val families = relaxation.sourceMap?.parentFamilies() ?: return
    for ((row, family) in families) {
        if (params.cancellation()) break
        if (row in ray.indices && ray[row] != 0L) sink.lp.cutLifecycle.event(family, "CHECKED_USE", "CONFLICT_PRUNE")
    }
    noteNodeOverhead(families.size.toLong())
}

internal fun LpEngine.observeAcceptedCutBoundUse(
    relaxation: LpRelaxation,
    certificate: LpDeductionCertificate?,
    duals: DoubleArray,
    required: BigFraction,
    outcome: String,
) {
    val certified = certificate?.let {
        val integral = if (numericalDeductions) {
            it.integralObjectiveRows() != null
        } else {
            relaxation.model.hasIntegralObjective()
        }
        if (integral) {
            it.objectiveBoundCeil(relaxation.objectiveConstant)?.let(BigFraction::ofLong)
        } else it.exactObjectiveBound() + BigFraction.ofLong(relaxation.objectiveConstant)
    }
    if (certified != null && certified >= required) {
        observeCutUse(relaxation, certificate, outcome)
        return
    }
    val families = relaxation.sourceMap?.parentFamilies() ?: return
    for ((row, family) in families) {
        if (params.cancellation()) break
        if (row in duals.indices && duals[row] != 0.0) {
            sink.lp.cutLifecycle.event(family, "CHECKED_USE", "SAFE_$outcome")
        }
    }
    noteNodeOverhead(families.size.toLong())
}

internal fun LpEngine.observeCutFill(fill: Double, rows: Int) {
    sink.lp.cutLifecycle.shared("FILL", LpPhaseStats(calls = 1L,
        outcomes = mapOf("SOLVE_MAX_RATIO_MICROS_SUM" to (fill * 1_000_000.0).toLong(), "ROWS" to rows.toLong())))
}
