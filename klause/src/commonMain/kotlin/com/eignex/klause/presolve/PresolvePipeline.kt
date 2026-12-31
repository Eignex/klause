package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.isClausal
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.admitsPresolveComponentProof
import com.eignex.klause.lp.bounding.presolveComponentProof
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.baked
import com.eignex.klause.propagation.reusesBake
import com.eignex.klause.propagation.supportsPropagation
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.LpHarvestReport
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.AtomicCells
import kotlin.time.TimeSource

private const val COMPONENT_PROOF_PASS = "presolve-component-proof"

/**
 * The outcome of [PresolvePipeline.run]: the transformed [problem], a [reconstruct] that lifts a solution
 * of it back to the original variable space, the [stats], and [changed] — false when presolve altered
 * nothing (the caller keeps its original, untransformed handle).
 */
class PresolveOutcome(
    val problem: Problem,
    val reconstruct: (Sample) -> Sample,
    val stats: PresolveStats,
    val changed: Boolean,
    /**
     * The objective after exact affine substitution and Boolean namespace extension, or `null` when
     * the caller can retain its objective. Constants remain in source objective units.
     */
    val objective: LinearObjective? = null,
) {
    internal var mapping: SourceMapping =
        SourceMapping(problem, problem, TransformationGuarantees.IDENTITY, lift = reconstruct)
    internal var reusableBake: BakedProblem? = null
}

/**
 * The presolve driver, independent of any front-end representation. Presolve and the LP-relaxation harvest
 * iterate to a fixpoint, since a harvest's proven tightenings can unlock further reductions; a round runs
 * only when the previous harvest tightened the problem, up to a bounded number of harvest rounds.
 */
object PresolvePipeline {

    // Source-safe presolve, the single phase every route is planned from, so it runs once per solve. Limited
    // to `PresolvePass.Capability.SOURCE`: passes that read finite domains or root deductions stay behind
    // the bake. `finiteLane` marks a phase that `run` continues, so it applies the finite lane's policy.
    internal fun prepareSource(
        problem: Problem,
        config: PresolveConfig = PresolveConfig.DEFAULT,
        linearObjective: LinearObjective? = null,
        solutionSetSensitive: Boolean = false,
        cancellation: ExecutionControl = ExecutionControl.Never,
        presolveBudget: PresolveBudget? = null,
        finiteLane: Boolean = false,
        solutionCoverage: Boolean = false,
        allowRealColumnReductions: Boolean = finiteLane && !solutionSetSensitive && !solutionCoverage,
    ): PreparedSource {
        // An already-baked model reached this boundary through a finite preparation that ran the phase,
        // so running it again would re-derive the same fixpoint at full cost.
        val rewriteObjective = (finiteLane || allowRealColumnReductions) && !solutionSetSensitive
        if (problem is BakedProblem) {
            return PreparedSource.unchanged(problem, presolveBudget, rewriteObjective, solutionCoverage)
        }
        val tuning = config.tuning
        presolveBudget?.tuning = tuning
        val mark = TimeSource.Monotonic.markNow()
        val context = PresolveContext.of(
            linearObjective,
            solutionSetSensitive,
            problem.hasSymmetryBreaking,
            transformObjective = rewriteObjective,
            solutionCoverage = solutionCoverage,
        )
            .withRealColumnReductions(
                allow = allowRealColumnReductions && !solutionSetSensitive && !solutionCoverage,
                realCoeffs = linearObjective?.realCoefficientValues?.takeIf { it.isNotEmpty() },
            )
            .withPresolveBudget(presolveBudget)
            .withKeepBinaryComparisons(config.keepsBinaryComparisons(finiteLane))
        val phaseControl = phaseCancellation(cancellation, presolveBudget)
        val hasDiscrete = problem.numBoolVars > 0 || problem.numIntVars > 0
        val sourceControl = if (finiteLane && hasDiscrete && presolveBudget != null) {
            val remaining = presolveBudget.remaining()
            // Reserve at least half the presolve budget for the finite root bake and finite rounds so a
            // heavy source pass cannot starve root propagation; unspent source allowance remains available.
            val sourceAllowance = if (remaining <= 0L) 0L else maxOf(1L, remaining / 2)
            presolveBudget.sliceWithoutStopObservation(sourceAllowance) or phaseControl
        } else {
            phaseControl
        }
        val presolved = config.withPassScope(sourceControl, presolveBudget) { scoped ->
            context.passScope = scoped.matrixScope
            Presolver.runSource(problem, scoped, context, sourceControl)
        }
        return PreparedSource(
            source = problem,
            problem = presolved.problem,
            infeasible = presolved.infeasible,
            objective = refit(presolved.objective ?: linearObjective, presolved.problem),
            passesFired = presolved.passesFired,
            rebuild = presolved.rebuild,
            budget = presolveBudget,
            config = config,
            elapsed = mark.elapsedNow(),
            transformObjective = rewriteObjective,
            solutionCoverage = solutionCoverage,
            sourceFactorIds = presolved.sourceFactorIds,
            objectiveAdjustment = presolved.objectiveAdjustment,
        )
    }

    /**
     * Run presolve over [problem] with [config], resolving effort against [linearObjective] and
     * [solutionSetSensitive]. [cancellation] caps every pass and LP solve.
     */
    fun run(
        problem: Problem,
        linearObjective: LinearObjective?,
        config: PresolveConfig,
        solutionSetSensitive: Boolean,
        cancellation: ExecutionControl = ExecutionControl.Never,
        presolveBudget: PresolveBudget? = null,
        randomSeed: Long? = null,
        sourcePreparation: LpSourcePreparation = LpSourcePreparation.ADMITTED,
    ): PresolveOutcome = run(
        prepareSource(
            problem, config, linearObjective, solutionSetSensitive, cancellation, presolveBudget, finiteLane = true,
        ),
        linearObjective,
        config,
        solutionSetSensitive,
        cancellation,
        randomSeed,
        sourcePreparation = sourcePreparation,
    )

    // Takes the prepared result so the source phase never runs twice, and spends the rest of the allowance
    // it ran under.
    @Suppress("LongParameterList")
    internal fun run(
        prepared: PreparedSource,
        linearObjective: LinearObjective?,
        config: PresolveConfig,
        solutionSetSensitive: Boolean,
        callerCancellation: ExecutionControl = ExecutionControl.Never,
        randomSeed: Long? = null,
        projections: PreparedFactorProjections? = null,
        sourcePreparation: LpSourcePreparation = LpSourcePreparation.ADMITTED,
        numericalLp: Boolean = false,
        captureSourceSignature: Boolean = true,
        lpTuning: LpTuning = LpTuning.DEFAULT,
        optimizationRoot: Boolean = false,
        solveCancellation: ExecutionControl = callerCancellation,
        optionalMaterialization: Boolean = false,
    ): PresolveOutcome {
        val problem = prepared.source
        val sourceProblem = prepared.problem
        val presolveBudget = prepared.budget
        val tuning = config.tuning
        presolveBudget?.tuning = tuning
        val cancellation = phaseCancellation(callerCancellation, presolveBudget)
        // Resolved once and threaded through the context so every rebuild re-derives the probing.
        val bakeConfig = BakeConfig.from(config)
        var currentObjective = prepared.objective ?: linearObjective
        var context = PresolveContext.of(
            currentObjective,
            solutionSetSensitive,
            sourceProblem.hasSymmetryBreaking,
            transformObjective = prepared.transformObjective,
            solutionCoverage = prepared.solutionCoverage,
        )
            .withBakeConfig(bakeConfig)
            .also { it.passScope = config.matrixScope }
            .withPresolveBudget(presolveBudget)
            .withKeepBinaryComparisons(config.keepsBinaryComparisons(finiteLane = true))
        val harvestPlan = if (config.resolved(PresolvePass.LP_HARVEST, context)) {
            LpPlan(bounding = true, variableShaving = true, objectiveShaving = true)
        } else {
            null
        }
        val automaticClausalSatisfaction = harvestPlan != null &&
            config.overrides[PresolvePass.LP_HARVEST] != true && linearObjective == null && problem.isClausal()
        val objective = currentObjective ?: LinearObjective()

        // On coupled wide integer domains the bake would narrow toward a refutation one step per round, O(span).
        // The root LP certifies infeasibility from the declared domains in one LP solve via an exact
        // Farkas ray; the relaxation contains every integer solution, so the verdict is the bake's. An
        // isolated wide output with bounded integer inputs uses the ordinary bake.
        val sourceProjections = projections?.forEngineView(sourceProblem)
        val (wideCoupling, rootInfeasible) = presolveBudget.observePreparation(
            PresolvePreparationStage.PRE_BAKE_LP_FEASIBILITY, PresolveLane.SOURCE, sourceProblem,
            preBakeSlice(cancellation, presolveBudget),
        ) { token, observation ->
            val wide = needsWideDomainLp(sourceProblem)
            val result = if (!prepared.infeasible && wide) {
                lpRootInfeasibleReporting(
                    sourceProblem, objective, LpPlan(bounding = true, sourcePreparation = sourcePreparation), token,
                    randomSeed, projections = sourceProjections,
                    numericalLp = numericalLp, lpTuning = lpTuning,
                ).also { if (it.infeasible) observation.preparationRefuted() }
            } else {
                observation?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
                LpRootInfeasibleResult(infeasible = false, stats = LpStats())
            }
            wide to result
        }
        // A refutation before the bake is the verdict; the bake and rounds would only re-derive it at O(span).
        if (prepared.infeasible || rootInfeasible.infeasible) {
            val stats = prepared.snapshotStats(captureSourceSignature)
            return outcome(
                sourceProblem,
                prepared.mapping,
                stats.copy(infeasible = true, lpStats = stats.lpStats.mergedWith(rootInfeasible.stats)),
                changed = true,
                objective = refit(currentObjective, sourceProblem),
                reconstruct = { it },
            )
        }

        // On coupled wide domains, OBBT collapses each domain in one solve per bound so the
        // bake does not narrow it one step per round. Solution-set preserving, so sound before the bake.
        val rootBounds = if (wideCoupling) {
            presolveBudget.observePreparation(
                PresolvePreparationStage.PRE_BAKE_LP_BOUNDS, PresolveLane.SOURCE, sourceProblem,
                preBakeSlice(cancellation, presolveBudget), output = { it.problem },
            ) { token, observation ->
                lpRootBoundsReporting(
                    sourceProblem, objective, LpPlan(bounding = true, sourcePreparation = sourcePreparation), token,
                    randomSeed, minimumSpan = sourceProblem.settings.largeSpanThreshold,
                    projections = sourceProjections,
                    numericalLp = numericalLp,
                    maxFruitlessColumns = if (presolveBudget != null) {
                        tuning.maxFruitlessPreBakeColumns
                    } else {
                        Int.MAX_VALUE
                    },
                    lpTuning = lpTuning,
                ).also { result ->
                    if (result.problem !== sourceProblem) observation?.outcome = PresolveInvocationOutcome.CHANGED
                }
            }
        } else {
            LpRootBoundsResult(sourceProblem, LpStats())
        }
        val prebaked = rootBounds.problem
        val prebakeLpStats = rootInfeasible.stats.mergedWith(rootBounds.stats)

        // A pure-real model has no finite variables for root propagation, binary substitution, or
        // finite-only passes, so the completed source fixpoint already ran every eligible pass.
        if (problem !is BakedProblem &&
            prebaked === sourceProblem &&
            prebaked.numBoolVars == 0 &&
            prebaked.numIntVars == 0 &&
            config.overrides[PresolvePass.LP_HARVEST] != true
        ) {
            return outcome(
                prebaked,
                prepared.mapping,
                prepared.snapshotStats(captureSourceSignature).copy(lpStats = prebakeLpStats),
                changed = prebaked !== problem,
                objective = refit(currentObjective, prebaked),
            )
        }

        // Step 0: the deferred base bake, after the pre-bake LP steps that must precede it. A no-op for an
        // reusable baked projection.
        val bakeStart = TimeSource.Monotonic.markNow()
        var componentProofStats: LpStatsSink? = null
        var componentRefuted = false
        var baseBakeComplete = false
        val bake = presolveBudget.observePreparation(
            PresolvePreparationStage.ROOT_BAKE, PresolveLane.FINITE, prebaked, cancellation,
            output = { it?.second ?: prebaked },
        ) { token, observation ->
            val selected = projections?.forEngineView(prebaked)
            val propagationSupported = selected?.supportsPropagation ?: prebaked.factors.all {
                BuiltInPropagationProjectionProvider.select(it) != null
            }
            if (!propagationSupported) {
                observation?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
                return@observePreparation null
            }
            val reuse = prebaked is BakedProblem && prebaked.reusesBake(selected?.providers, selected)
            val root = if (reuse) {
                prebaked as BakedProblem
            } else {
                ComponentRootBake.bakeRoot(prebaked, selected, presolveBudget, token, optimizationRoot) ?: run {
                    observation.preparationInterrupted()
                    return@observePreparation null
                }
            }
            baseBakeComplete = reuse || (observation?.interrupted != true && (presolveBudget != null || !token()))
            if (!numericalLp && harvestPlan != null && presolveBudget != null &&
                (bakeConfig.probeIntBounds || bakeConfig.probeIntHoles) && root.baked is PropagationResult.Implied &&
                root.admitsPresolveComponentProof(token, lpTuning.bounding)
            ) {
                val grant = presolveBudget.remaining() / tuning.preProbingLpBudgetDivisor
                if (grant > 0L) {
                    val stats = LpStatsSink(LpRoute.ROOT)
                    componentProofStats = stats
                    val proofToken = presolveBudget.sliceWithoutStopObservation(grant) or token
                    componentRefuted = presolveComponentProof(root, proofToken, randomSeed, stats, lpTuning)
                }
            }
            val explicit = if (componentRefuted) RootBaker.provenInfeasible(root, bakeConfig)
            else RootBaker.reseed(root, bakeConfig, token, tuning, config.passScope)
            val boundedProbing = config.emphasis == PresolveEmphasis.DEFAULT && currentObjective == null &&
                config.overrides[PresolvePass.PROBE_INT_HOLES] == null &&
                config.overrides[PresolvePass.PROBE_INT_BOUNDS] == null
            val probed = if (boundedProbing) {
                RootBaker.reseedBounded(explicit, bakeConfig, token, tuning)
            } else {
                explicit
            }
            if (probed.baked is PropagationResult.Unsat) observation.preparationRefuted()
            root to probed
        }
        val bakeElapsed = bakeStart.elapsedNow()
        if (bake == null) {
            val mapping = if (prebaked === sourceProblem) prepared.mapping else
                prepared.mapping.then(SourceMapping(sourceProblem, prebaked, TransformationGuarantees.IDENTITY))
            return outcome(
                prebaked,
                mapping,
                prepared.snapshotStats(captureSourceSignature).copy(
                    lpStats = prebakeLpStats,
                    bakeElapsed = bakeElapsed,
                ),
                changed = prebaked !== problem,
                objective = refit(currentObjective, prebaked),
            )
        }
        val (baked, seeded) = bake
        var mapping = prepared.mapping.then(SourceMapping(sourceProblem, seeded, TransformationGuarantees.IDENTITY))
        val firedPasses = LinkedHashSet<String>() // pass ids that fired, across all rounds, in first-fire order
        prepared.passesFired.forEach { firedPasses.add(it.id) }
        if (componentRefuted) firedPasses.add(COMPONENT_PROOF_PASS)
        val runBinarySub = config.resolved(PresolvePass.SUBSTITUTE_BINARY_COLUMNS, context)
        var current = seeded
        var harvest = LpHarvestReport() // the LP harvest's own contribution, summed over rounds
        var harvestStats = prebakeLpStats
        componentProofStats?.let { harvestStats = harvestStats.mergedWith(it.snapshot()) }
        var infeasible = current.baked is PropagationResult.Unsat
        // On a pure clausal optimization model whose root bake derived no new Boolean deductions, every applicable
        // pass already ran in `prepareSource`; skip re-running the same pass schedule over unchanged clauses.
        val skipFiniteClausalOptimization = problem !is BakedProblem &&
            prebaked === sourceProblem &&
            seeded === baked &&
            currentObjective != null &&
            config.emphasis == PresolveEmphasis.DEFAULT &&
            config.overrides.isEmpty() &&
            harvestPlan == null &&
            current.numIntVars == 0 &&
            current.numRealVars == 0 &&
            current.isClausal() &&
            (current.rootDeductions as? PropagationResult.Implied)?.isEmpty != false
        var round = 0
        while (!infeasible && !skipFiniteClausalOptimization && round++ < tuning.maxPresolveHarvestRounds &&
            !cancellation()
        ) {
            fun harvestPass(
                input: BakedProblem,
                cost: LinearObjective?,
                token: ExecutionControl,
            ): LpHarvestResult? = harvestPlan?.let {
                token.presolveBudget().observeTransform(
                    PresolvePass.LP_HARVEST, input, token,
                    // Cardinality rewrites strengthen clause relaxations; propagator-only symmetry adds no LP rows.
                    eligible = {
                        val skipContinuous = config.overrides[PresolvePass.LP_HARVEST] != true &&
                            input.numBoolVars == 0 && input.numIntVars == 0 && input.numRealVars > 0
                        val allowClausal = !automaticClausalSatisfaction ||
                            input.factors.any { factor -> factor is Cardinality }
                        !skipContinuous && allowClausal
                    },
                    unchanged = { LpHarvestResult(input, LpHarvestReport(), LpStats()) },
                    output = { result -> result.problem },
                    refuted = { result ->
                        result.report.rootInfeasible ||
                            result.problem.baked is PropagationResult.Unsat
                    },
                ) {
                    lpHarvestReporting(
                        input,
                        cost ?: LinearObjective(),
                        it.copy(sourcePreparation = sourcePreparation),
                        bakeConfig,
                        token,
                        randomSeed,
                        numericalLp = numericalLp,
                        lpTuning = lpTuning,
                    ).also { result ->
                        token.presolveBudget()?.activeInvocation?.let { invocation ->
                            invocation.narrowedColumns = result.report.boundsShaved
                            if (result.report.skipped) invocation.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
                        }
                    }
                }
            }

            fun finitePasses(token: ExecutionControl) = Presolver.runInternal(
                current,
                config,
                context,
                token,
                runBinarySubstitution = round == 1 && runBinarySub,
                materializationCancellation = if (optionalMaterialization) token else solveCancellation,
                admitMaterialization = optionalMaterialization,
            )

            // The LP pass may overlap binary substitution and the finite matrix schedule. Only the
            // original columns, objective and factors justify using that result after the join.
            val scope = config.matrixScope
            val available = cancellation.admission?.quotaAvailable ?: 0L
            val share = available / tuning.maxPassSliceDivisor.coerceAtLeast(2)
            var speculative: LpHarvestResult? = null
            val pre = if (scope != null && !cancellation.workScheduled && presolveBudget != null &&
                harvestPlan != null && share > 0L && (!automaticClausalSatisfaction ||
                    current.factors.any { it is Cardinality })
            ) {
                val child = PresolveBudget(share).also { it.tuning = tuning }
                val deadline = cancellation.deadline()
                val primary = presolveBudget.sliceWithoutStopObservation(available - share) or cancellation
                var finite: Presolved? = null
                val obsolete = AtomicCells.newLong()
                var retain = false
                try {
                    scope.forkJoin(2) { lane ->
                        if (lane == 0) {
                            val result = finitePasses(primary)
                            finite = result
                            // A rebuild invalidates this LP. Stop only the speculative pass, including
                            // when the submitting lane would otherwise start it during the join.
                            if (result.infeasible || result.problem !== current ||
                                (result.objective != null && result.objective !== currentObjective)
                            ) obsolete.store(1)
                        } else {
                            val stop = ExecutionControl {
                                obsolete.load() != 0L || scope.isCancelled || deadline?.hasPassedNow() == true
                            }
                            if (!stop()) speculative = harvestPass(current, currentObjective, child.orSpent(stop))
                        }
                    }
                    val result = checkNotNull(finite)
                    retain = obsolete.load() == 0L && !cancellation()
                    result
                } finally {
                    if (!retain) speculative = null
                    child.lastInvocation?.matrixAnalysis = mapOf("ConcurrentPass" to 1L)
                    presolveBudget.settlePass(child, retain)
                }
            } else finitePasses(cancellation)
            // A rebuilt root must not retain the worker's spent grant or its execution scope.
            speculative?.let { harvest ->
                val root = harvest.problem
                if (root !== current) {
                    val published = BakedProblem.overSameColumns(
                        root, root.rootIntDomainsInPlace, root.factors,
                        trustedRootDeductions = root.rootDeductions,
                        trustedRootBakeComplete = root.rootBakeComplete,
                        alreadyFolded = root.alreadyFolded,
                        impliedFactorMask = root.impliedFactorMask,
                        cancellation = cancellation,
                    )
                    speculative = LpHarvestResult(published, harvest.report, harvest.stats)
                }
            }
            currentObjective = refit(pre.objective ?: currentObjective, pre.problem)
            context = context.withObjective(currentObjective)
            infeasible = infeasible || pre.infeasible
            val harvestResult = if (infeasible) null else speculative
                ?: harvestPass(pre.problem, currentObjective, cancellation)
            harvestResult?.let {
                harvestStats = harvestStats.mergedWith(it.stats)
            }
            val harvested = harvestResult?.problem ?: pre.problem
            infeasible = infeasible || harvested.baked is PropagationResult.Unsat ||
                harvestResult?.report?.rootInfeasible == true
            mapping = mapping.then(pre.mapping)
            if (harvested !== pre.problem) {
                mapping = mapping.then(SourceMapping(pre.problem, harvested, TransformationGuarantees.IDENTITY))
            }
            if (pre.problem === current && harvested === pre.problem) break
            pre.passesFired.forEach { firedPasses.add(it.id) }
            harvestResult?.let { harvest += it.report }
            current = harvested
            // A no-op harvest means the next round's presolve would re-derive the same fixpoint, so stop.
            if (harvested === pre.problem) break
        }
        // The base bake is not a presolve reduction (the solve boundary re-runs it), so when nothing beyond it
        // changed, report no change and let the caller keep its raw problem.
        val onlyBaseBake = current === seeded && prebaked === sourceProblem && seeded === baked
        if ((current === sourceProblem || onlyBaseBake) && sourceProblem === problem && !infeasible) {
            // The step-0 bake still ran; reporting its time keeps that cost from being misattributed to
            // the rest of the phase on a no-op presolve.
            return outcome(
                problem,
                SourceMapping(problem, problem, TransformationGuarantees.IDENTITY),
                PresolveStats(bakeElapsed = bakeElapsed, lpStats = harvestStats),
                changed = false,
                reconstruct = { it },
            ).also {
                if (onlyBaseBake && baseBakeComplete) it.reusableBake = baked
            }
        }

        val passes = firedPasses.toList() +
            (if (!harvest.isEmpty) listOf("lp-harvest") else emptyList())
        val stats = PresolveStats(
            passes = passes,
            constraintsRemoved = problem.factors.size - current.factors.size,
            infeasible = infeasible || harvest.rootInfeasible,
            lpHarvest = harvest.takeUnless { it.isEmpty },
            componentProofRefuted = componentRefuted,
            lpStats = harvestStats,
            bakeElapsed = bakeElapsed,
        )
        return outcome(current, mapping, stats, changed = true, objective = refit(currentObjective, current))
    }

    private fun outcome(
        problem: Problem,
        mapping: SourceMapping,
        stats: PresolveStats,
        changed: Boolean,
        objective: LinearObjective? = null,
        reconstruct: (Sample) -> Sample = { mapping.reconstructFrom(problem, it) },
    ): PresolveOutcome = PresolveOutcome(problem, reconstruct, stats, changed, objective).also { it.mapping = mapping }
}

private fun refit(objective: LinearObjective?, problem: Problem): LinearObjective? {
    if (objective == null || objective.boolWeightValues.size >= problem.numBoolVars) return objective
    return objective.copy(boolWeights = objective.boolWeightValues.copyOf(problem.numBoolVars))
}

// Whatever token the caller built, the phase's work lands in its own budget.
private fun phaseCancellation(cancellation: ExecutionControl, budget: PresolveBudget?): ExecutionControl =
    budget?.orSpent(cancellation) ?: cancellation

private fun needsWideDomainLp(problem: Problem): Boolean {
    val threshold = problem.settings.largeSpanThreshold
    if (PresolveShared.maxIntSpan(problem) <= threshold) return false
    val wide = BooleanArray(problem.numIntVars) { v ->
        val domain = problem.finiteIntDomain(v)
        val span = domain.max - domain.min
        domain.min < domain.max && (span < 0L || span > threshold)
    }
    for (factor in problem.factors) {
        var first = -1
        for (v in factor.intVars) {
            if (!wide[v]) continue
            if (factor.variables.reals.isNotEmpty()) return true
            if (first >= 0 && v != first) return true
            first = v
        }
    }
    return false
}

// Half of what remains, like the round engine's per-pass policy: these LPs run before any pass, and one the
// LP cannot close would otherwise spend the whole allowance and yield nothing when cancelled mid-solve.
private fun preBakeSlice(cancellation: ExecutionControl, budget: PresolveBudget?): ExecutionControl = budget?.let {
    it.slice(it.remaining() / 2) or cancellation
} ?: cancellation
