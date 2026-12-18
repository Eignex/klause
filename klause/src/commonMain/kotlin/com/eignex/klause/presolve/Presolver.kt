package com.eignex.klause.presolve

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveShared.problemComplexity
import com.eignex.klause.presolve.PresolveShared.withPassDelta
import com.eignex.klause.presolve.PresolveShared.withSourcePassDelta
import com.eignex.klause.presolve.linear.CoefficientStrengthening
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.baked
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.isClausal
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.solver.result.PresolvePreparationStage
import com.eignex.klause.solver.result.PresolveSizeStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.bindStopControl

/**
 * Cost tier of a presolve pass. A [PresolveEmphasis] enables a set of tiers, so the level dial is "how
 * expensive a pass may be".
 */
enum class PresolveTiming {
    /** Cheap, run every round (bound/coefficient reductions, substitution). */
    FAST,

    /** Moderate cost (symmetry detection); run from the default level up. */
    MEDIUM,

    /** Expensive; run only at the aggressive level. */
    EXHAUSTIVE,
}

// The fixpoint is almost always reached well before.
internal const val MAX_PRESOLVE_ROUNDS = 16

// Integer-variable-to-factor ratio above which affine elimination caps its wide folds.
private const val UNDERDETERMINED_RATIO = 8

// Bake-time SAC probe budgets, in `propagate` calls. The capped tier bounds an EXHAUSTIVE pass enabled by
// override under a non-aggressive level; the aggressive tier is larger but still bounded.
internal const val CAPPED_PROBE_BUDGET_PER_VAR = 256
internal const val CAPPED_PROBE_TOTAL_BUDGET = 20_000
internal const val AGGRESSIVE_PROBE_BUDGET_PER_VAR = 4_096
internal const val AGGRESSIVE_PROBE_TOTAL_BUDGET = 250_000

// Entry analysis beyond a pass's explicit charges: one unit per factor and variable occurrence. Hosts cache
// it per factor revision and apply sound eligibility checks before charging.
internal fun passBaseUnits(factors: Array<Factor>): Long =
    factors.size.toLong() + factors.sumOf { it.structuralKeyWeight.toLong() }

// Per [passBaseUnits] unit, relative to one simplex operation, on top of the pass's own charges.
internal val PresolvePass.baseWorkWeight: Long
    get() = when (this) {
        PresolvePass.REMOVE_REDUNDANT -> 10L
        PresolvePass.FOLD_COMPARISON_CLAUSES -> 18L
        PresolvePass.BREAK_SYMMETRIES, PresolvePass.BREAK_OBJECTIVE_SYMMETRIES -> 16L
        PresolvePass.AGGREGATE_SUB_SUMS -> 11L
        PresolvePass.REDUCE_DIOPHANTINE, PresolvePass.DUAL_FIX -> 10L
        PresolvePass.REDUCE_STRUCTURAL -> 7L
        PresolvePass.ELIMINATE_AFFINE_SINGLETONS, PresolvePass.MERGE_DUPLICATE_COLUMNS -> 5L
        PresolvePass.PROJECT_SINGLETON_INEQUALITIES -> 3L
        PresolvePass.STRENGTHEN_COEFFICIENTS, PresolvePass.MERGE_AMO_CLIQUES, PresolvePass.DERIVE_XOR_UNITS -> 1L
        else -> DEFAULT_PASS_BASE_WORK_WEIGHT
    }

private const val DEFAULT_PASS_BASE_WORK_WEIGHT = 10L

private fun modelSizeOf(liveFactors: Int, problem: Problem): Long =
    liveFactors.toLong() + problem.numIntVars + problem.numBoolVars

private fun changedUnitsOf(
    delta: PassDelta,
    domains: Array<IntDomain>,
    realLower: DoubleArray,
    realUpper: DoubleArray,
    invocation: PresolveInvocation?,
): Long {
    var units = (delta.droppedIndices.size + delta.addedFactors.size).toLong()
    delta.domains?.let { next ->
        for (v in next.indices) {
            if (next[v] !== domains[v]) units++
            if (invocation == null) continue
            val previous = domains[v]
            if (next[v].min > previous.min || next[v].max < previous.max || next[v].valueCount < previous.valueCount) {
                invocation.narrowedColumns++
            }
            if (next[v].isFixed && !previous.isFixed) invocation.fixedColumns++
        }
    }
    units += narrowedRealColumns(realLower, realUpper, delta.realLower, delta.realUpper, invocation)
    return units
}

private fun narrowedRealColumns(
    prevLo: DoubleArray,
    prevHi: DoubleArray,
    nextLo: DoubleArray?,
    nextHi: DoubleArray?,
    invocation: PresolveInvocation?,
): Int {
    if (nextLo == null && nextHi == null) return 0
    var n = 0
    for (r in prevLo.indices) {
        val lo = nextLo?.get(r) ?: prevLo[r]
        val hi = nextHi?.get(r) ?: prevHi[r]
        if (lo != prevLo[r] || hi != prevHi[r]) {
            n++
            invocation?.let {
                it.narrowedColumns++
                if (lo.isFinite() && lo == hi && !(prevLo[r].isFinite() && prevLo[r] == prevHi[r])) {
                    it.fixedColumns++
                }
            }
        }
    }
    return n
}

private fun narrowedColumns(current: IntBounds, proved: IntBounds, invocation: PresolveInvocation?): Int {
    var n = 0
    for (v in 0 until proved.size) {
        val lower = proved.hasLower(v) && (!current.hasLower(v) || proved.lower(v) > current.lower(v))
        val upper = proved.hasUpper(v) && (!current.hasUpper(v) || proved.upper(v) < current.upper(v))
        if (lower || upper) {
            n++
            if (proved.hasLower(v) && proved.hasUpper(v) && proved.lower(v) == proved.upper(v)) {
                invocation?.let { it.fixedColumns++ }
            }
        }
    }
    return n
}

/** Runs enabled problem-transform passes to a bounded fixpoint. */
object Presolver {

    // Source passes return a [SourceDelta], which cannot name a finite domain or lift a sample, so nothing
    // here crosses the deferred bake boundary.
    internal fun runSource(
        problem: Problem,
        config: PresolveConfig,
        context: PresolveContext = PresolveContext.EMPTY,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): SourcePresolved {
        val passes = problemPasses(problem, config, context, PresolvePass.Capability.SOURCE)
        if (passes.isEmpty() || config.maxRounds == 0) return SourcePresolved(problem)
        if (cancellation()) return SourcePresolved(problem)
        val stop = if (cancellation.stopPolling == null) cancellation.bindStopControl() else cancellation
        var ctx = context.copy(preserveStructure = config.preserveStructure).withCancellation(stop)
            .withPresolveBudget(context.presolveBudget)
            .withAffinePivotOrder(config.affinePivotOrder)
        val host = object : PresolveRoundEngine.RoundHost {
            var current = problem

            // In the order the passes fired, which is the order [SourceRebuilds.compose] reverses.
            val rebuilds = ArrayList<SourceRebuilds>()
            var changed = 0L
            val entrySize = PresolveEntrySize(ctx.presolveBudget)
            val booleanPins = PresolveBooleanPins()
            val matrixBridge = MatrixSessionBridge(isFinite = false, passes = passes)
            var sourceOccurrences: SourcePresolveOccurrences? = null
            var parityInputs: ParityInputRevision? = null
            val linearInputs = LinkedHashMap<PresolvePass, LinearInputRevision>()

            override fun inputRevision(pass: PresolvePass): Long? {
                if (pass.tracksLinearInputs) {
                    val inputs = linearInputs.getOrPut(pass) {
                        LinearInputRevision(current, pass, ctx.presolveBudget?.orSpent(stop) ?: stop)
                    }
                    return inputs.current(current)
                }
                if (pass != PresolvePass.DERIVE_XOR_UNITS) return null
                val inputs = parityInputs ?: ParityInputRevision(
                    current, ctx.presolveBudget?.orSpent(stop) ?: stop,
                ).also { parityInputs = it }
                return inputs.current(current)
            }

            override fun runPass(pass: PresolvePass, slice: ExecutionControl?): PassOutcome {
                val token = (slice ?: ctx.cancellation).let { ctx.presolveBudget?.observeStops(it) ?: it }
                return ctx.presolveBudget.observeRoundPass(
                    pass, PresolveLane.SOURCE, token,
                    { current.presolveSize() },
                    {
                        pass.namespaceEligible(current) && pass.sourceEligible(current) &&
                            (pass != PresolvePass.ELIMINATE_AFFINE_SINGLETONS || matrixBridge.hasAffineWork(token))
                    },
                ) { invocation ->
                    val units = entrySize.units(current, token)
                    booleanPins.seed(entrySize.booleanPins)
                    invocation.recordEntries(units)
                    if (!token.payPresolveEntry(pass, entrySize.sourcePassUnits(pass, units))) {
                        return@observeRoundPass PassOutcome.UNFUNDED
                    }
                    if (token.presolveStopped()) return@observeRoundPass PassOutcome.UNCHANGED
                    val delta = applySource(pass, token)
                    if (delta.infeasible) return@observeRoundPass PassOutcome.INFEASIBLE
                    if (delta.isEmpty) {
                        trackAfterCompletedMiss(pass, invocation) { inputRevision(pass) }
                        return@observeRoundPass PassOutcome.UNCHANGED
                    }
                    invocation.recordDelta(current.factors, delta.droppedIndices, delta.addedFactors)
                    invocation.recordStructuralImpact(current, delta.droppedIndices, delta.addedFactors,
                        delta.rebuild, config.structuralImpactLimit, token)
                    val narrowedInts = delta.bounds?.let { narrowedColumns(current.intBounds, it, invocation) } ?: 0
                    invocation?.let { it.narrowedColumns += narrowedInts }
                    val narrowedReals = narrowedRealColumns(
                        current.realLower, current.realUpper, delta.realLower, delta.realUpper, invocation,
                    )
                    // A proved range can empty a column whose declaration it intersects, which refutes the
                    // model even though the pass itself only claimed a bound.
                    parityInputs?.recordDelta(
                        current.factors,
                        delta.droppedIndices,
                        delta.addedFactors,
                        deductionsChanged = delta.changesDeclarations,
                    )
                    for (inputs in linearInputs.values) {
                        inputs.recordDelta(
                            current.factors, delta.droppedIndices, delta.addedFactors,
                            deductionsChanged = delta.changesDeclarations,
                        )
                    }
                    if (!isMatrixPass(pass)) matrixBridge.syncExternalSourceDelta(delta, token)
                    current = current.withSourcePassDelta(delta) ?: return@observeRoundPass PassOutcome.INFEASIBLE
                    if (sourceOccurrences?.apply(delta, token) == false) sourceOccurrences = null
                    ctx = ctx.withObjective(delta.objective)
                    booleanPins.record(invocation, delta.addedFactors, entrySize::isBooleanPinned)
                    if (!delta.rebuild.isEmpty) rebuilds.add(delta.rebuild)
                    changed += delta.droppedIndices.size + delta.addedFactors.size + narrowedInts + narrowedReals
                    PassOutcome.CHANGED
                }
            }

            fun applySource(pass: PresolvePass, token: ExecutionControl): SourceDelta = when (pass) {
                PresolvePass.STRENGTHEN_COEFFICIENTS -> matrixBridge.runStrengthenSource(current, token)
                PresolvePass.REDUCE_DIOPHANTINE -> matrixBridge.runDiophantineSource(current, token)
                PresolvePass.REMOVE_REDUNDANT -> matrixBridge.runSubsumeSource(current, token)
                PresolvePass.ELIMINATE_AFFINE_SINGLETONS -> matrixBridge.runAffineSource(current, ctx, token)
                PresolvePass.AGGREGATE_SUB_SUMS -> matrixBridge.runAggregateSource(current, token)
                PresolvePass.SPARSIFY_LINEAR_ROWS -> matrixBridge.runSparsifySource(current, token)
                PresolvePass.DROP_DEPENDENT_EQUALITIES -> matrixBridge.runDependentSource(current, token)
                PresolvePass.PROJECT_SINGLETON_INEQUALITIES -> matrixBridge.runSingletonSource(current, ctx, token)
                PresolvePass.MERGE_DUPLICATE_COLUMNS -> matrixBridge.runDupColumnsSource(current, ctx, token)
                PresolvePass.DUAL_FIX -> matrixBridge.runDualFixSource(current, ctx, token)
                PresolvePass.REDUCE_STRUCTURAL -> matrixBridge.runStructuralSource(current, ctx, token)
                PresolvePass.FOLD_COMPARISON_CLAUSES -> matrixBridge.runComparisonFoldSource(current, ctx, token)
                PresolvePass.DERIVE_XOR_UNITS -> matrixBridge.runXorSource(current, token)
                PresolvePass.SUBSUME_CLAUSES -> matrixBridge.runClauseSubsumeSource(current, token)
                PresolvePass.MERGE_AMO_CLIQUES -> matrixBridge.runAmoSource(current, token)
                PresolvePass.IMPLICATION_GRAPH -> matrixBridge.runImplicationSource(current, ctx, token)
                PresolvePass.ELIMINATE_BOOL_VARS -> matrixBridge.runBveSource(current, ctx, token)
                PresolvePass.ELIMINATE_BLOCKED_CLAUSES -> matrixBridge.runBceSource(current, ctx, token)
                PresolvePass.PROBE_OPEN_RANGES -> matrixBridge.runProbeOpenSource(current, token)
                PresolvePass.PROBE -> matrixBridge.runProbeSource(current, token)
                PresolvePass.BREAK_SYMMETRIES -> matrixBridge.runSymmetrySource(current, ctx, token)
                else -> {
                    val context = ctx.withCancellation(token)
                    pass.applyIndexedSource(current, context) {
                        (sourceOccurrences ?: SourcePresolveOccurrences.build(current, token)
                            ?.also { sourceOccurrences = it })?.index
                    }
                }
            }

            override fun complexity(): Long = current.factors.size.toLong()

            override fun modelSize(): Long = modelSizeOf(current.factors.size, current)

            override fun changedUnits(): Long = changed
        }
        val rounds = PresolveRoundEngine.run(
            passes,
            config.maxRounds,
            stop,
            ctx.presolveBudget,
            host,
            config.abortFraction,
        )
        cancellation()
        return SourcePresolved(
            host.current,
            rounds.fired,
            rounds.infeasible,
            SourceRebuilds.compose(host.rebuilds),
            ctx.linearObjective,
        )
    }

    // Read after the entry size is recorded, which the comparison needs, and before the entry charge.
    private fun PresolveBudget?.repeatsSource(pass: PresolvePass, invocation: PresolveInvocation?): Boolean =
        this != null && invocation != null && sourceCovers(pass, invocation.input)

    private fun trackAfterCompletedMiss(
        pass: PresolvePass,
        invocation: PresolveInvocation?,
        revision: () -> Long?,
    ) {
        if (!pass.tracksLinearInputs || invocation?.interrupted == true) return
        revision()
        // Dependency tracking follows the completed kernel; its stop cannot revoke that completion.
        if (invocation != null) invocation.interrupted = false
    }

    private fun problemPasses(
        problem: Problem,
        config: PresolveConfig,
        context: PresolveContext,
        capability: PresolvePass.Capability,
    ): List<PresolvePass> {
        val passes = config.problemPasses(context, capability)
        // Cardinality conversion displaces native clause propagation and learning. Keep clausal
        // optimization in that lane unless the caller selects the stronger preparation policy.
        val preserveClauses = context.objectiveBoolVars.isNotEmpty() && problem.isClausal() &&
            config.emphasis != PresolveEmphasis.AGGRESSIVE &&
            PresolvePass.MERGE_AMO_CLIQUES !in config.overrides
        return if (preserveClauses) passes - PresolvePass.MERGE_AMO_CLIQUES else passes
    }

    /**
     * Apply [config]'s passes to [problem] under [context]. A fired [cancellation] returns the partial
     * result, which stays sound because every pass is.
     */
    fun run(
        problem: BakedProblem,
        config: PresolveConfig,
        context: PresolveContext = PresolveContext.EMPTY,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): Presolved {
        val passes = problemPasses(problem, config, context, PresolvePass.Capability.FINITE)
        val maxRounds = config.maxRounds
        if (passes.isEmpty() || maxRounds == 0 || cancellation()) {
            return Presolved(problem, { it }, infeasible = problem.baked is PropagationResult.Unsat).also {
                it.mapping = SourceMapping(problem, problem, TransformationGuarantees.IDENTITY)
            }
        }
        val stop = if (cancellation.stopPolling == null) cancellation.bindStopControl() else cancellation
        // An indivisible equality is infeasible independent of the session's propagated bounds.
        val earlyRefutation = if (PresolvePass.STRENGTHEN_COEFFICIENTS in passes) {
            val token = context.presolveBudget?.orSpent(stop) ?: stop
            context.presolveBudget.observeRoundPass(
                PresolvePass.STRENGTHEN_COEFFICIENTS, PresolveLane.FINITE, token,
                { problem.presolveSize() }, { true },
            ) { invocation ->
                val units = PresolveEntrySize(context.presolveBudget).units(problem, token)
                invocation.recordEntries(units)
                if (!token.payPresolveEntry(PresolvePass.STRENGTHEN_COEFFICIENTS, units)) {
                    return@observeRoundPass PassOutcome.UNFUNDED
                }
                if (CoefficientStrengthening.hasIndivisibleEquality(problem, token)) {
                    PassOutcome.INFEASIBLE
                } else PassOutcome.UNCHANGED
            } == PassOutcome.INFEASIBLE
        } else false
        if (earlyRefutation) {
            return Presolved(problem, { it }, infeasible = true).also {
                it.mapping = SourceMapping(problem, problem, TransformationGuarantees.IDENTITY)
            }
        }
        // Hand the round-engine cancellation to the passes so the long-running ones (affine fixpoint,
        // symmetry search) poll it internally — a presolve budget then bounds them, not just the gaps
        // between passes. Derive the underdetermined flag once from the original problem — later rounds
        // shrink the factor set, so a per-round ratio would spuriously read as underdetermined.
        val underdetermined = problem.factors.isNotEmpty() &&
            problem.numIntVars.toLong() > problem.factors.size.toLong() * UNDERDETERMINED_RATIO
        var ctx = context.copy(preserveStructure = config.preserveStructure).withCancellation(stop)
            .withAffineUnderdetermined(underdetermined)
            .withAffinePivotOrder(config.affinePivotOrder)
            .withPresolveBudget(context.presolveBudget)

        // Incremental path for the default FAST+MEDIUM rounds: one persistent [PresolveSession] absorbs
        // each pass's delta instead of rebuilding a `Problem` per firing pass. Scoped away from any
        // EXHAUSTIVE pass (probing, implication graph, BVE / BCE), which keeps the fresh-rebuild path.
        if (passes.none { it.timing == PresolveTiming.EXHAUSTIVE }) {
            return runIncremental(
                problem, passes, maxRounds, ctx, stop, config.abortFraction, config.structuralImpactLimit,
            ).also { cancellation() }
        }

        val host = object : PresolveRoundEngine.RoundHost {
            var current = problem
            val reconstructs = ArrayList<(Sample) -> Sample>()
            val rebuilds = ArrayList<SourceRebuilds>()
            var liftDescribedByRebuild = true
            var changed = 0L
            val entrySize = PresolveEntrySize(ctx.presolveBudget)
            val booleanPins = PresolveBooleanPins()
            val matrixBridge = MatrixSessionBridge(isFinite = true, passes = passes)
            var parityInputs: ParityInputRevision? = null
            val linearInputs = LinkedHashMap<PresolvePass, LinearInputRevision>()

            override fun inputRevision(pass: PresolvePass): Long? {
                if (pass.tracksLinearInputs) {
                    val inputs = linearInputs.getOrPut(pass) {
                        LinearInputRevision(current, pass, ctx.presolveBudget?.orSpent(stop) ?: stop)
                    }
                    return inputs.current(current)
                }
                if (pass != PresolvePass.DERIVE_XOR_UNITS) return null
                val inputs = parityInputs ?: ParityInputRevision(
                    current, ctx.presolveBudget?.orSpent(stop) ?: stop,
                ).also { parityInputs = it }
                return inputs.current(current)
            }

            override fun runPass(pass: PresolvePass, slice: ExecutionControl?): PassOutcome {
                val token = (slice ?: ctx.cancellation).let { ctx.presolveBudget?.observeStops(it) ?: it }
                return ctx.presolveBudget.observeRoundPass(
                    pass, PresolveLane.FINITE, token,
                    { current.presolveSize() },
                    {
                        pass.namespaceEligible(current) &&
                            (pass != PresolvePass.ELIMINATE_AFFINE_SINGLETONS || matrixBridge.hasAffineWork(token))
                    },
                ) { invocation ->
                    val units = entrySize.units(current, token)
                    if (units == null) return@observeRoundPass PassOutcome.UNFUNDED
                    invocation.recordEntries(units)
                    if (ctx.presolveBudget.repeatsSource(pass, invocation)) return@observeRoundPass PassOutcome.SKIPPED
                    if (!token.payPresolveEntry(pass, units)) return@observeRoundPass PassOutcome.UNFUNDED
                    if (token.presolveStopped()) return@observeRoundPass PassOutcome.UNCHANGED
                    val delta = when (pass) {
                        PresolvePass.STRENGTHEN_COEFFICIENTS -> matrixBridge.runStrengthenFinite(current, token)
                        PresolvePass.REDUCE_DIOPHANTINE -> matrixBridge.runDiophantineFinite(current, token)
                        PresolvePass.REMOVE_REDUNDANT -> matrixBridge.runSubsumeFinite(current, token)
                        PresolvePass.ELIMINATE_AFFINE_SINGLETONS -> matrixBridge.runAffineFinite(current, ctx, token)
                        PresolvePass.AGGREGATE_SUB_SUMS -> matrixBridge.runAggregateFinite(current, token)
                        PresolvePass.SPARSIFY_LINEAR_ROWS -> matrixBridge.runSparsifyFinite(current, token)
                        PresolvePass.DROP_DEPENDENT_EQUALITIES -> matrixBridge.runDependentFinite(current, token)
                        PresolvePass.PROJECT_SINGLETON_INEQUALITIES ->
                            matrixBridge.runSingletonFinite(current, ctx, token)
                        PresolvePass.MERGE_DUPLICATE_COLUMNS -> matrixBridge.runDupColumnsFinite(current, ctx, token)
                        PresolvePass.DUAL_FIX -> matrixBridge.runDualFixFinite(current, ctx, token)
                        PresolvePass.REDUCE_STRUCTURAL -> matrixBridge.runStructuralFinite(current, ctx, token)
                        PresolvePass.FOLD_COMPARISON_CLAUSES ->
                            matrixBridge.runComparisonFoldFinite(current, ctx, token)
                        PresolvePass.DERIVE_XOR_UNITS -> matrixBridge.runXorFinite(current, token)
                        PresolvePass.SUBSUME_CLAUSES -> matrixBridge.runClauseSubsumeFinite(current, token)
                        PresolvePass.MERGE_AMO_CLIQUES -> matrixBridge.runAmoFinite(current, token)
                        PresolvePass.IMPLICATION_GRAPH -> matrixBridge.runImplicationFinite(current, ctx, token)
                        PresolvePass.ELIMINATE_BOOL_VARS -> matrixBridge.runBveFinite(current, ctx, token)
                        PresolvePass.ELIMINATE_BLOCKED_CLAUSES -> matrixBridge.runBceFinite(current, ctx, token)
                        PresolvePass.PROBE_OPEN_RANGES -> matrixBridge.runProbeOpenFinite(current, token)
                        PresolvePass.PROBE -> matrixBridge.runProbeFinite(current, token)
                        PresolvePass.BREAK_SYMMETRIES -> matrixBridge.runSymmetryFinite(current, ctx, token)
                        PresolvePass.BREAK_OBJECTIVE_SYMMETRIES ->
                            matrixBridge.runObjectiveSymmetryFinite(current, ctx, token)
                        else -> pass.applyFinite(current, ctx.withCancellation(token))
                    }
                    if (delta.infeasible) return@observeRoundPass PassOutcome.INFEASIBLE
                    if (delta.isEmpty) {
                        trackAfterCompletedMiss(pass, invocation) { inputRevision(pass) }
                        return@observeRoundPass PassOutcome.UNCHANGED
                    }
                    invocation.recordDelta(current.factors, delta.droppedIndices, delta.addedFactors)
                    invocation.recordStructuralImpact(current, delta.droppedIndices, delta.addedFactors,
                        delta.rebuild, config.structuralImpactLimit, token)
                    delta.reconstruct?.let(reconstructs::add)
                    if (delta.reconstruct != null && delta.rebuild.isEmpty) liftDescribedByRebuild = false
                    if (!delta.rebuild.isEmpty) rebuilds.add(delta.rebuild)
                    changed += changedUnitsOf(
                        delta, current.rootIntDomainsInPlace, current.realLower, current.realUpper, invocation,
                    )
                    val root = current.rootDeductions as? PropagationResult.Implied
                    booleanPins.record(invocation, delta.addedFactors) { root?.boolValueOrNull(it) != null }
                    parityInputs?.recordDelta(current.factors, delta.droppedIndices, delta.addedFactors)
                    for (inputs in linearInputs.values) {
                        inputs.recordDelta(current.factors, delta.droppedIndices, delta.addedFactors)
                    }
                    if (!isMatrixPass(pass)) matrixBridge.syncExternalFiniteDelta(delta, token)
                    current = current.withPassDelta(delta, ctx.bakeConfig)
                    ctx = ctx.withObjective(delta.objective)
                    PassOutcome.CHANGED
                }
            }

            override fun complexity(): Long = problemComplexity(current.factors.size, current.rootIntDomainsInPlace)

            override fun modelSize(): Long = modelSizeOf(current.factors.size, current)

            override fun changedUnits(): Long = changed
        }
        val rounds = PresolveRoundEngine.run(
            passes, maxRounds, stop, ctx.presolveBudget, host, config.abortFraction,
        )
        cancellation()
        val mapping = SourceMapping(
            problem, host.current, rounds.fired.transformationGuarantees(),
            SourceRebuilds.compose(host.rebuilds),
            liftDescribedByRebuild = host.liftDescribedByRebuild,
            lift = composeReconstructs(host.reconstructs),
        )
        return Presolved(
            host.current,
            { mapping.reconstructFrom(host.current, it) },
            rounds.fired,
            rounds.infeasible || host.current.baked is PropagationResult.Unsat,
        ).also {
            it.mapping = mapping
            it.objective = ctx.linearObjective
        }
    }

    // [run]'s scheduling, but a persistent [PresolveSession] absorbs each firing pass's delta and the solver
    // `Problem` is materialized once at the end.
    private fun runIncremental(
        problem: BakedProblem,
        passes: List<PresolvePass>,
        maxRounds: Int,
        initialContext: PresolveContext,
        cancellation: ExecutionControl,
        abortFraction: Double,
        structuralImpactLimit: Int,
    ): Presolved {
        var ctx = initialContext
        val session = ctx.presolveBudget.observePreparation(
            PresolvePreparationStage.FINITE_SESSION, PresolveLane.FINITE, problem, cancellation,
        ) { token, observation ->
            if (ctx.presolveBudget?.admitsRootConstruction(problem, token) == false) {
                observation.preparationInterrupted()
                return@observePreparation null
            }
            PresolveSession(problem, ctx.bakeConfig, token).also {
                if (it.infeasible) observation.preparationRefuted()
            }
        } ?: return Presolved(problem, { it }, infeasible = problem.baked is PropagationResult.Unsat).also {
            it.mapping = SourceMapping(problem, problem, TransformationGuarantees.IDENTITY)
        }
        val host = object : PresolveRoundEngine.RoundHost {
            val booleanPins = PresolveBooleanPins()
            val matrixBridge = MatrixSessionBridge(isFinite = true, passes = passes)
            var matrixSyncMark: PresolveSession.ChangeMark? = null
            var parityInputs: ParityInputRevision? = null
            val linearInputs = LinkedHashMap<PresolvePass, LinearInputRevision>()

            override fun inputRevision(pass: PresolvePass): Long? {
                if (pass.tracksLinearInputs) {
                    val inputs = linearInputs.getOrPut(pass) {
                        LinearInputRevision(
                            session.passInput(), pass, ctx.presolveBudget?.orSpent(cancellation) ?: cancellation,
                        )
                    }
                    return inputs.current { v ->
                        val domain = session.intDomainOf(v)
                        domain.min to domain.max
                    }
                }
                if (pass != PresolvePass.DERIVE_XOR_UNITS) return null
                val inputs = parityInputs ?: ParityInputRevision(
                    session.passInput(), ctx.presolveBudget?.orSpent(cancellation) ?: cancellation,
                ).also { parityInputs = it }
                return inputs.current(session::boolValueOf) { v ->
                    val domain = session.intDomainOf(v)
                    domain.min to domain.max
                }
            }

            val reconstructs = ArrayList<(Sample) -> Sample>()
            val rebuilds = ArrayList<SourceRebuilds>()
            var liftDescribedByRebuild = true
            var changed = 0L

            override fun runPass(pass: PresolvePass, slice: ExecutionControl?): PassOutcome {
                val token = (slice ?: ctx.cancellation).let { ctx.presolveBudget?.observeStops(it) ?: it }
                return ctx.presolveBudget.observeRoundPass(
                    pass, PresolveLane.FINITE, token,
                    {
                        PresolveSizeStats(
                            session.liveFactorCount, problem.numBoolVars, problem.numIntVars,
                            reals = problem.numRealVars,
                        )
                    },
                    {
                        pass.namespaceEligible(problem, session.liveFactorCount) &&
                            (pass != PresolvePass.ELIMINATE_AFFINE_SINGLETONS || matrixBridge.hasAffineWork(token))
                    },
                ) { invocation ->
                    // Before the context: [passOccurrence] is keyed against the factor list [passInput] fixes.
                    val input = session.passInput()
                    val units = session.entryUnits(token)
                    if (units == null) return@observeRoundPass PassOutcome.UNFUNDED
                    invocation.recordEntries(units)
                    if (ctx.presolveBudget.repeatsSource(pass, invocation)) return@observeRoundPass PassOutcome.SKIPPED
                    if (!token.payPresolveEntry(pass, units)) return@observeRoundPass PassOutcome.UNFUNDED
                    if (token()) return@observeRoundPass PassOutcome.UNCHANGED
                    if (matrixSyncMark != null && session.markStale(matrixSyncMark!!)) {
                        matrixBridge.invalidate()
                        matrixSyncMark = null
                    }
                    val delta = when (pass) {
                        PresolvePass.STRENGTHEN_COEFFICIENTS -> matrixBridge.runStrengthenFinite(input, token)
                        PresolvePass.REDUCE_DIOPHANTINE -> matrixBridge.runDiophantineFinite(input, token)
                        PresolvePass.REMOVE_REDUNDANT -> matrixBridge.runSubsumeFinite(input, token)
                        PresolvePass.ELIMINATE_AFFINE_SINGLETONS -> matrixBridge.runAffineFinite(input, ctx, token)
                        PresolvePass.AGGREGATE_SUB_SUMS -> matrixBridge.runAggregateFinite(input, token)
                        PresolvePass.SPARSIFY_LINEAR_ROWS -> matrixBridge.runSparsifyFinite(input, token)
                        PresolvePass.DROP_DEPENDENT_EQUALITIES -> matrixBridge.runDependentFinite(input, token)
                        PresolvePass.PROJECT_SINGLETON_INEQUALITIES ->
                            matrixBridge.runSingletonFinite(input, ctx, token)
                        PresolvePass.MERGE_DUPLICATE_COLUMNS -> matrixBridge.runDupColumnsFinite(input, ctx, token)
                        PresolvePass.DUAL_FIX -> matrixBridge.runDualFixFinite(input, ctx, token)
                        PresolvePass.REDUCE_STRUCTURAL -> matrixBridge.runStructuralFinite(input, ctx, token)
                        PresolvePass.FOLD_COMPARISON_CLAUSES -> matrixBridge.runComparisonFoldFinite(input, ctx, token)
                        PresolvePass.DERIVE_XOR_UNITS -> matrixBridge.runXorFinite(input, token)
                        PresolvePass.SUBSUME_CLAUSES -> matrixBridge.runClauseSubsumeFinite(input, token)
                        PresolvePass.MERGE_AMO_CLIQUES -> matrixBridge.runAmoFinite(input, token)
                        PresolvePass.IMPLICATION_GRAPH -> matrixBridge.runImplicationFinite(input, ctx, token)
                        PresolvePass.ELIMINATE_BOOL_VARS -> matrixBridge.runBveFinite(input, ctx, token)
                        PresolvePass.ELIMINATE_BLOCKED_CLAUSES -> matrixBridge.runBceFinite(input, ctx, token)
                        PresolvePass.PROBE_OPEN_RANGES -> matrixBridge.runProbeOpenFinite(input, token)
                        PresolvePass.PROBE -> matrixBridge.runProbeFinite(input, token)
                        PresolvePass.BREAK_SYMMETRIES -> matrixBridge.runSymmetryFinite(input, ctx, token)
                        PresolvePass.BREAK_OBJECTIVE_SYMMETRIES ->
                            matrixBridge.runObjectiveSymmetryFinite(input, ctx, token)
                        else -> pass.applyIncremental(input, ctx.withCancellation(token), session.occurrences)
                    }
                    if (delta.infeasible) return@observeRoundPass PassOutcome.INFEASIBLE
                    if (delta.isEmpty) {
                        trackAfterCompletedMiss(pass, invocation) { inputRevision(pass) }
                        return@observeRoundPass PassOutcome.UNCHANGED
                    }
                    invocation.recordDelta(input.factors, delta.droppedIndices, delta.addedFactors)
                    invocation.recordStructuralImpact(input, delta.droppedIndices, delta.addedFactors,
                        delta.rebuild, structuralImpactLimit, token)
                    delta.reconstruct?.let(reconstructs::add)
                    if (delta.reconstruct != null && delta.rebuild.isEmpty) liftDescribedByRebuild = false
                    if (!delta.rebuild.isEmpty) rebuilds.add(delta.rebuild)
                    changed += changedUnitsOf(
                        delta, input.rootIntDomainsInPlace, input.realLower, input.realUpper, invocation,
                    )
                    booleanPins.record(invocation, delta.addedFactors) { session.boolValueOf(it) != null }
                    parityInputs?.recordDelta(input.factors, delta.droppedIndices, delta.addedFactors)
                    for (inputs in linearInputs.values) {
                        inputs.recordDelta(input.factors, delta.droppedIndices, delta.addedFactors)
                    }
                    if (!isMatrixPass(pass)) matrixBridge.syncExternalFiniteDelta(delta, token)
                    session.applyDelta(delta)
                    matrixSyncMark = session.changeMark()
                    ctx = ctx.withObjective(delta.objective)
                    PassOutcome.CHANGED
                }
            }

            override fun complexity(): Long = session.complexity()

            override fun modelSize(): Long = modelSizeOf(session.liveFactorCount, problem)

            override fun changedUnits(): Long = changed
        }
        val rounds = PresolveRoundEngine.run(passes, maxRounds, cancellation, ctx.presolveBudget, host, abortFraction)

        // No pass fired: return the input problem itself, matching the fresh path's identity on a no-op.
        if (rounds.fired.isEmpty()) {
            return Presolved(problem, { it }, emptyList(), rounds.infeasible || session.infeasible).also {
                it.mapping = SourceMapping(problem, problem, TransformationGuarantees.IDENTITY)
            }
        }

        val transformed = ctx.presolveBudget.observePreparation(
            PresolvePreparationStage.FINITE_MATERIALIZATION, PresolveLane.FINITE, problem, cancellation,
            output = { it },
        ) { _, observation ->
            session.materialize().also { if (session.infeasible) observation.preparationRefuted() }
        }
        val mapping = SourceMapping(
            problem, transformed, rounds.fired.transformationGuarantees(),
            SourceRebuilds.compose(host.rebuilds),
            liftDescribedByRebuild = host.liftDescribedByRebuild,
            lift = composeReconstructs(host.reconstructs),
        )
        return Presolved(
            transformed,
            { mapping.reconstructFrom(transformed, it) },
            rounds.fired,
            rounds.infeasible || session.infeasible || transformed.baked is PropagationResult.Unsat,
        ).also {
            it.mapping = mapping
            it.objective = ctx.linearObjective
        }
    }

    private fun isMatrixPass(pass: PresolvePass): Boolean = pass.stage == PresolvePass.Stage.PROBLEM

    private fun composeReconstructs(reconstructs: List<(Sample) -> Sample>): (Sample) -> Sample =
        PresolveRoundEngine.compose(reconstructs)
}
