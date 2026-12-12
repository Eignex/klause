package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveShared.problemComplexity
import com.eignex.klause.presolve.PresolveShared.withPassDelta
import com.eignex.klause.presolve.PresolveShared.withSourcePassDelta
import com.eignex.klause.presolve.linear.CoefficientStrengthening
import com.eignex.klause.presolve.structural.RedundantConstraints.SubsumeFactor
import com.eignex.klause.presolve.structural.RedundantConstraints.SubsumeIncremental
import com.eignex.klause.presolve.structural.RedundantConstraints.SubsumeMemo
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
import com.eignex.util.collections.IntHashSet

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
internal fun passBaseUnits(factors: Array<Factor>, booleanPins: IntHashSet? = null): Long {
    var units = factors.size.toLong()
    for (f in factors) {
        units += f.structuralKeyWeight
        if (booleanPins != null && f is Clause && f.literals.size == 1) {
            booleanPins.add(Lit.variable(f.literals[0]))
        }
    }
    return units
}

// Per [passBaseUnits] unit, relative to one simplex operation, on top of the pass's own charges.
internal val PresolvePass.baseWorkWeight: Long
    get() = when (this) {
        // Relation admission and scans are metered before reading payloads, including declined diagrams.
        PresolvePass.COMPOSE_EXTENSIONAL, PresolvePass.SUBSTITUTE_TUPLE_PACKING,
        PresolvePass.SUBSTITUTE_TABLE_VALUES, -> 0L
        PresolvePass.REMOVE_REDUNDANT -> 63L
        PresolvePass.FOLD_COMPARISON_CLAUSES -> 18L
        PresolvePass.FUSE_LINEAR_BOUNDS -> 16L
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

private fun changedUnitsOf(delta: PassDelta, domains: Array<IntDomain>, invocation: PresolveInvocation?): Long {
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
    return units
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
        captureStructuralCoverage: Boolean = false,
    ): SourcePresolved {
        val passes = problemPasses(problem, config, context, PresolvePass.Capability.SOURCE)
        if (passes.isEmpty() || config.maxRounds == 0) return SourcePresolved(problem)
        if (cancellation()) return SourcePresolved(problem)
        val stop = if (cancellation.stopPolling == null) cancellation.bindStopControl() else cancellation
        var ctx = context.copy(preserveStructure = config.preserveStructure).withCancellation(stop)
            .withPresolveBudget(context.presolveBudget)
            .withSubsumeIncremental(SubsumeMemo())
            .withAffinePivotOrder(config.affinePivotOrder)
        val host = object : PresolveRoundEngine.RoundHost {
            var current = problem
            var structuralCoverage: SourceStructuralCoverage? = null

            // In the order the passes fired, which is the order [SourceRebuilds.compose] reverses.
            val rebuilds = ArrayList<SourceRebuilds>()
            var changed = 0L
            val entrySize = PresolveEntrySize(ctx.presolveBudget)
            val booleanPins = PresolveBooleanPins()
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
                    { pass.namespaceEligible(current) && pass.sourceEligible(current) },
                ) { invocation ->
                    val units = entrySize.units(current, token)
                    booleanPins.seed(entrySize.booleanPins)
                    invocation.recordEntries(units)
                    token.charge(pass.baseWorkWeight * units)
                    if (token.presolveStopped()) return@observeRoundPass PassOutcome.UNCHANGED
                    val coverageStop = if (captureStructuralCoverage && pass == PresolvePass.REDUCE_STRUCTURAL) {
                        RowScanStop(token)
                    } else {
                        null
                    }
                    val delta = pass.applySource(current, ctx.withCancellation(coverageStop ?: token))
                    if (delta.infeasible) return@observeRoundPass PassOutcome.INFEASIBLE
                    if (delta.isEmpty) {
                        if (coverageStop != null) {
                            if (coverageStop() || invocation?.interrupted == true) {
                                return@observeRoundPass PassOutcome.INTERRUPTED
                            }
                            structuralCoverage = SourceStructuralCoverage(current, ctx.preserveStructure)
                        }
                        trackAfterCompletedMiss(pass, invocation) { inputRevision(pass) }
                        return@observeRoundPass PassOutcome.UNCHANGED
                    }
                    invocation.recordDelta(current.factors, delta.droppedIndices, delta.addedFactors)
                    invocation.recordStructuralImpact(current, delta.droppedIndices, delta.addedFactors,
                        delta.rebuild, config.structuralImpactLimit, token)
                    val narrowed = delta.bounds?.let { narrowedColumns(current.intBounds, it, invocation) } ?: 0
                    invocation?.narrowedColumns = narrowed
                    // A proved range can empty a column whose declaration it intersects, which refutes the
                    // model even though the pass itself only claimed a bound.
                    parityInputs?.recordDelta(
                        current.factors,
                        delta.droppedIndices,
                        delta.addedFactors,
                        deductionsChanged = delta.bounds != null,
                    )
                    for (inputs in linearInputs.values) {
                        inputs.recordDelta(
                            current.factors, delta.droppedIndices, delta.addedFactors,
                            deductionsChanged = delta.bounds != null,
                        )
                    }
                    current = current.withSourcePassDelta(delta) ?: return@observeRoundPass PassOutcome.INFEASIBLE
                    ctx = ctx.withObjective(delta.objective)
                    booleanPins.record(invocation, delta.addedFactors, entrySize::isBooleanPinned)
                    if (!delta.rebuild.isEmpty) rebuilds.add(delta.rebuild)
                    changed += delta.droppedIndices.size + delta.addedFactors.size + narrowed
                    PassOutcome.CHANGED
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
            host.structuralCoverage,
        )
    }

    // Read after the entry size is recorded, which the comparison needs, and before the entry charge.
    private fun PresolveBudget?.repeatsSource(pass: PresolvePass, invocation: PresolveInvocation?): Boolean =
        this != null && invocation != null && sourceCovers(pass, invocation.input)

    private fun applyCoveredStructural(
        input: BakedProblem,
        context: PresolveContext,
        coverage: SourceStructuralCoverage,
    ): PassDelta? {
        val pass = PresolvePass.REDUCE_STRUCTURAL
        val stop = RowScanStop(context.cancellation)
        val selection = coverage.select(input, context.preserveStructure, stop) ?: return null
        val rows = selection.denseRows
        val call = context.withCancellation(stop)
        val delta = when {
            rows == null -> pass.applyFinite(input, call)
            rows.isEmpty() -> PassDelta()
            else -> pass.applyChangedRows(input, call, rows)
        }
        return delta.takeUnless { !it.infeasible && it.isEmpty && stop() }
    }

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
    ): Presolved = runPrepared(problem, config, context, cancellation, null)

    internal fun runPrepared(
        problem: BakedProblem,
        config: PresolveConfig,
        context: PresolveContext,
        cancellation: ExecutionControl,
        structuralCoverage: SourceStructuralCoverage?,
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
            val token = context.presolveBudget?.observeStops(stop) ?: stop
            context.presolveBudget.observeRoundPass(
                PresolvePass.STRENGTHEN_COEFFICIENTS, PresolveLane.FINITE, token,
                { problem.presolveSize() }, { true },
            ) { invocation ->
                val units = PresolveEntrySize(context.presolveBudget).units(problem, token)
                invocation.recordEntries(units)
                token.charge(PresolvePass.STRENGTHEN_COEFFICIENTS.baseWorkWeight * units)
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
                structuralCoverage,
            ).also { cancellation() }
        }

        val host = object : PresolveRoundEngine.RoundHost {
            var current = problem
            private var sourceStructuralCoverage = structuralCoverage
            val reconstructs = ArrayList<(Sample) -> Sample>()
            val rebuilds = ArrayList<SourceRebuilds>()
            var liftDescribedByRebuild = true
            var changed = 0L
            val entrySize = PresolveEntrySize(ctx.presolveBudget)
            val booleanPins = PresolveBooleanPins()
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
                    { pass.namespaceEligible(current) },
                ) { invocation ->
                    val units = entrySize.units(current, token)
                    invocation.recordEntries(units)
                    if (ctx.presolveBudget.repeatsSource(pass, invocation)) return@observeRoundPass PassOutcome.SKIPPED
                    token.charge(pass.baseWorkWeight * units)
                    if (token.presolveStopped()) return@observeRoundPass PassOutcome.UNCHANGED
                    val call = ctx.withCancellation(token)
                    val coverage = sourceStructuralCoverage
                    val delta = if (coverage != null && pass == PresolvePass.REDUCE_STRUCTURAL) {
                        sourceStructuralCoverage = null
                        applyCoveredStructural(current, call, coverage)
                            ?: return@observeRoundPass PassOutcome.INTERRUPTED
                    } else {
                        pass.applyFinite(current, call)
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
                    changed += changedUnitsOf(delta, current.rootIntDomainsInPlace, invocation)
                    val root = current.rootDeductions as? PropagationResult.Implied
                    booleanPins.record(invocation, delta.addedFactors) { root?.boolValueOrNull(it) != null }
                    parityInputs?.recordDelta(current.factors, delta.droppedIndices, delta.addedFactors)
                    for (inputs in linearInputs.values) {
                        inputs.recordDelta(current.factors, delta.droppedIndices, delta.addedFactors)
                    }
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
        structuralCoverage: SourceStructuralCoverage?,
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
        // Persistent subsume indices + the change-mark at subsume's last firing, so each re-run reprocesses
        // only the factors other passes changed in between instead of rescanning the whole live set.
        val subsumeMemo = SubsumeMemo()
        // Infeasibility does not stop the loop, mirroring the fresh path: a pass still fires and records
        // its factors on an already-infeasible problem (e.g. xor-units emitting contradictory units).
        // [PresolveSession.applyDelta] tracks those factor changes but skips re-propagating a conflicted
        // state, and the final materialized problem's bake surfaces the infeasibility.
        val host = object : PresolveRoundEngine.RoundHost {
            var subsumeMark: PresolveSession.ChangeMark? = null
            private var sourceStructuralCoverage = structuralCoverage
            val booleanPins = PresolveBooleanPins()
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

            // Affine's change-mark at its last firing; a re-run rescans only the variables touched since.
            var affineMark: PresolveSession.ChangeMark? = null

            // Dup-columns' change-mark at its last firing; a re-run's fast-bail tests only the variables
            // touched since instead of re-signing every column.
            var dupMark: PresolveSession.ChangeMark? = null
            private val changedRows = ChangedPresolveRows(session)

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
                    { pass.namespaceEligible(problem, session.liveFactorCount) && incrementalEligible(pass, token) },
                ) { invocation ->
                    // Before the context: [passOccurrence] is keyed against the factor list [passInput] fixes.
                    val input = session.passInput()
                    val units = session.entryUnits(token)
                    invocation.recordEntries(units)
                    if (ctx.presolveBudget.repeatsSource(pass, invocation)) return@observeRoundPass PassOutcome.SKIPPED
                    token.charge(pass.baseWorkWeight * units)
                    if (token()) return@observeRoundPass PassOutcome.UNCHANGED
                    val base = passContext(pass)
                    val delta = runIncrementalPass(pass, input, base.withCancellation(token), invocation)
                        ?: return@observeRoundPass PassOutcome.INTERRUPTED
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
                    changed += changedUnitsOf(delta, input.rootIntDomainsInPlace, invocation)
                    booleanPins.record(invocation, delta.addedFactors) { session.boolValueOf(it) != null }
                    parityInputs?.recordDelta(input.factors, delta.droppedIndices, delta.addedFactors)
                    for (inputs in linearInputs.values) {
                        inputs.recordDelta(input.factors, delta.droppedIndices, delta.addedFactors)
                    }
                    session.applyDelta(delta)
                    ctx = ctx.withObjective(delta.objective)
                    PassOutcome.CHANGED
                }
            }

            private fun runIncrementalPass(
                pass: PresolvePass,
                input: BakedProblem,
                context: PresolveContext,
                invocation: PresolveInvocation?,
            ): PassDelta? {
                if (!pass.tracksChangedRows) return pass.applyIncremental(input, context, session.occurrences)
                val stop = RowScanStop(context.cancellation)
                val call = context.withCancellation(stop)
                val selection = changedRows.select(pass, stop) ?: return null
                if (stop.stopped) return null
                val coverage = sourceStructuralCoverage
                val delta = if (coverage != null && pass == PresolvePass.REDUCE_STRUCTURAL) {
                    sourceStructuralCoverage = null
                    applyCoveredStructural(input, call, coverage) ?: return null
                } else {
                    val rows = selection.denseRows
                    when {
                        rows == null -> pass.applyIncremental(input, call, session.occurrences)
                        rows.isEmpty() -> PassDelta()
                        else -> pass.applyChangedRows(input, call, rows)
                    }
                }
                if (!delta.infeasible && delta.isEmpty) {
                    if (stop() || invocation?.interrupted == true) return null
                    changedRows.complete(pass, selection)
                }
                return delta
            }

            fun incrementalEligible(pass: PresolvePass, token: ExecutionControl): Boolean = when (pass) {
                PresolvePass.ELIMINATE_AFFINE_SINGLETONS -> session.anyTouchedFactor(affineMark, token) {
                    it.equivalentLinear()?.let { row ->
                        row.integerConstants != null && row.op == LinearOp.EQ && row.vars.size >= 2
                    } == true
                }
                PresolvePass.MERGE_DUPLICATE_COLUMNS -> session.anyTouchedFactor(dupMark, token) {
                    it.equivalentLinear()?.integerConstants != null
                }
                else -> true
            }

            // Hand the session's incrementally-maintained occurrence index only to the passes that read it
            // (affine / dup-columns), so a firing pass that changes the factor set does not force the
            // O(occurrences) dense-view rebuild for the non-consuming passes between it and the next
            // consumer. The view matches the pass input's factor order exactly, so decisions are unchanged.
            fun passContext(pass: PresolvePass): PresolveContext {
                var passCtx = ctx
                if (pass == PresolvePass.REMOVE_REDUNDANT) {
                    passCtx = passCtx.withSubsumeIncremental(subsumeIncremental(session, subsumeMark, subsumeMemo))
                }
                if (pass == PresolvePass.ELIMINATE_AFFINE_SINGLETONS) {
                    passCtx = passCtx.withSharedIntOcc(session.passOccurrence())
                        .withAffineTouchedVars(touchedSince(affineMark))
                }
                if (pass == PresolvePass.MERGE_DUPLICATE_COLUMNS) {
                    passCtx = passCtx.withSharedIntOcc(session.passOccurrence())
                        .withDupColumnsTouchedVars(touchedSince(dupMark))
                }
                return passCtx
            }

            // Advance each incremental pass's mark past its own delta so the next firing sees only what
            // other passes changed since (a pass's own output is folded into its persistent index/scan).
            override fun afterPass(pass: PresolvePass) {
                if (pass == PresolvePass.REMOVE_REDUNDANT) subsumeMark = session.changeMark()
                if (pass == PresolvePass.ELIMINATE_AFFINE_SINGLETONS) affineMark = session.changeMark()
                if (pass == PresolvePass.MERGE_DUPLICATE_COLUMNS) dupMark = session.changeMark()
            }

            // The variables changed since [mark], or `null` when there is no replayable mark (first firing
            // or a reseed invalidated it) so the pass falls back to a full scan.
            fun touchedSince(mark: PresolveSession.ChangeMark?): IntArray? =
                if (mark == null || session.markStale(mark)) null else session.touchedIntVarsSince(mark)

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

    private fun composeReconstructs(reconstructs: List<(Sample) -> Sample>): (Sample) -> Sample =
        PresolveRoundEngine.compose(reconstructs)

    // A factor added then dropped between firings has a null slot, so it never entered the memo and needs
    // no retraction.
    private fun subsumeIncremental(
        session: PresolveSession,
        mark: PresolveSession.ChangeMark?,
        memo: SubsumeMemo,
    ): SubsumeIncremental = if (mark == null || session.markStale(mark)) {
        SubsumeIncremental(rebuild = true, session.passFactorIds(), emptyList(), IntArray(0), memo)
    } else {
        val ids = session.addedIdsSince(mark)
        val added = ArrayList<SubsumeFactor>(ids.size)
        for (id in ids) session.factorAt(id)?.let { added.add(SubsumeFactor(id, it)) }
        SubsumeIncremental(rebuild = false, session.passFactorIds(), added, session.droppedIdsSince(mark), memo)
    }
}
