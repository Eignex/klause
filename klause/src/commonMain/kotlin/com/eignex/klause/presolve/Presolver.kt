package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.bool.isClausal
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.baked
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.stats.PresolveSizeStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.bindStopControl
import com.eignex.util.collections.Bits
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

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

// Per entry unit, relative to one simplex operation, for non-matrix external transforms.
// Matrix-native passes charge operations directly and use unit weight.
internal fun PresolvePass.baseWorkWeight(): Long = when {
    stage == PresolvePass.Stage.PROBLEM || this == PresolvePass.SUBSTITUTE_BINARY_COLUMNS -> 1L
    else -> DEFAULT_PASS_WORK_WEIGHT
}

private fun modelSizeOf(liveFactors: Int, numBoolVars: Int, numIntVars: Int): Long =
    liveFactors.toLong() + numBoolVars + numIntVars

internal fun matrixComplexity(matrix: PresolveMatrix): Long {
    val cols = matrix.columns
    val unfixedBools = (cols.numBoolVars - cols.baseBoolPinCount - cols.newBoolPinCount).coerceAtLeast(0)
    var complexity = matrix.liveSlotCount.toLong() + unfixedBools.toLong()
    for (v in 0 until cols.numIntVars) {
        val hasLo = cols.hasIntLower(v)
        val hasHi = cols.hasIntUpper(v)
        complexity += if (hasLo && hasHi) {
            PresolveShared.spanBitLength(cols.intLower(v), cols.intUpper(v))
        } else {
            PresolveShared.intColumnComplexity(hasLo, 0L, hasHi, 0L)
        }
    }
    for (r in 0 until cols.numRealVars) {
        if (cols.realLower(r) < cols.realUpper(r)) complexity++
    }
    return complexity
}

private fun preservesClausalLane(config: PresolveConfig): Boolean =
    config.emphasis != PresolveEmphasis.AGGRESSIVE &&
        PresolvePass.MERGE_AMO_CLIQUES !in config.overrides

private fun isPureClausalNoOpPass(pass: PresolvePass): Boolean = when (pass) {
    PresolvePass.STRENGTHEN_COEFFICIENTS,
    PresolvePass.REDUCE_DIOPHANTINE,
    PresolvePass.REDUCE_STRUCTURAL,
    PresolvePass.FOLD_COMPARISON_CLAUSES,
    PresolvePass.DERIVE_XOR_UNITS,
    -> true
    else -> false
}

private fun isUnconditionalExactIntegralEquality(row: MatrixRow): Boolean =
    isUnconditionalIntegralRow(row) && row.isPoint

private fun isUnconditionalIntegralRow(row: MatrixRow): Boolean =
    row.isUnconditional && !row.excluded && !row.hasReals && !row.hasBools &&
        row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE && row !is MatrixRow.DoubleRow

private fun hasBinaryCandidate(problem: BakedProblem, cancellation: ExecutionControl): Boolean {
    for (v in 0 until problem.numIntVars) {
        cancellation.charge(1L)
        if (cancellation()) return false
        val domain = problem.rootIntDomain(v)
        if (domain.min == 0L && domain.max == 1L) return true
    }
    return false
}

// Unified direct-matrix round host used by both Presolver.runSource and Presolver.run.
// Loads PresolveMatrix lazily at most once per session, runs every pass in place with per-pass
// MatrixChangeCursors, and never rebuilds Problem or BakedProblem between passes.
private class MatrixRoundHost(
    private val problem: Problem,
    private val isFinite: Boolean,
    passes: List<PresolvePass>,
    initialCtx: PresolveContext,
    private val stop: ExecutionControl,
    private val finiteBase: BakedProblem? = null,
    config: PresolveConfig = PresolveConfig.DEFAULT,
) : PresolveRoundEngine.RoundHost {
    private val tuning: PresolveTuning = config.tuning
    private val preserveClauses: Boolean = preservesClausalLane(config)
    var ctx: PresolveContext = initialCtx
    var matrix: PresolveMatrix? = null
        private set
    val state = MatrixPassState(isFinite = isFinite, passes = passes, finiteBase = finiteBase)
    private val lane = if (isFinite) PresolveLane.FINITE else PresolveLane.SOURCE

    // Lazy pure-clausal check to avoid allocating PresolveMatrix when only non-clausal passes touch SAT models.
    private var pureClausalChecked = false
    private var pureClausalValue = false
    private var minLoadWork: Long =
        problem.numBoolVars.toLong() + problem.numIntVars + problem.numRealVars + problem.factors.size
    private var loadFailedOnOuterStop = false

    // Incremental O(delta) fixed-column trackers seeded when the matrix loads.
    private var reportedPinnedBool = DynamicBits(0)
    private var reportedFixedInt = Bits(0)
    private var reportedFixedReal = Bits(0)

    // Change-log watch cursors driving inputRevision() for skipAfterEmpty passes without private indexes.
    private val strengthenWatchCursor = MatrixChangeCursor()
    private var strengthenRevision = 0L
    private val parityWatchCursor = MatrixChangeCursor()
    private var parityRevision = 0L
    private val sparsifyWatchCursor = MatrixChangeCursor()
    private var sparsifyRevision = 0L

    private var changed = 0L
    private val watchControl = initialCtx.presolveBudget?.orSpent(stop) ?: stop

    private fun isPureClausal(): Boolean {
        if (matrix != null) return false
        if (!pureClausalChecked) {
            pureClausalValue = problem.factors.all { it is Clause }
            pureClausalChecked = true
        }
        return pureClausalValue
    }

    fun ensureMatrix(token: ExecutionControl): PresolveMatrix? {
        matrix?.let {
            val obj = ctx.linearObjective
            if (obj != null && it.objective !== obj) it.setObjective(obj)
            return it
        }
        if (loadFailedOnOuterStop || stop()) {
            loadFailedOnOuterStop = true
            ctx.presolveBudget?.activeInvocation?.interrupted = true
            return null
        }
        val budget = ctx.presolveBudget
        if (token.admission != null && !token.fitsPresolveEntry(minLoadWork)) {
            budget?.activeInvocation?.interrupted = true
            return null
        }
        val spentBefore = budget?.spent() ?: 0L
        val loaded = if (isFinite && finiteBase != null) {
            PresolveMatrixCodec.loadFinite(
                finiteBase,
                objective = ctx.linearObjective,
                control = token,
                foldSingleVar = false,
                tuning = tuning,
            )
        } else {
            PresolveMatrixCodec.load(
                problem,
                objective = ctx.linearObjective,
                control = token,
                foldSingleVar = false,
                tuning = tuning,
            )
        }
        if (loaded == null) {
            if (stop()) {
                loadFailedOnOuterStop = true
            } else if (budget != null) {
                val spent = budget.spent() - spentBefore
                if (spent >= minLoadWork) minLoadWork = spent + 1L
            }
            return null
        }
        matrix = loaded
        val cols = loaded.columns
        reportedPinnedBool = DynamicBits(cols.numBoolVars).apply {
            for (b in 0 until cols.numBoolVars) add(cols.isBoolPinned(b))
        }
        reportedFixedInt = Bits(cols.numIntVars).apply {
            for (v in 0 until cols.numIntVars) if (cols.isIntFixed(v)) set(v)
        }
        reportedFixedReal = Bits(cols.numRealVars).apply {
            for (r in 0 until cols.numRealVars) if (cols.isRealFixed(r)) set(r)
        }
        loaded.syncCursor(strengthenWatchCursor)
        loaded.syncCursor(parityWatchCursor)
        loaded.syncCursor(sparsifyWatchCursor)
        return loaded
    }

    private fun currentSize(): PresolveSizeStats {
        val m = matrix ?: return problem.presolveSize()
        return PresolveSizeStats(m.liveSlotCount, m.numBoolVars, m.numIntVars, reals = m.numRealVars)
    }

    // Runs SUBSTITUTE_BINARY_COLUMNS directly on the session matrix ahead of round 1.
    fun runBinarySubstitution(): MatrixBinarySubResult {
        val skipped = MatrixBinarySubResult(changed = false, substitutedColumns = 0, interrupted = false)
        val base = finiteBase ?: return skipped
        val token = ctx.presolveBudget?.observeStops(stop) ?: stop
        var result = skipped
        ctx.presolveBudget.observe(PresolvePass.SUBSTITUTE_BINARY_COLUMNS, PresolveLane.FINITE, ::currentSize) { inv ->
            if (!PresolvePass.SUBSTITUTE_BINARY_COLUMNS.namespaceEligible(base)) {
                inv?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
                return@observe
            }
            if (token.presolveStopped()) {
                inv?.outcome = PresolveInvocationOutcome.INTERRUPTED
                result = MatrixBinarySubResult(changed = false, substitutedColumns = 0, interrupted = true)
                return@observe
            }
            if (!hasBinaryCandidate(base, token)) {
                inv?.outcome = if (token.presolveStopped()) {
                    result = MatrixBinarySubResult(changed = false, substitutedColumns = 0, interrupted = true)
                    PresolveInvocationOutcome.INTERRUPTED
                } else {
                    PresolveInvocationOutcome.ELIGIBILITY_SKIP
                }
                return@observe
            }
            if (token.presolveStopped()) {
                inv?.outcome = PresolveInvocationOutcome.INTERRUPTED
                result = MatrixBinarySubResult(changed = false, substitutedColumns = 0, interrupted = true)
                return@observe
            }
            val m = ensureMatrix(token)
            if (m == null) {
                inv?.interrupted = true
                inv?.outcome = PresolveInvocationOutcome.INTERRUPTED
                result = MatrixBinarySubResult(changed = false, substitutedColumns = 0, interrupted = true)
                return@observe
            }
            inv.recordEntries(m.liveSlotCount.toLong() + m.liveTermCount)
            val res = BinaryColumnSubstitution.substituteOnMatrix(
                matrix = m,
                objectiveIntVars = ctx.objectiveIntVars,
                control = token,
            )
            while (reportedPinnedBool.size < m.numBoolVars) reportedPinnedBool.add(false)
            for (v in 0 until m.numIntVars) {
                if (m.columns.isIntFixed(v)) reportedFixedInt.set(v)
            }
            inv?.outputOccurrences = m.liveTermCount
            when {
                m.infeasible -> {
                    inv?.outcome = PresolveInvocationOutcome.REFUTED
                    result = MatrixBinarySubResult(
                        changed = true,
                        substitutedColumns = res.substitutedColumns,
                        interrupted = false,
                    )
                }
                res.changed -> {
                    inv?.outcome = PresolveInvocationOutcome.CHANGED
                    inv?.fixedColumns = res.substitutedColumns
                    ctx = ctx.withObjective(m.objective)
                    result = res
                }
                res.interrupted || token.presolveStopped() -> {
                    inv?.interrupted = true
                    inv?.outcome = PresolveInvocationOutcome.INTERRUPTED
                    result = MatrixBinarySubResult(changed = false, substitutedColumns = 0, interrupted = true)
                }
                else -> inv?.outcome = PresolveInvocationOutcome.COMPLETE_MISS
            }
        }
        return result
    }

    override fun inputRevision(pass: PresolvePass): Long? {
        val m = matrix ?: return when (pass) {
            PresolvePass.STRENGTHEN_COEFFICIENTS,
            PresolvePass.SPARSIFY_LINEAR_ROWS,
            PresolvePass.DERIVE_XOR_UNITS,
            -> 0L
            else -> null
        }
        return when (pass) {
            PresolvePass.STRENGTHEN_COEFFICIENTS -> updateStrengthenRevision(m)

            PresolvePass.SPARSIFY_LINEAR_ROWS -> updateSparsifyRevision(m)

            PresolvePass.DERIVE_XOR_UNITS -> updateParityRevision(m)

            else -> null
        }
    }

    private inline fun anyTouchedSlot(
        m: PresolveMatrix,
        cursor: MatrixChangeCursor,
        matches: (Int) -> Boolean,
    ): Boolean {
        if (!m.changeLog.hasPendingSlots(cursor)) return false
        // An incomplete relevance check must wake the pass.
        for (slot in m.drainChangedSlotIds(cursor, watchControl) ?: return true) {
            if (watchControl.presolveStopped() || matches(slot)) return true
        }
        return false
    }

    // Whether a slot that mentions a touched Boolean column matches.
    private inline fun anySlotOfTouchedBools(
        m: PresolveMatrix,
        cursor: MatrixChangeCursor,
        matches: (Int) -> Boolean,
    ): Boolean {
        if (!m.changeLog.hasPendingBoolCols(cursor)) return false
        for (b in m.drainChangedBoolCols(cursor, watchControl) ?: return true) {
            val exhausted = m.occurrences.forEachBoolSlot(b, m, watchControl) { slot ->
                !watchControl.presolveStopped() && !matches(slot)
            }
            if (!exhausted) return true
        }
        return false
    }

    private inline fun anySlotOfTouchedInts(
        m: PresolveMatrix,
        cursor: MatrixChangeCursor,
        matches: (Int) -> Boolean,
    ): Boolean {
        if (!m.changeLog.hasPendingIntCols(cursor)) return false
        for (v in m.drainChangedIntCols(cursor, watchControl) ?: return true) {
            val exhausted = m.occurrences.forEachIntSlot(v, m, watchControl) { slot ->
                !watchControl.presolveStopped() && !matches(slot)
            }
            if (!exhausted) return true
        }
        return false
    }

    private fun updateStrengthenRevision(m: PresolveMatrix): Long {
        val log = m.changeLog
        val cursor = strengthenWatchCursor
        if (log.unchangedSince(cursor, bools = true, ints = true, reals = true)) return strengthenRevision
        val relevant = log.hasPendingIntCols(cursor) || log.hasPendingRealCols(cursor) ||
            anyTouchedSlot(m, cursor) { MatrixRowSweep.isSweepSlot(m, it) } ||
            anySlotOfTouchedBools(m, cursor) { MatrixRowSweep.isSweepSlot(m, it) }
        m.syncCursor(cursor)
        if (relevant) strengthenRevision++
        return strengthenRevision
    }

    private fun updateSparsifyRevision(m: PresolveMatrix): Long {
        val cursor = sparsifyWatchCursor
        if (!m.changeLog.hasPendingSlots(cursor)) return sparsifyRevision
        val relevant = anyTouchedSlot(m, cursor) { slot ->
            m.rowOrNull(slot)?.let { isUnconditionalIntegralRow(it) } == true
        }
        m.syncCursor(cursor)
        if (relevant) sparsifyRevision++
        return sparsifyRevision
    }

    private fun updateParityRevision(m: PresolveMatrix): Long {
        val cursor = parityWatchCursor
        if (m.changeLog.unchangedSince(cursor, bools = true, ints = true)) return parityRevision
        fun isParityRow(slot: Int): Boolean =
            m.rowOrNull(slot)?.let { isUnconditionalExactIntegralEquality(it) } == true
        val relevant = anyTouchedSlot(m, cursor) { m.factorOrNull(it) is Xor || isParityRow(it) } ||
            anySlotOfTouchedBools(m, cursor) { m.factorOrNull(it) is Xor } ||
            anySlotOfTouchedInts(m, cursor) { isParityRow(it) }
        m.syncCursor(cursor)
        if (relevant) parityRevision++
        return parityRevision
    }

    private fun skipsClausalAmoMerge(): Boolean = preserveClauses && matrix?.isClausal == true

    override fun isEligible(pass: PresolvePass): Boolean =
        pass.namespaceEligible(problem) && (isFinite || pass.sourceEligible(problem)) &&
            (pass != PresolvePass.MERGE_AMO_CLIQUES || !skipsClausalAmoMerge())

    override fun runPass(pass: PresolvePass, slice: ExecutionControl?): PassOutcome {
        val token = (slice ?: ctx.cancellation).let { ctx.presolveBudget?.observeStops(it) ?: it }
        return ctx.presolveBudget.observeRoundPass(
            pass,
            lane,
            token,
            ::currentSize,
            {
                pass.namespaceEligible(problem) &&
                    (isFinite || pass.sourceEligible(problem)) &&
                    (pass != PresolvePass.ELIMINATE_AFFINE_SINGLETONS || state.hasAffineWork(matrix, token)) &&
                    (pass != PresolvePass.MERGE_AMO_CLIQUES || !skipsClausalAmoMerge())
            },
        ) { invocation ->
            if (matrix == null && isPureClausalNoOpPass(pass)) {
                if (!pureClausalChecked && token.admission != null &&
                    !token.fitsPresolveEntry(problem.factors.size.toLong())
                ) {
                    invocation?.interrupted = true
                    return@observeRoundPass PassOutcome.INTERRUPTED
                }
                if (isPureClausal()) return@observeRoundPass PassOutcome.UNCHANGED
            }
            matrix?.let { loaded ->
                invocation.recordEntries(loaded.liveSlotCount.toLong() + loaded.liveTermCount)
            }
            if (isFinite &&
                ctx.presolveBudget.repeatsSource(pass, invocation, allowUnmeasuredOccurrences = matrix == null)
            ) {
                return@observeRoundPass PassOutcome.SKIPPED
            }
            if (token.presolveStopped()) return@observeRoundPass PassOutcome.UNCHANGED
            val m = ensureMatrix(token) ?: return@observeRoundPass PassOutcome.INTERRUPTED
            if (invocation?.input?.occurrences == null) {
                invocation.recordEntries(m.liveSlotCount.toLong() + m.liveTermCount)
            }
            val passCursor = m.syncedCursor()

            val result = pass.applyMatrix(m, state, ctx, token)
            if (result.infeasible || m.infeasible) return@observeRoundPass PassOutcome.INFEASIBLE
            if (!result.changed) {
                if (result.interrupted) {
                    invocation?.interrupted = true
                    return@observeRoundPass PassOutcome.INTERRUPTED
                }
                invocation?.interrupted = false
                if (pass == PresolvePass.STRENGTHEN_COEFFICIENTS) m.syncCursor(strengthenWatchCursor)
                if (pass == PresolvePass.DERIVE_XOR_UNITS) m.syncCursor(parityWatchCursor)
                if (pass == PresolvePass.SPARSIFY_LINEAR_ROWS) m.syncCursor(sparsifyWatchCursor)
                return@observeRoundPass PassOutcome.UNCHANGED
            }

            if (invocation != null) {
                invocation.outputOccurrences = m.liveTermCount
            }
            ctx = ctx.withObjective(m.objective)
            countChanges(m, passCursor, invocation)
            PassOutcome.CHANGED
        }
    }

    // Scheduler accounting belongs to the enclosing presolve grant. The transform can spend its
    // entire slice, but its yield must be recorded before the invocation's cooldown is computed.
    private fun countChanges(m: PresolveMatrix, cursor: MatrixChangeCursor, invocation: PresolveInvocation?) {
        val touchedSlots = m.drainChangedSlotIds(cursor, watchControl) ?: return
        val touchedBools = m.drainChangedBoolCols(cursor, watchControl) ?: return
        val touchedInts = m.drainChangedIntCols(cursor, watchControl) ?: return
        val touchedReals = m.drainChangedRealCols(cursor, watchControl) ?: return

        var deltaUnits = touchedSlots.size.toLong()
        while (reportedPinnedBool.size < m.numBoolVars) reportedPinnedBool.add(false)
        for (b in touchedBools) {
            if (m.columns.isBoolPinned(b) && !reportedPinnedBool[b]) {
                reportedPinnedBool.set(b)
                invocation?.let { it.fixedColumns++ }
                deltaUnits++
            }
        }
        for (v in touchedInts) {
            deltaUnits++
            invocation?.let { it.narrowedColumns++ }
            if (m.columns.isIntFixed(v) && !reportedFixedInt[v]) {
                reportedFixedInt.set(v)
                invocation?.let { it.fixedColumns++ }
            }
        }
        for (r in touchedReals) {
            deltaUnits++
            invocation?.let { it.narrowedColumns++ }
            if (m.columns.isRealFixed(r) && !reportedFixedReal[r]) {
                reportedFixedReal.set(r)
                invocation?.let { it.fixedColumns++ }
            }
        }

        changed += deltaUnits
    }

    fun composedRebuilds(): SourceRebuilds = matrix?.composedRebuilds() ?: SourceRebuilds.NONE

    override fun complexity(): Long {
        val m = matrix
        return when {
            m != null -> matrixComplexity(m)
            isFinite && finiteBase != null -> PresolveShared.finiteProblemComplexity(finiteBase)
            else -> PresolveShared.sourceProblemComplexity(problem)
        }
    }

    override fun modelSize(): Long {
        val m = matrix
        return if (m != null) {
            modelSizeOf(m.liveSlotCount, m.numBoolVars, m.numIntVars)
        } else {
            modelSizeOf(problem.factors.size, problem.numBoolVars, problem.numIntVars)
        }
    }

    override fun changedUnits(): Long = changed
}

private fun PresolveBudget?.repeatsSource(
    pass: PresolvePass,
    invocation: PresolveInvocation?,
    allowUnmeasuredOccurrences: Boolean = false,
): Boolean = this != null && invocation != null &&
    sourceCovers(pass, invocation.input, allowUnmeasuredOccurrences = allowUnmeasuredOccurrences)

/** Runs enabled problem-transform passes to a bounded fixpoint. */
object Presolver {

    // Source passes operate on a single session-owned PresolveMatrix and materialize Problem once at exit.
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
        val ctx = context.withCancellation(stop)
            .withPresolveBudget(context.presolveBudget)
        val tuning = config.tuning
        val host = MatrixRoundHost(
            problem = problem,
            isFinite = false,
            passes = passes,
            initialCtx = ctx,
            stop = stop,
            config = config,
        )
        val rounds = PresolveRoundEngine.run(
            passes,
            config.maxRounds,
            stop,
            ctx.presolveBudget,
            host,
            config.abortFraction,
            tuning,
        )
        val m = host.matrix
        val folded = if (rounds.infeasible || m == null) null else foldLeftoverRows(m, passes, stop)
        cancellation()
        val infeasible = rounds.infeasible || m?.infeasible == true
        val fired = rounds.fired.ifEmpty { listOfNotNull(folded) }
        val sourceIds = if (!infeasible && m != null && (m.modified || fired.isNotEmpty())) {
            IntArrayList(m.liveSlotCount)
        } else {
            null
        }
        val transformed = when {
            infeasible -> problem
            m == null || (!m.modified && fired.isEmpty()) -> return SourcePresolved(problem)
            else -> checkNotNull(PresolveMatrixCodec.materialize(m, outSourceFactorIds = sourceIds))
        }
        return SourcePresolved(
            transformed,
            fired,
            infeasible = infeasible,
            rebuild = host.composedRebuilds(),
            objective = host.ctx.linearObjective,
            objectiveAdjustment = m?.objectiveAdjustment() ?: ObjectiveAdjustment(),
            sourceFactorIds = sourceIds?.toIntArray(),
        )
    }

    // Folds the single-variable rows the rounds left into column bounds. Returns the pass that owns the change.
    private fun foldLeftoverRows(
        matrix: PresolveMatrix,
        passes: List<PresolvePass>,
        stop: ExecutionControl,
    ): PresolvePass? {
        val owner = listOf(PresolvePass.STRENGTHEN_COEFFICIENTS, PresolvePass.REMOVE_REDUNDANT)
            .firstOrNull { it in passes } ?: return null
        if (matrix.infeasible || stop()) return null
        val pollOnly = ExecutionControl { stop() }
        return owner.takeIf { matrix.foldAllSingleVarRows(pollOnly) }
    }

    private val defaultClausalPasses = listOf(
        PresolvePass.PROBE,
        PresolvePass.IMPLICATION_GRAPH,
        PresolvePass.ELIMINATE_BOOL_VARS,
        PresolvePass.ELIMINATE_BLOCKED_CLAUSES,
    )

    private fun problemPasses(
        problem: Problem,
        config: PresolveConfig,
        context: PresolveContext,
        capability: PresolvePass.Capability,
    ): List<PresolvePass> {
        val base = config.problemPasses(context, capability)
        val passes = if (config.emphasis == PresolveEmphasis.DEFAULT && problem.isClausal() &&
            context.linearObjective == null && context.objectiveBoolVars.isEmpty()
        ) {
            val promoted = defaultClausalPasses.filter { pass ->
                pass !in config.overrides &&
                    capability.supports(pass.capability) &&
                    (!context.solutionSetSensitive || pass.guarantees.bijection) &&
                    (!context.solutionCoverage || pass.guaranteesUnder(context).coversSource)
            }
            if (promoted.isEmpty()) {
                base
            } else {
                val combined = PresolvePass.entries.filter { it in base || it in promoted }
                if (PresolvePass.PROBE in combined) combined - PresolvePass.PROBE_OPEN_RANGES else combined
            }
        } else {
            base
        }
        // Cardinality conversion displaces native clause propagation, learning, and clausal local
        // search. Keep clausal problems in that lane unless the caller selects the stronger
        // preparation policy.
        val preserveClauses = problem.isClausal() && preservesClausalLane(config)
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
    ): Presolved = runInternal(problem, config, context, cancellation, runBinarySubstitution = false)

    @Suppress("LongParameterList")
    internal fun runInternal(
        problem: BakedProblem,
        config: PresolveConfig,
        context: PresolveContext = PresolveContext.EMPTY,
        cancellation: ExecutionControl = ExecutionControl.Never,
        runBinarySubstitution: Boolean = false,
        materializationCancellation: ExecutionControl = cancellation,
        admitMaterialization: Boolean = true,
    ): Presolved {
        val passes = problemPasses(problem, config, context, PresolvePass.Capability.FINITE)
        val maxRounds = config.maxRounds
        if ((!runBinarySubstitution && (passes.isEmpty() || maxRounds == 0)) ||
            problem.baked is PropagationResult.Unsat ||
            cancellation()
        ) {
            return Presolved(problem, { it }, infeasible = problem.baked is PropagationResult.Unsat).also {
                it.mapping = SourceMapping(problem, problem, TransformationGuarantees.IDENTITY)
            }
        }
        val stop = if (cancellation.stopPolling == null) cancellation.bindStopControl() else cancellation
        val tuning = config.tuning
        // Derive the underdetermined flag once from the original problem — later rounds shrink the factor
        // set, so a per-round ratio would spuriously read as underdetermined.
        val underdetermined = problem.factors.isNotEmpty() &&
            problem.numIntVars.toLong() > problem.factors.size.toLong() * tuning.underdeterminedRatio
        val ctx = context.withCancellation(stop)
            .withAffineUnderdetermined(underdetermined)
            .withPresolveBudget(context.presolveBudget)
        val host = MatrixRoundHost(
            problem = problem,
            isFinite = true,
            passes = passes,
            initialCtx = ctx,
            stop = stop,
            finiteBase = problem,
            config = config,
        )

        val fired = LinkedHashSet<PresolvePass>()
        var infeasible = false
        var binarySubPreservesRootFixpoint = false
        var postBinarySubCursor: MatrixChangeCursor? = null
        var postBinarySubBools = 0
        if (runBinarySubstitution) {
            val sub = host.runBinarySubstitution()
            if (sub.changed) {
                fired.add(PresolvePass.SUBSTITUTE_BINARY_COLUMNS)
                if (host.matrix?.infeasible == true) {
                    infeasible = true
                } else if (sub.preservesRootFixpoint) {
                    host.matrix?.let { matrix ->
                        binarySubPreservesRootFixpoint = true
                        postBinarySubBools = matrix.numBoolVars
                        postBinarySubCursor = MatrixChangeCursor().also(matrix::syncCursor)
                    }
                }
            }
        }
        if (!infeasible && passes.isNotEmpty() && maxRounds > 0 && !stop()) {
            val rounds = PresolveRoundEngine.run(
                passes, maxRounds, stop, ctx.presolveBudget, host, config.abortFraction, tuning,
            )
            fired.addAll(rounds.fired)
            infeasible = infeasible || rounds.infeasible || host.matrix?.infeasible == true
        }

        val m = host.matrix
        if (!infeasible && m != null && !m.infeasible) {
            val folded = foldLeftoverRows(m, passes, stop)
            if (folded != null && fired.isEmpty()) fired.add(folded)
            infeasible = m.infeasible
        }
        cancellation()

        if (m == null || (!m.modified && fired.isEmpty() && !infeasible)) {
            return Presolved(problem, { it }, emptyList(), infeasible = false).also {
                it.mapping = SourceMapping(problem, problem, TransformationGuarantees.IDENTITY)
            }
        }

        val reuseBaseRootFixpoint = binarySubPreservesRootFixpoint &&
            !infeasible &&
            problem.rootBakeComplete &&
            problem.rootDeductions is PropagationResult.Implied &&
            ComponentRootBake.supportsDefault(problem.factorProjections, problem) &&
            fired.size == 1 &&
            postBinarySubCursor != null &&
            m.numBoolVars == postBinarySubBools &&
            m.changeLog.unchangedSince(postBinarySubCursor, bools = true, ints = true, reals = true)
        val firedList = fired.toList()
        val transformed = materializeFinite(
            problem, m, ctx, stop, materializationCancellation, admitMaterialization, infeasible,
            reuseBaseRootFixpoint, tuning,
        )
        val mapping = SourceMapping(
            problem,
            transformed,
            firedList.transformationGuarantees(context),
            host.composedRebuilds(),
            objectiveAdjustment = m.objectiveAdjustment(),
        )
        return Presolved(
            transformed,
            { mapping.reconstructFrom(transformed, it) },
            firedList,
            infeasible || transformed.baked is PropagationResult.Unsat,
        ).also {
            it.mapping = mapping
            it.objective = host.ctx.linearObjective
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList")
    private fun materializeFinite(
        problem: BakedProblem,
        m: PresolveMatrix,
        ctx: PresolveContext,
        stop: ExecutionControl,
        materializationStop: ExecutionControl,
        admitMaterialization: Boolean,
        infeasible: Boolean,
        reuseBaseRootFixpoint: Boolean,
        tuning: PresolveTuning,
    ): BakedProblem {
        val refuted = infeasible || m.infeasible
        // Materializing already-committed presolve edits is required handoff work: run it under
        // `materializationStop` (the containing solve deadline) so a wall-clock presolve ceiling
        // never truncates dirty-component baking into nondeterministic partial roots. Optional
        // bake-time SAC probing follows under the elective presolve stop.
        val materializedBaked = ctx.presolveBudget.observePreparation(
            PresolvePreparationStage.FINITE_MATERIALIZATION,
            PresolveLane.FINITE,
            problem,
            materializationStop,
            output = { it },
        ) { token, observation ->
            val sourceIds = IntArrayList(m.liveSlotCount)
            val materialized = checkNotNull(PresolveMatrixCodec.materialize(m, outSourceFactorIds = sourceIds))
            val domains = Array(m.numIntVars) { v ->
                m.columns.closedIntDomainOrNull(v) ?: problem.rootIntDomain(v)
            }
            if (refuted) {
                observation.preparationRefuted()
                BakedProblem.fromPresolvedRoot(
                    base = problem,
                    domains = domains,
                    factors = materialized.factors.asList(),
                    deductions = PropagationResult.Unsat(),
                    cancellation = token,
                    realLower = materialized.realLower,
                    realUpper = materialized.realUpper,
                    numBoolVars = m.numBoolVars,
                    rootBakeComplete = true,
                )
            } else if (reuseBaseRootFixpoint) {
                // Every substituted column moved to an unpinned fresh Boolean and every lowered factor is
                // quiescent at level 0, while untouched factors already reached fixpoint in `problem`.
                val rawBoolFixings = m.columns.boolFixings()
                if (rawBoolFixings is PropagationResult.Implied) {
                    BakedProblem.overSameColumns(
                        base = problem,
                        domains = domains,
                        factors = materialized.factors,
                        trustedRootDeductions = rawBoolFixings,
                        trustedRootBakeComplete = true,
                        alreadyFolded = !ctx.bakeConfig.anyEnabled,
                        numBoolVars = m.numBoolVars,
                        hasSymmetryBreaking = false,
                        realLower = materialized.realLower,
                        realUpper = materialized.realUpper,
                        cancellation = token,
                    )
                } else {
                    observation.preparationRefuted()
                    BakedProblem.fromPresolvedRoot(
                        base = problem,
                        domains = domains,
                        factors = materialized.factors.asList(),
                        deductions = rawBoolFixings,
                        cancellation = token,
                        realLower = materialized.realLower,
                        realUpper = materialized.realUpper,
                        numBoolVars = m.numBoolVars,
                        rootBakeComplete = true,
                    )
                }
            } else {
                val byComponent = ComponentRootBake.materializeDirtyComponents(
                    base = problem,
                    materialized = materialized,
                    sourceIds = sourceIds,
                    domains = domains,
                    columns = m.columns,
                    budget = if (admitMaterialization) ctx.presolveBudget else null,
                    token = token,
                    keepProbingEligible = ctx.bakeConfig.anyEnabled,
                )
                when (byComponent) {
                    is ComponentBakeResult.Ready -> {
                        if (byComponent.baked.baked is PropagationResult.Unsat) observation.preparationRefuted()
                        byComponent.baked
                    }
                    ComponentBakeResult.Interrupted -> {
                        observation.preparationInterrupted()
                        BakedProblem.fromPresolvedRoot(
                            base = problem,
                            domains = domains,
                            factors = materialized.factors.asList(),
                            deductions = m.columns.boolFixings(),
                            cancellation = token,
                            realLower = materialized.realLower,
                            realUpper = materialized.realUpper,
                            numBoolVars = m.numBoolVars,
                            rootBakeComplete = false,
                        )
                    }
                    ComponentBakeResult.Fallback -> if (admitMaterialization &&
                        ctx.presolveBudget?.admitsRootConstruction(materialized, token) == false
                    ) {
                        observation.preparationInterrupted()
                        BakedProblem.fromPresolvedRoot(
                            base = problem,
                            domains = domains,
                            factors = materialized.factors.asList(),
                            deductions = m.columns.boolFixings(),
                            cancellation = token,
                            realLower = materialized.realLower,
                            realUpper = materialized.realUpper,
                            numBoolVars = m.numBoolVars,
                            rootBakeComplete = false,
                        )
                    } else {
                        PresolveShared.rebuildProblem(
                            problem = problem,
                            factors = materialized.factors.asList(),
                            intDomains = domains,
                            bakeConfig = BakeConfig.NONE,
                            numBoolVars = m.numBoolVars,
                            seedDeductions = m.columns.boolFixings(),
                            cancellation = token,
                            realLower = materialized.realLower,
                            realUpper = materialized.realUpper,
                        ).also {
                            if (it.baked is PropagationResult.Unsat) observation.preparationRefuted()
                        }
                    }
                }
            }
        }
        return if (!refuted && ctx.bakeConfig.anyEnabled && materializedBaked.rootBakeComplete &&
            materializedBaked.baked !is PropagationResult.Unsat && !stop()
        ) {
            RootBaker.reseed(materializedBaked, ctx.bakeConfig, stop, tuning)
        } else {
            materializedBaked
        }
    }
}

private fun PresolveMatrix.objectiveAdjustment(): ObjectiveAdjustment {
    val offset = objectiveOffset
    if (offset == 0.0 || !offset.isFinite()) return ObjectiveAdjustment()
    return ObjectiveAdjustment(offset = BigFraction.ofDouble(offset) ?: BigFraction.ZERO)
}
