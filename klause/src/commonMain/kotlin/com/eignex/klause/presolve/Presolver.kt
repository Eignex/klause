package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.baked
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.isClausal
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.solver.result.PresolvePreparationStage
import com.eignex.klause.solver.result.PresolveSizeStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.bindStopControl
import com.eignex.util.collections.Bits
import com.eignex.util.collections.DynamicBits
import com.eignex.util.numbers.BIG_ONE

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

// Per entry unit, relative to one simplex operation, on top of the pass's own charges.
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

private fun modelSizeOf(liveFactors: Int, numBoolVars: Int, numIntVars: Int): Long =
    liveFactors.toLong() + numBoolVars + numIntVars

private fun matrixComplexity(matrix: PresolveMatrix, isFinite: Boolean): Long {
    var complexity = matrix.liveSlotCount.toLong()
    if (!isFinite) return complexity
    val cols = matrix.columns
    for (v in 0 until cols.numIntVars) {
        if (!cols.isIntClosed(v)) continue
        val lo = cols.intLower(v)
        val hi = cols.intUpper(v)
        if (hi < lo) continue
        val span = hi - lo
        if (span < 0L || complexity > Long.MAX_VALUE - span) return Long.MAX_VALUE
        complexity += span
    }
    return complexity
}

private fun isPureClausalNoOpPass(pass: PresolvePass): Boolean = when (pass) {
    PresolvePass.STRENGTHEN_COEFFICIENTS,
    PresolvePass.REDUCE_DIOPHANTINE,
    PresolvePass.REDUCE_STRUCTURAL,
    PresolvePass.FOLD_COMPARISON_CLAUSES,
    PresolvePass.DERIVE_XOR_UNITS,
    -> true
    else -> false
}

private fun isUnconditionalExactIntegralEquality(row: MatrixRow): Boolean {
    if (!row.isUnconditional || row.excluded || row.hasReals || row.hasBools) return false
    if (row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE) return false
    return when (row) {
        is MatrixRow.LongRow -> row.hasLower && row.hasUpper && row.lower == row.upper
        is MatrixRow.WideRow -> row.lower != null && row.lower == row.upper
        is MatrixRow.DoubleRow -> false
    }
}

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
    private val structuralImpactLimit: Int,
    private val finiteBase: BakedProblem? = null,
) : PresolveRoundEngine.RoundHost {
    var ctx: PresolveContext = initialCtx
    var matrix: PresolveMatrix? = null
        private set
    val state = MatrixPassState(isFinite = isFinite, passes = passes, finiteBase = finiteBase)
    private val lane = if (isFinite) PresolveLane.FINITE else PresolveLane.SOURCE
    private val entrySize = PresolveEntrySize(initialCtx.presolveBudget)

    // Lazy pure-clausal check to avoid allocating PresolveMatrix when only non-clausal passes touch SAT models.
    private var pureClausalChecked = false
    private var pureClausalValue = false

    // Incremental O(delta) fixed-column trackers seeded when the matrix loads.
    private var reportedPinnedBool = DynamicBits(0)
    private var reportedFixedInt = Bits(0)
    private var reportedFixedReal = Bits(0)

    // Ordered reconstruction stages combining matrix rebuild steps and finite duplicate-column lifts.
    private val reconstructStages = ArrayList<(Sample) -> Sample>()
    private var flushedRebuildCount = 0
    var liftDescribedByRebuild: Boolean = true
        private set

    // Change-log watch cursors driving inputRevision() for skipAfterEmpty passes without private indexes.
    private val strengthenWatchCursor = MatrixChangeCursor()
    private var strengthenRevision = 0L
    private val parityWatchCursor = MatrixChangeCursor()
    private var parityRevision = 0L
    private val sparsifyWatchCursor = MatrixChangeCursor()
    private var sparsifyRevision = 0L

    private var changed = 0L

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
        val loaded = if (isFinite && finiteBase != null) {
            PresolveMatrixCodec.loadFinite(
                finiteBase,
                objective = ctx.linearObjective,
                control = token,
                foldSingleVar = false,
            )
        } else {
            PresolveMatrixCodec.load(
                problem,
                objective = ctx.linearObjective,
                control = token,
                foldSingleVar = false,
            )
        } ?: return null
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

    private fun liveFactorCount(): Int = matrix?.liveSlotCount ?: problem.factors.size

    private fun entryUnitsFor(pass: PresolvePass, token: ExecutionControl): Pair<Long?, Long?> {
        val m = matrix
        if (m != null) {
            if (ctx.presolveBudget == null && token.accounting == null) return 0L to 0L
            val rawUnits = m.liveSlotCount.toLong() + m.liveTermCount
            val payUnits = if (!isFinite && pass == PresolvePass.REMOVE_REDUNDANT && rawUnits > 0L) {
                rawUnits - m.liveClauseTermCount
            } else {
                rawUnits
            }
            return rawUnits to payUnits
        }
        val rawUnits = entrySize.units(problem, token)
        val payUnits = if (isFinite) rawUnits else entrySize.sourcePassUnits(pass, rawUnits)
        return rawUnits to payUnits
    }

    // Runs SUBSTITUTE_BINARY_COLUMNS directly on the session matrix ahead of round 1.
    fun runBinarySubstitution(allowMixedObjective: Boolean): Boolean {
        val base = finiteBase ?: return false
        val token = ctx.presolveBudget?.observeStops(stop) ?: stop
        var fired = false
        ctx.presolveBudget.observe(PresolvePass.SUBSTITUTE_BINARY_COLUMNS, PresolveLane.FINITE, ::currentSize) { inv ->
            if (!PresolvePass.SUBSTITUTE_BINARY_COLUMNS.namespaceEligible(base)) {
                inv?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
                return@observe
            }
            if (token.presolveStopped()) {
                inv?.outcome = PresolveInvocationOutcome.INTERRUPTED
                return@observe
            }
            if (!hasBinaryCandidate(base, token)) {
                inv?.outcome = if (token.presolveStopped()) {
                    PresolveInvocationOutcome.INTERRUPTED
                } else {
                    PresolveInvocationOutcome.ELIGIBILITY_SKIP
                }
                return@observe
            }
            val (rawUnits, payUnits) = entryUnitsFor(PresolvePass.SUBSTITUTE_BINARY_COLUMNS, token)
            inv.recordEntries(rawUnits)
            if (!token.payPresolveEntry(PresolvePass.SUBSTITUTE_BINARY_COLUMNS, payUnits)) {
                inv?.interrupted = true
                inv?.outcome = PresolveInvocationOutcome.INTERRUPTED
                return@observe
            }
            if (token.presolveStopped()) {
                inv?.outcome = PresolveInvocationOutcome.INTERRUPTED
                return@observe
            }
            val m = ensureMatrix(token)
            if (m == null) {
                inv?.interrupted = true
                inv?.outcome = PresolveInvocationOutcome.INTERRUPTED
                return@observe
            }
            val res = BinaryColumnSubstitution.substituteOnMatrix(
                matrix = m,
                objectiveIntVars = ctx.objectiveIntVars,
                allowMixedObjective = allowMixedObjective,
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
                    fired = true
                }
                res.changed -> {
                    inv?.outcome = PresolveInvocationOutcome.CHANGED
                    inv?.fixedColumns = res.substitutedColumns
                    ctx = ctx.withObjective(m.objective)
                    fired = true
                }
                res.interrupted || token.presolveStopped() -> {
                    inv?.interrupted = true
                    inv?.outcome = PresolveInvocationOutcome.INTERRUPTED
                }
                else -> inv?.outcome = PresolveInvocationOutcome.COMPLETE_MISS
            }
        }
        return fired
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

    private fun isLinearSweepSlot(m: PresolveMatrix, slot: Int): Boolean {
        if (!m.isLive(slot)) return false
        if (m.isRow(slot) || m.isIndicatorSlot(slot)) return true
        val f = m.factorOrNull(slot) ?: return false
        return f !is Clause && f.linearForm != null
    }

    private fun updateStrengthenRevision(m: PresolveMatrix): Long {
        val log = m.changeLog
        if (!log.hasPendingSlots(strengthenWatchCursor) &&
            !log.hasPendingBoolCols(strengthenWatchCursor) &&
            !log.hasPendingIntCols(strengthenWatchCursor) &&
            !log.hasPendingRealCols(strengthenWatchCursor)
        ) {
            return strengthenRevision
        }
        var relevant = log.hasPendingIntCols(strengthenWatchCursor) ||
            log.hasPendingRealCols(strengthenWatchCursor)
        if (!relevant && log.hasPendingSlots(strengthenWatchCursor)) {
            val touched = log.drainSlotIds(strengthenWatchCursor, m.slotCount) { m.isLive(it) }
            for (slot in touched) {
                if (isLinearSweepSlot(m, slot)) {
                    relevant = true
                    break
                }
            }
        }
        if (!relevant && log.hasPendingBoolCols(strengthenWatchCursor)) {
            val bools = log.drainBoolCols(strengthenWatchCursor)
            for (b in bools) {
                m.occurrences.forEachBoolSlot(b, m, ExecutionControl.Never) { slot ->
                    if (isLinearSweepSlot(m, slot)) {
                        relevant = true
                        false
                    } else {
                        true
                    }
                }
                if (relevant) break
            }
        }
        m.syncCursor(strengthenWatchCursor)
        if (relevant) strengthenRevision++
        return strengthenRevision
    }

    private fun updateSparsifyRevision(m: PresolveMatrix): Long {
        if (!m.changeLog.hasPendingSlots(sparsifyWatchCursor)) return sparsifyRevision
        val touched = m.changeLog.drainSlotIds(sparsifyWatchCursor, m.slotCount) { m.isLive(it) }
        var relevant = false
        for (slot in touched) {
            if (!m.isLive(slot)) {
                relevant = true
                break
            }
            val row = m.rowOrNull(slot) ?: continue
            if (isUnconditionalIntegralRow(row)) {
                relevant = true
                break
            }
        }
        m.syncCursor(sparsifyWatchCursor)
        if (relevant) sparsifyRevision++
        return sparsifyRevision
    }

    private fun updateParityRevision(m: PresolveMatrix): Long {
        val log = m.changeLog
        if (!log.hasPendingSlots(parityWatchCursor) &&
            !log.hasPendingBoolCols(parityWatchCursor) &&
            !log.hasPendingIntCols(parityWatchCursor)
        ) {
            return parityRevision
        }
        var relevant = false
        if (log.hasPendingSlots(parityWatchCursor)) {
            val touched = log.drainSlotIds(parityWatchCursor, m.slotCount) { m.isLive(it) }
            for (slot in touched) {
                val f = m.factorOrNull(slot)
                if (f is Xor) {
                    relevant = true
                    break
                }
                val row = m.rowOrNull(slot)
                if (row != null && isUnconditionalExactIntegralEquality(row)) {
                    relevant = true
                    break
                }
            }
        }
        if (!relevant && log.hasPendingBoolCols(parityWatchCursor)) {
            val bools = log.drainBoolCols(parityWatchCursor)
            for (b in bools) {
                m.occurrences.forEachBoolSlot(b, m, ExecutionControl.Never) { slot ->
                    if (m.factorOrNull(slot) is Xor) {
                        relevant = true
                        false
                    } else {
                        true
                    }
                }
                if (relevant) break
            }
        }
        if (!relevant && log.hasPendingIntCols(parityWatchCursor)) {
            val ints = log.drainIntCols(parityWatchCursor)
            for (v in ints) {
                m.occurrences.forEachIntSlot(v, m, ExecutionControl.Never) { slot ->
                    val row = m.rowOrNull(slot)
                    if (row != null && isUnconditionalExactIntegralEquality(row)) {
                        relevant = true
                        false
                    } else {
                        true
                    }
                }
                if (relevant) break
            }
        }
        m.syncCursor(parityWatchCursor)
        if (relevant) parityRevision++
        return parityRevision
    }

    override fun runPass(pass: PresolvePass, slice: ExecutionControl?): PassOutcome {
        val token = (slice ?: ctx.cancellation).let { ctx.presolveBudget?.observeStops(it) ?: it }
        return ctx.presolveBudget.observeRoundPass(
            pass,
            lane,
            token,
            ::currentSize,
            {
                pass.namespaceEligible(problem, liveFactorCount()) &&
                    (isFinite || pass.sourceEligible(problem)) &&
                    (pass != PresolvePass.ELIMINATE_AFFINE_SINGLETONS || state.hasAffineWork(matrix, token))
            },
        ) { invocation ->
            val (rawUnits, payUnits) = entryUnitsFor(pass, token)
            if (rawUnits == null || payUnits == null) return@observeRoundPass PassOutcome.UNFUNDED
            invocation.recordEntries(rawUnits)
            if (isFinite && ctx.presolveBudget.repeatsSource(pass, invocation)) {
                return@observeRoundPass PassOutcome.SKIPPED
            }
            if (!token.payPresolveEntry(pass, payUnits)) return@observeRoundPass PassOutcome.UNFUNDED
            if (token.presolveStopped()) return@observeRoundPass PassOutcome.UNCHANGED
            if (matrix == null && isPureClausal() && isPureClausalNoOpPass(pass)) {
                return@observeRoundPass PassOutcome.UNCHANGED
            }
            val m = ensureMatrix(token) ?: return@observeRoundPass PassOutcome.INTERRUPTED
            val slotCountBefore = m.slotCount
            val slotLogBefore = m.changeLog.slotLogSize
            val boolLogBefore = m.changeLog.boolColLogSize
            val intLogBefore = m.changeLog.intColLogSize
            val realLogBefore = m.changeLog.realColLogSize
            val rebuildCountBefore = m.rebuildCount
            val finiteReconstructsBefore = state.finiteReconstructs.size
            val captureImpact = invocation != null && structuralImpactLimit > 0 &&
                (pass == PresolvePass.ELIMINATE_AFFINE_SINGLETONS || pass == PresolvePass.REDUCE_STRUCTURAL)
            val oldRows = if (captureImpact) Array(slotCountBefore) { m.rowOrNull(it) } else null
            val oldFactors = if (captureImpact) Array(slotCountBefore) { m.factorOrNull(it) } else null
            val oldOrigins = if (captureImpact) Array(slotCountBefore) { m.originOrNull(it) } else null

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
            val tempCursor = MatrixChangeCursor(
                slotPos = slotLogBefore,
                boolColPos = boolLogBefore,
                intColPos = intLogBefore,
                realColPos = realLogBefore,
            )
            val touchedSlots = m.changeLog.drainSlotIds(tempCursor, m.slotCount) { m.isLive(it) }
            val touchedBools = m.changeLog.drainBoolCols(tempCursor)
            val touchedInts = m.changeLog.drainIntCols(tempCursor)
            val touchedReals = m.changeLog.drainRealCols(tempCursor)

            if (captureImpact && oldRows != null && oldFactors != null && oldOrigins != null) {
                val removed = ArrayList<Factor>()
                val added = ArrayList<Factor>()
                for (slot in touchedSlots) {
                    if (slot < slotCountBefore) {
                        val oldF = oldFactors[slot] ?: oldOrigins[slot]
                        if (oldF != null) {
                            removed.add(oldF)
                        } else {
                            oldRows[slot]?.let { removed.addAll(PresolveMatrixCodec.materializeRow(it)) }
                        }
                        if (m.isLive(slot)) added.addAll(PresolveMatrixCodec.materializeSlot(m, slot))
                    } else if (m.isLive(slot)) {
                        added.addAll(PresolveMatrixCodec.materializeSlot(m, slot))
                    }
                }
                invocation.recordStructuralImpactFactors(
                    problem,
                    removed,
                    added,
                    m.rebuildsSince(rebuildCountBefore),
                    structuralImpactLimit,
                    token,
                )
            }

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

            if (state.finiteReconstructs.size > finiteReconstructsBefore) {
                flushRebuildsToStages(m)
                for (i in finiteReconstructsBefore until state.finiteReconstructs.size) {
                    reconstructStages.add(state.finiteReconstructs[i])
                }
                liftDescribedByRebuild = false
            }

            ctx = ctx.withObjective(m.objective)
            changed += deltaUnits
            PassOutcome.CHANGED
        }
    }

    private fun flushRebuildsToStages(m: PresolveMatrix) {
        if (m.rebuildCount <= flushedRebuildCount) return
        val slice = m.rebuildsSince(flushedRebuildCount)
        flushedRebuildCount = m.rebuildCount
        slice.asSampleLift()?.let(reconstructStages::add)
    }

    fun composedRebuilds(): SourceRebuilds = matrix?.composedRebuilds() ?: SourceRebuilds.NONE

    fun composedLift(): (Sample) -> Sample {
        val m = matrix ?: return { it }
        if (liftDescribedByRebuild) return m.composedRebuilds().asSampleLift() ?: { it }
        flushRebuildsToStages(m)
        return PresolveRoundEngine.compose(reconstructStages)
    }

    override fun complexity(): Long {
        val m = matrix
        return if (m != null) {
            matrixComplexity(m, isFinite)
        } else if (isFinite && finiteBase != null) {
            PresolveShared.problemComplexity(finiteBase.factors.size, finiteBase.rootIntDomainsInPlace)
        } else {
            problem.factors.size.toLong()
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

private fun PresolveBudget?.repeatsSource(pass: PresolvePass, invocation: PresolveInvocation?): Boolean =
    this != null && invocation != null && sourceCovers(pass, invocation.input)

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
        val ctx = context.copy(preserveStructure = config.preserveStructure).withCancellation(stop)
            .withPresolveBudget(context.presolveBudget)
            .withAffinePivotOrder(config.affinePivotOrder)
        val host = MatrixRoundHost(
            problem = problem,
            isFinite = false,
            passes = passes,
            initialCtx = ctx,
            stop = stop,
            structuralImpactLimit = config.structuralImpactLimit,
        )
        val rounds = PresolveRoundEngine.run(
            passes,
            config.maxRounds,
            stop,
            ctx.presolveBudget,
            host,
            config.abortFraction,
        )
        val m = host.matrix
        val foldsSingleVar = PresolvePass.STRENGTHEN_COEFFICIENTS in passes ||
            PresolvePass.REMOVE_REDUNDANT in passes
        var postFolded = false
        if (!rounds.infeasible && m != null && !m.infeasible && foldsSingleVar && !stop()) {
            val pollOnly = ExecutionControl { stop() }
            postFolded = m.foldAllSingleVarRows(pollOnly)
        }
        cancellation()
        val infeasible = rounds.infeasible || m?.infeasible == true
        val fired = if (postFolded && rounds.fired.isEmpty()) {
            listOf(
                if (PresolvePass.STRENGTHEN_COEFFICIENTS in passes) {
                    PresolvePass.STRENGTHEN_COEFFICIENTS
                } else {
                    PresolvePass.REMOVE_REDUNDANT
                },
            )
        } else {
            rounds.fired
        }
        if (infeasible) {
            return SourcePresolved(
                problem,
                fired,
                infeasible = true,
                rebuild = host.composedRebuilds(),
                objective = host.ctx.linearObjective,
            )
        }
        if (m == null || (!m.modified && fired.isEmpty())) {
            return SourcePresolved(problem)
        }
        val materialized = checkNotNull(PresolveMatrixCodec.materialize(m))
        return SourcePresolved(
            materialized,
            fired,
            infeasible = false,
            rebuild = host.composedRebuilds(),
            objective = host.ctx.linearObjective,
        )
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
    ): Presolved = runInternal(problem, config, context, cancellation, runBinarySubstitution = false)

    internal fun runInternal(
        problem: BakedProblem,
        config: PresolveConfig,
        context: PresolveContext = PresolveContext.EMPTY,
        cancellation: ExecutionControl = ExecutionControl.Never,
        runBinarySubstitution: Boolean = false,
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
        // Derive the underdetermined flag once from the original problem — later rounds shrink the factor
        // set, so a per-round ratio would spuriously read as underdetermined.
        val underdetermined = problem.factors.isNotEmpty() &&
            problem.numIntVars.toLong() > problem.factors.size.toLong() * UNDERDETERMINED_RATIO
        val ctx = context.copy(preserveStructure = config.preserveStructure).withCancellation(stop)
            .withAffineUnderdetermined(underdetermined)
            .withAffinePivotOrder(config.affinePivotOrder)
            .withPresolveBudget(context.presolveBudget)
        val host = MatrixRoundHost(
            problem = problem,
            isFinite = true,
            passes = passes,
            initialCtx = ctx,
            stop = stop,
            structuralImpactLimit = config.structuralImpactLimit,
            finiteBase = problem,
        )

        val fired = LinkedHashSet<PresolvePass>()
        var infeasible = false
        if (runBinarySubstitution) {
            val allowMixed = config.affinePivotOrder == AffinePivotOrder.REWRITE_COST
            if (host.runBinarySubstitution(allowMixed)) {
                fired.add(PresolvePass.SUBSTITUTE_BINARY_COLUMNS)
                if (host.matrix?.infeasible == true) infeasible = true
            }
        }
        if (!infeasible && passes.isNotEmpty() && maxRounds > 0 && !stop()) {
            val rounds = PresolveRoundEngine.run(
                passes, maxRounds, stop, ctx.presolveBudget, host, config.abortFraction,
            )
            fired.addAll(rounds.fired)
            infeasible = infeasible || rounds.infeasible || host.matrix?.infeasible == true
        }

        val m = host.matrix
        val foldsSingleVar = PresolvePass.STRENGTHEN_COEFFICIENTS in passes ||
            PresolvePass.REMOVE_REDUNDANT in passes
        var postFolded = false
        if (!infeasible && m != null && !m.infeasible && foldsSingleVar && !stop()) {
            val pollOnly = ExecutionControl { stop() }
            postFolded = m.foldAllSingleVarRows(pollOnly)
            if (m.infeasible) infeasible = true
        }
        if (postFolded && fired.isEmpty()) {
            fired.add(
                if (PresolvePass.STRENGTHEN_COEFFICIENTS in passes) {
                    PresolvePass.STRENGTHEN_COEFFICIENTS
                } else {
                    PresolvePass.REMOVE_REDUNDANT
                },
            )
        }
        cancellation()

        if (m == null || (!m.modified && fired.isEmpty() && !infeasible)) {
            return Presolved(problem, { it }, emptyList(), infeasible = false).also {
                it.mapping = SourceMapping(problem, problem, TransformationGuarantees.IDENTITY)
            }
        }

        val firedList = fired.toList()
        val transformed = ctx.presolveBudget.observePreparation(
            PresolvePreparationStage.FINITE_MATERIALIZATION,
            PresolveLane.FINITE,
            problem,
            stop,
            output = { it },
        ) { token, observation ->
            val materialized = checkNotNull(PresolveMatrixCodec.materialize(m))
            val domains = Array(m.numIntVars) { v ->
                m.columns.closedIntDomainOrNull(v) ?: problem.rootIntDomain(v)
            }
            if (infeasible || m.infeasible) {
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
                )
            } else if (ctx.presolveBudget?.admitsRootConstruction(materialized, token) == false) {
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
                )
            } else {
                PresolveShared.rebuildProblem(
                    problem = problem,
                    factors = materialized.factors.asList(),
                    intDomains = domains,
                    bakeConfig = ctx.bakeConfig,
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
        val mapping = SourceMapping(
            problem,
            transformed,
            firedList.transformationGuarantees(),
            host.composedRebuilds(),
            liftDescribedByRebuild = host.liftDescribedByRebuild,
            lift = host.composedLift(),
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
}
