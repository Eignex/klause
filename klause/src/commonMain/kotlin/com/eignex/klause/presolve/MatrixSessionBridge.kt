package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.presolve.linear.AffineMatrixOptions
import com.eignex.klause.presolve.linear.AffineSingletons
import com.eignex.klause.presolve.linear.DependentEqualities
import com.eignex.klause.presolve.linear.LinearSubSumAggregation
import com.eignex.klause.presolve.linear.SingletonInequalityProjection
import com.eignex.klause.presolve.structural.ComparisonClauseFold
import com.eignex.klause.presolve.structural.DuplicateColumnMerges
import com.eignex.klause.presolve.structural.DuplicateColumns
import com.eignex.klause.presolve.structural.RedundantConstraints
import com.eignex.klause.presolve.structural.StructuralReduction
import com.eignex.klause.presolve.structural.SubsetDomination
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// Bridges PresolveMatrix and all Stage.PROBLEM presolve passes into the Presolver round hosts (source,
// finite fresh, and finite incremental) so every pass shares one persistent session matrix across rounds
// without reloading or rematerializing unchanged factors. Pure-clausal models stay on a lightweight
// clause-only fast path for passes that have nothing to read on clauses.
internal class MatrixSessionBridge(
    private val isFinite: Boolean,
    passes: List<PresolvePass>,
) {
    private val hasStrengthen = PresolvePass.STRENGTHEN_COEFFICIENTS in passes
    private val hasDiophantine = PresolvePass.REDUCE_DIOPHANTINE in passes

    private var matrix: PresolveMatrix? = null
    private val sweepCursor = MatrixChangeCursor()
    private val parallelRows = MatrixParallelRows()
    private val subsets = SubsetDomination()
    private val subsetCursor = MatrixChangeCursor()
    private val globalCursor = MatrixChangeCursor()
    private val affineCursor = MatrixChangeCursor()
    private val aggregateCursor = MatrixChangeCursor()
    private val sparsifyCursor = MatrixChangeCursor()
    private val dependentCursor = MatrixChangeCursor()
    private val singletonCursor = MatrixChangeCursor()
    private val dupColumnsCursor = MatrixChangeCursor()
    private val dualFixCursor = MatrixChangeCursor()
    private val structuralCursor = MatrixChangeCursor()
    private val comparisonCursor = MatrixChangeCursor()
    private val xorCursor = MatrixChangeCursor()
    private val clauseSubsumeCursor = MatrixChangeCursor()
    private val amoCursor = MatrixChangeCursor()
    private val implicationCursor = MatrixChangeCursor()
    private val bveCursor = MatrixChangeCursor()
    private val bceCursor = MatrixChangeCursor()
    private val probeOpenCursor = MatrixChangeCursor()
    private val probeCursor = MatrixChangeCursor()
    private val symmetryCursor = MatrixChangeCursor()
    private val objSymmetryCursor = MatrixChangeCursor()

    // Bidirectional mapping between current Problem.factors indices and PresolveMatrix slots.
    private var factorIndexToSlot = IntArrayList(0)
    private var slotToFactorIndex = IntArrayList(0)
    private var mappingValid = false

    // Tracks Boolean columns already emitted as unit Clauses by matrix passes in this session.
    private var emittedBoolPins: DynamicBits? = null

    // Clause-only fast-path tracking to avoid allocating PresolveMatrix on pure SAT/MaxSAT models.
    private var lastPureClausalFactors: Array<Factor>? = null
    private var lastPureClausalResult = false
    private var clauseDedupCleanFactors: Array<Factor>? = null

    private fun isPureClausal(problem: Problem): Boolean {
        if (matrix != null) return false
        val factors = problem.factors
        if (lastPureClausalFactors === factors) return lastPureClausalResult
        val allClauses = factors.all { it is Clause }
        lastPureClausalFactors = factors
        lastPureClausalResult = allClauses
        return allClauses
    }

    fun invalidate() {
        matrix = null
        sweepCursor.reset()
        parallelRows.reset()
        subsets.resetMatrix()
        subsetCursor.reset()
        globalCursor.reset()
        affineCursor.reset()
        aggregateCursor.reset()
        sparsifyCursor.reset()
        dependentCursor.reset()
        singletonCursor.reset()
        dupColumnsCursor.reset()
        dualFixCursor.reset()
        structuralCursor.reset()
        comparisonCursor.reset()
        xorCursor.reset()
        clauseSubsumeCursor.reset()
        amoCursor.reset()
        implicationCursor.reset()
        bveCursor.reset()
        bceCursor.reset()
        probeOpenCursor.reset()
        probeCursor.reset()
        symmetryCursor.reset()
        objSymmetryCursor.reset()
        factorIndexToSlot.clear()
        slotToFactorIndex.clear()
        mappingValid = false
        emittedBoolPins = null
        lastPureClausalFactors = null
        clauseDedupCleanFactors = null
    }

    private fun ensureLoaded(
        problem: Problem,
        control: ExecutionControl,
        objective: LinearObjective? = null,
    ): PresolveMatrix? {
        matrix?.let {
            if (mappingValid) {
                if (objective != null && it.objective !== objective) it.setObjective(objective)
                return it
            }
        }
        invalidate()
        val loaded = if (isFinite && problem is BakedProblem) {
            PresolveMatrixCodec.loadFinite(problem, objective = objective, control = control, foldSingleVar = false)
        } else {
            PresolveMatrixCodec.load(problem, objective = objective, control = control, foldSingleVar = false)
        } ?: return null
        matrix = loaded
        val n = problem.factors.size
        factorIndexToSlot = IntArrayList(n)
        slotToFactorIndex = IntArrayList(loaded.slotCount)
        for (s in 0 until loaded.slotCount) slotToFactorIndex.add(-1)
        check(loaded.slotCount == n) { "expected 1-to-1 slot load without folding" }
        for (i in 0 until n) {
            factorIndexToSlot.add(i)
            slotToFactorIndex[i] = i
        }
        mappingValid = true
        emittedBoolPins = DynamicBits(loaded.numBoolVars).apply {
            for (b in 0 until loaded.numBoolVars) {
                add(loaded.columns.isBoolPinned(b))
            }
        }
        return loaded
    }

    // Synchronizes a delta applied by a non-matrix pass in SOURCE lane into the live PresolveMatrix.
    fun syncExternalSourceDelta(
        delta: SourceDelta,
        control: ExecutionControl,
    ) {
        if (delta.isEmpty) return
        clauseDedupCleanFactors = null
        lastPureClausalFactors = null
        val m = matrix ?: return
        if (!mappingValid || delta.clippedValueSets.isNotEmpty()) {
            invalidate()
            return
        }
        val dropped = IntHashSet(delta.droppedIndices.size)
        for (idx in delta.droppedIndices) {
            dropped.add(idx)
            val slot = factorIndexToSlot[idx]
            if (slot >= 0) {
                m.tombstone(slot, control)
                slotToFactorIndex[slot] = -1
            }
        }
        val nextFactorToSlot =
            IntArrayList(factorIndexToSlot.size - delta.droppedIndices.size + delta.addedFactors.size)
        for (i in 0 until factorIndexToSlot.size) {
            if (i !in dropped) {
                val slot = factorIndexToSlot[i]
                if (slot >= 0) slotToFactorIndex[slot] = nextFactorToSlot.size
                nextFactorToSlot.add(slot)
            }
        }
        for (f in delta.addedFactors) {
            val slot = PresolveMatrixCodec.ingestFactor(
                m, f, isImplied = false, scan = control, foldSingleVar = false, markAsModified = true,
            )
            while (slotToFactorIndex.size <= slot) slotToFactorIndex.add(-1)
            if (slot >= 0) slotToFactorIndex[slot] = nextFactorToSlot.size
            nextFactorToSlot.add(slot)
        }
        factorIndexToSlot = nextFactorToSlot
        delta.bounds?.let { bounds ->
            for (v in 0 until bounds.size) {
                if (bounds.hasLower(v)) m.tightenIntLower(v, bounds.lower(v), control)
                if (bounds.hasUpper(v)) m.tightenIntUpper(v, bounds.upper(v), control)
            }
        }
        delta.realLower?.let { rLo ->
            for (r in rLo.indices) m.tightenRealLower(r, rLo[r], control)
        }
        delta.realUpper?.let { rHi ->
            for (r in rHi.indices) m.tightenRealUpper(r, rHi[r], control)
        }
        delta.objective?.let { m.setObjective(it) }
    }

    // Synchronizes a delta applied by a non-matrix pass in FINITE lane into the live PresolveMatrix.
    fun syncExternalFiniteDelta(
        delta: PassDelta,
        control: ExecutionControl,
    ) {
        if (delta.isEmpty) return
        clauseDedupCleanFactors = null
        lastPureClausalFactors = null
        val m = matrix ?: return
        if (!mappingValid) {
            invalidate()
            return
        }
        delta.domains?.let { domains ->
            for (v in domains.indices) {
                val d = domains[v]
                if (m.columns.hasIntLower(v) && d.min < m.columns.intLower(v)) {
                    invalidate()
                    return
                }
                if (m.columns.hasIntUpper(v) && d.max > m.columns.intUpper(v)) {
                    invalidate()
                    return
                }
            }
        }
        val dropped = IntHashSet(delta.droppedIndices.size)
        for (idx in delta.droppedIndices) {
            dropped.add(idx)
            val slot = factorIndexToSlot[idx]
            if (slot >= 0) {
                m.tombstone(slot, control)
                slotToFactorIndex[slot] = -1
            }
        }
        val nextFactorToSlot =
            IntArrayList(factorIndexToSlot.size - delta.droppedIndices.size + delta.addedFactors.size)
        for (i in 0 until factorIndexToSlot.size) {
            if (i !in dropped) {
                val slot = factorIndexToSlot[i]
                if (slot >= 0) slotToFactorIndex[slot] = nextFactorToSlot.size
                nextFactorToSlot.add(slot)
            }
        }
        for (f in delta.addedFactors) {
            val slot = PresolveMatrixCodec.ingestFactor(
                m, f, isImplied = false, scan = control, foldSingleVar = false, markAsModified = true,
            )
            while (slotToFactorIndex.size <= slot) slotToFactorIndex.add(-1)
            if (slot >= 0) slotToFactorIndex[slot] = nextFactorToSlot.size
            nextFactorToSlot.add(slot)
        }
        factorIndexToSlot = nextFactorToSlot
        delta.domains?.let { domains ->
            for (v in domains.indices) {
                m.syncFiniteIntDomain(v, domains[v], control)
            }
        }
        delta.realLower?.let { rLo ->
            for (r in rLo.indices) m.tightenRealLower(r, rLo[r], control)
        }
        delta.realUpper?.let { rHi ->
            for (r in rHi.indices) m.tightenRealUpper(r, rHi[r], control)
        }
        delta.objective?.let { m.setObjective(it) }
    }

    // Syncs post-propagation finite root state (e.g., from PresolveSession) into matrix columns.
    fun syncFiniteRootDomains(problem: BakedProblem, control: ExecutionControl) {
        val m = matrix ?: return
        val domains = problem.rootIntDomainsInPlace
        for (v in domains.indices) {
            val d = domains[v]
            if ((m.columns.hasIntLower(v) && d.min < m.columns.intLower(v)) ||
                (m.columns.hasIntUpper(v) && d.max > m.columns.intUpper(v))
            ) {
                invalidate()
                return
            }
            m.syncFiniteIntDomain(v, d, control)
        }
        val implied = problem.rootDeductions as? com.eignex.klause.propagation.PropagationResult.Implied ?: return
        val emitted = emittedBoolPins
        for (i in implied.boolKeys.indices) {
            val b = implied.boolKeys[i]
            if (b in 0 until m.numBoolVars) {
                if (m.pinBool(b, implied.boolValues[i], control)) {
                    if (emitted != null) {
                        while (emitted.size <= b) emitted.add(false)
                        emitted.set(b)
                    }
                }
            }
        }
    }

    private fun ensureSyncedFinite(
        problem: BakedProblem,
        control: ExecutionControl,
        objective: LinearObjective? = null,
    ): PresolveMatrix? {
        ensureLoaded(problem, control, objective) ?: return null
        syncFiniteRootDomains(problem, control)
        return matrix ?: ensureLoaded(problem, control, objective)
    }

    // --- Pass runners: Sweep (STRENGTHEN_COEFFICIENTS + REDUCE_DIOPHANTINE) ---

    fun runStrengthenSource(problem: Problem, control: ExecutionControl): SourceDelta {
        if (isPureClausal(problem)) return SourceDelta()
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val options = RowSweepOptions(
            foldFixed = true,
            tightenActivity = true,
            strengthenCoefficients = true,
            reduceDiophantine = hasDiophantine,
            carveSmallDomains = false,
        )
        return runSweepSource(problem, m, options, control)
    }

    fun runDiophantineSource(problem: Problem, control: ExecutionControl): SourceDelta {
        if (isPureClausal(problem)) return SourceDelta()
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        if (hasStrengthen && sweepCursor.hasVisitedSlots && !hasPendingSweepWork(m)) {
            return SourceDelta()
        }
        val options = if (hasStrengthen) {
            RowSweepOptions(
                foldFixed = true,
                tightenActivity = true,
                strengthenCoefficients = true,
                reduceDiophantine = true,
                carveSmallDomains = false,
            )
        } else {
            RowSweepOptions(
                foldFixed = false,
                tightenActivity = false,
                strengthenCoefficients = false,
                reduceDiophantine = true,
                carveSmallDomains = false,
            )
        }
        return runSweepSource(problem, m, options, control)
    }

    fun runStrengthenFinite(problem: BakedProblem, control: ExecutionControl): PassDelta {
        if (isPureClausal(problem)) return PassDelta()
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val options = RowSweepOptions(
            foldFixed = true,
            tightenActivity = true,
            strengthenCoefficients = true,
            reduceDiophantine = hasDiophantine,
            carveSmallDomains = true,
        )
        return runSweepFinite(problem, synced, options, control)
    }

    fun runDiophantineFinite(problem: BakedProblem, control: ExecutionControl): PassDelta {
        if (isPureClausal(problem)) return PassDelta()
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        if (hasStrengthen && sweepCursor.hasVisitedSlots && !hasPendingSweepWork(synced)) {
            return PassDelta()
        }
        val options = if (hasStrengthen) {
            RowSweepOptions(
                foldFixed = true,
                tightenActivity = true,
                strengthenCoefficients = true,
                reduceDiophantine = true,
                carveSmallDomains = true,
            )
        } else {
            RowSweepOptions(
                foldFixed = false,
                tightenActivity = false,
                strengthenCoefficients = false,
                reduceDiophantine = true,
                carveSmallDomains = true,
            )
        }
        return runSweepFinite(problem, synced, options, control)
    }

    // --- Pass runners: REMOVE_REDUNDANT (phases 1-5 directly on PresolveMatrix) ---

    fun runSubsumeSource(problem: Problem, control: ExecutionControl): SourceDelta {
        if (isPureClausal(problem)) {
            return runPureClausalSubsume(problem, control).asSourceDelta()
        }
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        return runSubsumeOnMatrix(problem, m, control).asSourceDelta()
    }

    fun runSubsumeFinite(problem: BakedProblem, control: ExecutionControl): PassDelta {
        if (isPureClausal(problem)) {
            return runPureClausalSubsume(problem, control)
        }
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        return runSubsumeOnMatrix(problem, synced, control)
    }

    private fun runPureClausalSubsume(problem: Problem, control: ExecutionControl): PassDelta {
        if (clauseDedupCleanFactors === problem.factors) return PassDelta()
        val drops = MatrixParallelRows.deduplicateClausesOnly(problem.factors, control) ?: return PassDelta()
        if (drops.isEmpty()) {
            clauseDedupCleanFactors = problem.factors
            return PassDelta()
        }
        return PassDelta(droppedIndices = drops)
    }

    private fun runSubsumeOnMatrix(
        problem: Problem,
        m: PresolveMatrix,
        control: ExecutionControl,
    ): PassDelta {
        val snap = snapshotMatrixLogs(m)
        val p12 = parallelRows.reconcile(m, control)
        if (p12.infeasible) return PassDelta(infeasible = true)
        if (p12.interrupted) return PassDelta()
        val p35Changed = RedundantConstraints.applyPhases3To5OnMatrix(
            m, subsets, subsetCursor, globalCursor, control,
        )
        if (!p12.changed && !p35Changed) return PassDelta()
        val fDelta = extractFactorDelta(problem, m, snap)
        if (fDelta.isNoOp(problem.factors)) {
            rebindNoOpMapping(problem.factors, fDelta)
            return PassDelta()
        }
        commitFactorMapping(fDelta.droppedIndices, fDelta.addedSlots)
        return PassDelta(droppedIndices = fDelta.droppedIndices, addedFactors = fDelta.addedFactors)
    }

    // --- Pass runners: ELIMINATE_AFFINE_SINGLETONS ---

    fun hasAffineWork(control: ExecutionControl): Boolean {
        val m = matrix ?: return true
        if (!mappingValid || !affineCursor.hasVisitedSlots) return true
        if (m.changeLog.hasPendingIntCols(affineCursor)) return true
        if (!m.changeLog.hasPendingSlots(affineCursor)) return false
        val saved = affineCursor.copy()
        val touched = m.changeLog.drainSlotIds(affineCursor, m.slotCount) { m.isLive(it) }
        control.charge(touched.size.toLong())
        for (slot in touched) {
            if (!m.isLive(slot)) {
                affineCursor.restoreFrom(saved)
                return true
            }
            val row = m.rowOrNull(slot) ?: continue
            if (com.eignex.klause.presolve.linear.isAffineDefinition(row)) {
                affineCursor.restoreFrom(saved)
                return true
            }
        }
        m.syncCursor(affineCursor)
        return false
    }

    fun runAffineSource(problem: Problem, ctx: PresolveContext, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control, ctx.linearObjective) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = AffineSingletons.eliminateOnMatrix(
            m,
            affineCursor,
            AffineMatrixOptions(
                objectiveIntVars = ctx.objectiveIntVars,
                objective = ctx.linearObjective,
                isFinite = false,
                capWide = false,
                pivotOrder = ctx.affinePivotOrder,
                preserveStructure = ctx.preserveStructure,
            ),
            control,
        )
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runAffineFinite(problem: BakedProblem, ctx: PresolveContext, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control, ctx.linearObjective) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = AffineSingletons.eliminateOnMatrix(
            synced,
            affineCursor,
            AffineMatrixOptions(
                objectiveIntVars = ctx.objectiveIntVars,
                objective = ctx.linearObjective,
                isFinite = true,
                capWide = ctx.affineUnderdetermined,
                pivotOrder = ctx.affinePivotOrder,
                preserveStructure = ctx.preserveStructure,
            ),
            control,
        )
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: AGGREGATE_SUB_SUMS & SPARSIFY_LINEAR_ROWS ---

    fun runAggregateSource(problem: Problem, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = LinearSubSumAggregation.aggregateOnMatrix(m, aggregateCursor, control)
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runAggregateFinite(problem: BakedProblem, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = LinearSubSumAggregation.aggregateOnMatrix(synced, aggregateCursor, control)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    fun runSparsifySource(problem: Problem, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = LinearSubSumAggregation.sparsifyOnMatrix(m, sparsifyCursor, control)
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runSparsifyFinite(problem: BakedProblem, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = LinearSubSumAggregation.sparsifyOnMatrix(synced, sparsifyCursor, control)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: DROP_DEPENDENT_EQUALITIES ---

    fun runDependentSource(problem: Problem, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = DependentEqualities.dropImpliedOnMatrix(m, dependentCursor, control)
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runDependentFinite(problem: BakedProblem, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = DependentEqualities.dropImpliedOnMatrix(synced, dependentCursor, control)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: PROJECT_SINGLETON_INEQUALITIES ---

    fun runSingletonSource(problem: Problem, ctx: PresolveContext, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = SingletonInequalityProjection.projectOnMatrix(m, singletonCursor, ctx.objectiveIntVars, control)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runSingletonFinite(problem: BakedProblem, ctx: PresolveContext, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = SingletonInequalityProjection.projectOnMatrix(
            synced, singletonCursor, ctx.objectiveIntVars, control,
        )
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: MERGE_DUPLICATE_COLUMNS ---

    fun runDupColumnsSource(problem: Problem, ctx: PresolveContext, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = DuplicateColumns.mergeOnMatrix(
            m, dupColumnsCursor, ctx.objectiveIntVars, isFinite = false, control = control,
        )
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runDupColumnsFinite(problem: BakedProblem, ctx: PresolveContext, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = DuplicateColumns.mergeOnMatrix(
            synced, dupColumnsCursor, ctx.objectiveIntVars, isFinite = true, control = control,
        )
        if (!result.changed) return PassDelta()
        val lift = DuplicateColumnMerges(result.finiteBatches)::reconstruct
        return extractFiniteDelta(problem, synced, snap, extraReconstruct = lift)
    }

    // --- Pass runners: DUAL_FIX ---

    fun runDualFixSource(problem: Problem, ctx: PresolveContext, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = DominatedVariables.fixOnMatrix(
            m, dualFixCursor, ctx.objectiveIntCoeffs, ctx.objectiveBoolCoeffs, control,
        )
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runDualFixFinite(problem: BakedProblem, ctx: PresolveContext, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = DominatedVariables.fixOnMatrix(
            synced, dualFixCursor, ctx.objectiveIntCoeffs, ctx.objectiveBoolCoeffs, control,
        )
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: REDUCE_STRUCTURAL ---

    fun runStructuralSource(problem: Problem, ctx: PresolveContext, control: ExecutionControl): SourceDelta {
        if (isPureClausal(problem)) return SourceDelta()
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = StructuralReduction.reduceOnMatrix(
            m, structuralCursor, isFinite = false, preserveStructure = ctx.preserveStructure, control = control,
        )
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap, preserveClippedBounds = result.clippedDeclarations)
    }

    fun runStructuralFinite(problem: BakedProblem, ctx: PresolveContext, control: ExecutionControl): PassDelta {
        if (isPureClausal(problem)) return PassDelta()
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = StructuralReduction.reduceOnMatrix(
            synced, structuralCursor, isFinite = true, preserveStructure = ctx.preserveStructure, control = control,
        )
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: FOLD_COMPARISON_CLAUSES ---

    fun runComparisonFoldSource(problem: Problem, ctx: PresolveContext, control: ExecutionControl): SourceDelta {
        if (isPureClausal(problem)) return SourceDelta()
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = ComparisonClauseFold.foldOnMatrix(
            m, comparisonCursor, ctx.objectiveBoolVars, ctx.keepBinaryComparisons, ctx.objectiveIntVars, control,
        )
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runComparisonFoldFinite(problem: BakedProblem, ctx: PresolveContext, control: ExecutionControl): PassDelta {
        if (isPureClausal(problem)) return PassDelta()
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = ComparisonClauseFold.foldOnMatrix(
            synced, comparisonCursor, ctx.objectiveBoolVars, ctx.keepBinaryComparisons, ctx.objectiveIntVars, control,
        )
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: DERIVE_XOR_UNITS ---

    fun runXorSource(problem: Problem, control: ExecutionControl): SourceDelta {
        if (isPureClausal(problem)) return SourceDelta()
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = XorUnits.deriveOnMatrix(m, xorCursor, control)
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runXorFinite(problem: BakedProblem, control: ExecutionControl): PassDelta {
        if (isPureClausal(problem)) return PassDelta()
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = XorUnits.deriveOnMatrix(synced, xorCursor, control)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: SUBSUME_CLAUSES ---

    fun runClauseSubsumeSource(problem: Problem, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = OriginalClauseSubsumption.simplifyOnMatrix(m, clauseSubsumeCursor, control)
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runClauseSubsumeFinite(problem: BakedProblem, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = OriginalClauseSubsumption.simplifyOnMatrix(synced, clauseSubsumeCursor, control)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: MERGE_AMO_CLIQUES ---

    fun runAmoSource(problem: Problem, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = AmoCliqueMerge.mergeOnMatrix(m, amoCursor, source = true, control = control)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runAmoFinite(problem: BakedProblem, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = AmoCliqueMerge.mergeOnMatrix(synced, amoCursor, source = false, control = control)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: IMPLICATION_GRAPH ---

    fun runImplicationSource(problem: Problem, ctx: PresolveContext, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = ImplicationGraph.reduceOnMatrix(
            m, implicationCursor, isFinite = false, maxCandidates = IMPLICATION_GRAPH_MAX_CANDIDATES,
            objectiveBoolVars = ctx.objectiveBoolVars, control = control,
        )
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runImplicationFinite(problem: BakedProblem, ctx: PresolveContext, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = ImplicationGraph.reduceOnMatrix(
            synced, implicationCursor, isFinite = true, maxCandidates = IMPLICATION_GRAPH_MAX_CANDIDATES,
            objectiveBoolVars = ctx.objectiveBoolVars, finiteProblem = problem, control = control,
        )
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: ELIMINATE_BOOL_VARS ---

    fun runBveSource(problem: Problem, ctx: PresolveContext, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = BoundedVariableElimination.eliminateOnMatrix(m, bveCursor, ctx.objectiveBoolVars, control)
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runBveFinite(problem: BakedProblem, ctx: PresolveContext, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = BoundedVariableElimination.eliminateOnMatrix(synced, bveCursor, ctx.objectiveBoolVars, control)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: ELIMINATE_BLOCKED_CLAUSES ---

    fun runBceSource(problem: Problem, ctx: PresolveContext, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = BlockedClauseElimination.eliminateOnMatrix(m, bceCursor, ctx.objectiveBoolVars, control)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runBceFinite(problem: BakedProblem, ctx: PresolveContext, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = BlockedClauseElimination.eliminateOnMatrix(synced, bceCursor, ctx.objectiveBoolVars, control)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: PROBE_OPEN_RANGES & PROBE ---

    fun runProbeOpenSource(problem: Problem, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = Probing.probeIntervalOnMatrix(m, probeOpenCursor, PROBE_PASS_MAX_CANDIDATES, control)
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runProbeOpenFinite(problem: BakedProblem, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = Probing.probeIntervalOnMatrix(synced, probeOpenCursor, PROBE_PASS_MAX_CANDIDATES, control)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    fun runProbeSource(problem: Problem, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = Probing.probeIntervalOnMatrix(m, probeCursor, PROBE_PASS_MAX_CANDIDATES, control)
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    fun runProbeFinite(problem: BakedProblem, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = Probing.probeFiniteOnMatrix(synced, probeCursor, problem, PROBE_PASS_MAX_CANDIDATES, control)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Pass runners: BREAK_SYMMETRIES & BREAK_OBJECTIVE_SYMMETRIES ---

    fun runSymmetrySource(problem: Problem, ctx: PresolveContext, control: ExecutionControl): SourceDelta {
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        val snap = snapshotMatrixLogs(m)
        val result = SymmetryBreaking.breakOnMatrix(
            m,
            symmetryCursor,
            isFinite = false,
            objectiveIntVars = ctx.objectiveIntVars,
            objectiveBoolVars = ctx.objectiveBoolVars,
            solutionSetSensitive = ctx.solutionSetSensitive,
            modelBreaksSymmetry = ctx.modelBreaksSymmetry,
            control = control,
        )
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap, extraClippedValueSets = result.clippedValueSets)
    }

    fun runSymmetryFinite(problem: BakedProblem, ctx: PresolveContext, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = SymmetryBreaking.breakOnMatrix(
            synced,
            symmetryCursor,
            isFinite = true,
            objectiveIntVars = ctx.objectiveIntVars,
            objectiveBoolVars = ctx.objectiveBoolVars,
            solutionSetSensitive = ctx.solutionSetSensitive,
            modelBreaksSymmetry = ctx.modelBreaksSymmetry,
            control = control,
        )
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    fun runObjectiveSymmetryFinite(problem: BakedProblem, ctx: PresolveContext, control: ExecutionControl): PassDelta {
        val synced = ensureSyncedFinite(problem, control, ctx.linearObjective) ?: return PassDelta()
        val snap = snapshotMatrixLogs(synced)
        val result = SymmetryBreaking.breakOnMatrix(
            synced,
            objSymmetryCursor,
            isFinite = true,
            objectiveIntVars = ctx.objectiveIntVars,
            objectiveBoolVars = ctx.objectiveBoolVars,
            objective = ctx.linearObjective,
            useObjectiveSymmetry = true,
            solutionSetSensitive = ctx.solutionSetSensitive,
            modelBreaksSymmetry = ctx.modelBreaksSymmetry,
            control = control,
        )
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, synced, snap)
    }

    // --- Sweep helpers ---

    private fun hasPendingSweepWork(m: PresolveMatrix): Boolean =
        m.changeLog.hasPendingSlots(sweepCursor) ||
            m.changeLog.hasPendingBoolCols(sweepCursor) ||
            m.changeLog.hasPendingIntCols(sweepCursor) ||
            m.changeLog.hasPendingRealCols(sweepCursor)

    private fun runSweepSource(
        problem: Problem,
        m: PresolveMatrix,
        options: RowSweepOptions,
        control: ExecutionControl,
    ): SourceDelta {
        val snap = snapshotMatrixLogs(m)
        val result = MatrixRowSweep.sweep(m, sweepCursor, options, control)
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractSourceDelta(problem, m, snap)
    }

    private fun runSweepFinite(
        problem: BakedProblem,
        m: PresolveMatrix,
        options: RowSweepOptions,
        control: ExecutionControl,
    ): PassDelta {
        val snap = snapshotMatrixLogs(m)
        val result = MatrixRowSweep.sweep(m, sweepCursor, options, control)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractFiniteDelta(problem, m, snap)
    }

    // --- Matrix delta extraction ---

    private class LogSnapshot(
        val slotCountBefore: Int,
        val slotLogBefore: Int,
        val boolLogBefore: Int,
        val intLogBefore: Int,
        val realLogBefore: Int,
        val rebuildCountBefore: Int,
        val objectiveBefore: LinearObjective?,
    )

    private fun snapshotMatrixLogs(m: PresolveMatrix): LogSnapshot = LogSnapshot(
        slotCountBefore = m.slotCount,
        slotLogBefore = m.changeLog.slotLogSize,
        boolLogBefore = m.changeLog.boolColLogSize,
        intLogBefore = m.changeLog.intColLogSize,
        realLogBefore = m.changeLog.realColLogSize,
        rebuildCountBefore = m.rebuildCount,
        objectiveBefore = m.objective,
    )

    private class FactorDelta(
        val droppedIndices: IntArray,
        val addedFactors: List<Factor>,
        val addedSlots: IntArrayList,
    ) {
        fun isNoOp(originalFactors: Array<Factor>): Boolean {
            if (droppedIndices.isEmpty() && addedFactors.isEmpty()) return true
            if (droppedIndices.size != addedFactors.size) return false
            val droppedKeys = HashMap<StructuralKey, Int>(droppedIndices.size)
            for (idx in droppedIndices) {
                val key = originalFactors[idx].structuralKey()
                droppedKeys[key] = (droppedKeys[key] ?: 0) + 1
            }
            for (f in addedFactors) {
                val key = f.structuralKey()
                val rem = droppedKeys[key] ?: return false
                if (rem == 1) droppedKeys.remove(key) else droppedKeys[key] = rem - 1
            }
            return droppedKeys.isEmpty()
        }
    }

    private fun extractFactorDelta(problem: Problem, m: PresolveMatrix, snap: LogSnapshot): FactorDelta {
        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        val addedSlots = IntArrayList()

        val tempCursor = MatrixChangeCursor(
            slotPos = snap.slotLogBefore,
            boolColPos = snap.boolLogBefore,
            intColPos = snap.intLogBefore,
            realColPos = snap.realLogBefore,
        )
        val emittedPins = emittedBoolPins ?: DynamicBits(m.numBoolVars).apply {
            for (b in 0 until m.numBoolVars) add(false)
            emittedBoolPins = this
        }
        while (emittedPins.size < m.numBoolVars) emittedPins.add(false)

        fun recordUnitClausePin(f: Factor) {
            if (f is Clause && f.literals.size == 1) {
                val lit = f.literals[0]
                val b = Lit.variable(lit)
                if (b in 0 until m.numBoolVars && m.columns.boolValueOrNull(b) == Lit.isPositive(lit)) {
                    emittedPins.set(b)
                }
            }
        }

        val touchedSlots = m.changeLog.drainSlotIds(tempCursor, m.slotCount) { m.isLive(it) }
        for (slot in touchedSlots) {
            if (slot < snap.slotCountBefore) {
                val origIdx = if (slot < slotToFactorIndex.size) slotToFactorIndex[slot] else -1
                if (origIdx < 0) continue
                if (!m.isLive(slot)) {
                    dropped.add(origIdx)
                } else {
                    val emitted = materializeSlot(m, slot)
                    if (emitted.size == 1 && emitted[0] === problem.factors[origIdx]) continue
                    dropped.add(origIdx)
                    for (f in emitted) {
                        recordUnitClausePin(f)
                        added.add(f)
                        addedSlots.add(if (emitted.size == 1) slot else -1)
                    }
                    if (emitted.size != 1) mappingValid = false
                }
            } else if (m.isLive(slot)) {
                val emitted = materializeSlot(m, slot)
                for (f in emitted) {
                    recordUnitClausePin(f)
                    added.add(f)
                    addedSlots.add(if (emitted.size == 1) slot else -1)
                }
                if (emitted.size != 1) mappingValid = false
            }
        }

        val changedBools = m.changeLog.drainBoolCols(tempCursor)
        for (b in changedBools) {
            if (m.columns.isBoolPinned(b) && !emittedPins[b]) {
                emittedPins.set(b)
                val value = checkNotNull(m.columns.boolValueOrNull(b))
                added.add(Clause(intArrayOf(Lit.make(b, value))))
                addedSlots.add(-1)
            }
        }

        val droppedArr = dropped.toIntArray()
        droppedArr.sort()
        return FactorDelta(droppedArr, added, addedSlots)
    }

    private fun materializeSlot(m: PresolveMatrix, slot: Int): List<Factor> {
        m.factorOrNull(slot)?.let { return listOf(it) }
        m.originOrNull(slot)?.let { return listOf(it) }
        val row = m.rowOrNull(slot) ?: return emptyList()
        return PresolveMatrixCodec.materializeRow(row)
    }

    private fun extractSourceDelta(
        problem: Problem,
        m: PresolveMatrix,
        snap: LogSnapshot,
        extraClippedValueSets: Map<Int, IntDomain> = emptyMap(),
        preserveClippedBounds: Boolean = false,
    ): SourceDelta {
        val fDelta = extractFactorDelta(problem, m, snap)
        val tempCursor = MatrixChangeCursor(
            slotPos = snap.slotLogBefore,
            boolColPos = snap.boolLogBefore,
            intColPos = snap.intLogBefore,
            realColPos = snap.realLogBefore,
        )
        val changedInts = m.changeLog.drainIntCols(tempCursor)
        var tightening: IntBounds.Tightening? = null
        var clippedValueSets: MutableMap<Int, IntDomain>? = null
        var extraHoleFactors: MutableList<Factor>? = null
        val curBounds = problem.intBounds
        val canClipStated = !curBounds.hasOpenSides ||
            (curBounds.size > 0 && problem.declaredIntDomains.statedOrNull(0) != null)
        for (v in changedInts) {
            if (m.columns.hasIntLower(v)) {
                val lo = m.columns.intLower(v)
                if (!curBounds.hasLower(v) || lo > curBounds.lower(v)) {
                    (tightening ?: curBounds.tightening().also { tightening = it }).atLeast(v, lo)
                }
            }
            if (m.columns.hasIntUpper(v)) {
                val hi = m.columns.intUpper(v)
                if (!curBounds.hasUpper(v) || hi < curBounds.upper(v)) {
                    (tightening ?: curBounds.tightening().also { tightening = it }).atMost(v, hi)
                }
            }
            val nextDom = m.columns.intDomainOrNull(v)
            if (nextDom != null && nextDom.holeCount > 0L) {
                val prevDom = problem.intDomainOrNull(v)
                if (prevDom == null || nextDom != prevDom) {
                    if (canClipStated && curBounds.hasLower(v) && curBounds.hasUpper(v)) {
                        (clippedValueSets ?: LinkedHashMap<Int, IntDomain>().also { clippedValueSets = it })[v] =
                            nextDom
                    } else {
                        val extras = extraHoleFactors ?: ArrayList<Factor>().also { extraHoleFactors = it }
                        var cur = nextDom.min + 1L
                        val limit = nextDom.max
                        while (cur < limit) {
                            if (cur !in nextDom && (prevDom == null || cur in prevDom)) {
                                extras.add(
                                    com.eignex.klause.factor.arithmetic.Linear(
                                        longArrayOf(1L),
                                        intArrayOf(v),
                                        com.eignex.klause.ir.LinearOp.NE,
                                        cur,
                                    ),
                                )
                            }
                            cur++
                        }
                    }
                }
            }
        }
        var bounds = tightening?.build()
        val clips = when {
            extraClippedValueSets.isEmpty() -> clippedValueSets ?: emptyMap()
            clippedValueSets == null -> extraClippedValueSets
            else -> LinkedHashMap<Int, IntDomain>(clippedValueSets).apply { putAll(extraClippedValueSets) }
        }
        if (preserveClippedBounds && bounds == null &&
            (fDelta.droppedIndices.isNotEmpty() || fDelta.addedFactors.isNotEmpty())
        ) {
            bounds = problem.intBounds
        }

        val changedReals = m.changeLog.drainRealCols(tempCursor)
        var realLo: DoubleArray? = null
        var realHi: DoubleArray? = null
        if (changedReals.isNotEmpty()) {
            val candLo = m.columns.copyRealLower()
            val candHi = m.columns.copyRealUpper()
            var anyLo = false
            var anyHi = false
            for (r in changedReals) {
                if (candLo[r] != problem.realLower[r]) anyLo = true
                if (candHi[r] != problem.realUpper[r]) anyHi = true
            }
            if (anyLo) realLo = candLo
            if (anyHi) realHi = candHi
        }

        val rebuild = m.rebuildsSince(snap.rebuildCountBefore)
        val nextObj = if (m.objective !== snap.objectiveBefore) m.objective else null
        val addedFactors = if (extraHoleFactors == null) {
            fDelta.addedFactors
        } else {
            mappingValid = false
            fDelta.addedFactors + extraHoleFactors
        }
        if (bounds == null && clips.isEmpty() && realLo == null && realHi == null &&
            extraHoleFactors == null && rebuild.isEmpty && nextObj == null && fDelta.isNoOp(problem.factors)
        ) {
            rebindNoOpMapping(problem.factors, fDelta)
            return SourceDelta()
        }
        commitFactorMapping(fDelta.droppedIndices, fDelta.addedSlots)
        return SourceDelta(
            droppedIndices = fDelta.droppedIndices,
            addedFactors = addedFactors,
            bounds = bounds,
            rebuild = rebuild,
            clippedValueSets = clips,
            realLower = realLo,
            realUpper = realHi,
        ).also {
            it.objective = nextObj
        }
    }

    private fun extractFiniteDelta(
        problem: BakedProblem,
        m: PresolveMatrix,
        snap: LogSnapshot,
        extraReconstruct: ((Sample) -> Sample)? = null,
    ): PassDelta {
        val fDelta = extractFactorDelta(problem, m, snap)
        val tempCursor = MatrixChangeCursor(
            slotPos = snap.slotLogBefore,
            boolColPos = snap.boolLogBefore,
            intColPos = snap.intLogBefore,
            realColPos = snap.realLogBefore,
        )
        val changedInts = m.changeLog.drainIntCols(tempCursor)
        var domains: Array<IntDomain>? = null
        val curDomains = problem.rootIntDomainsInPlace
        for (v in changedInts) {
            val next = m.columns.closedIntDomainOrNull(v) ?: continue
            val prev = curDomains[v]
            if (next.min != prev.min || next.max != prev.max || next.holeCount != prev.holeCount ||
                (next.holeCount > 0L && next != prev)
            ) {
                (domains ?: curDomains.copyOf().also { domains = it })[v] = next
            }
        }

        val changedReals = m.changeLog.drainRealCols(tempCursor)
        var realLo: DoubleArray? = null
        var realHi: DoubleArray? = null
        if (changedReals.isNotEmpty()) {
            val candLo = m.columns.copyRealLower()
            val candHi = m.columns.copyRealUpper()
            var anyLo = false
            var anyHi = false
            for (r in changedReals) {
                if (candLo[r] != problem.realLower[r]) anyLo = true
                if (candHi[r] != problem.realUpper[r]) anyHi = true
            }
            if (anyLo) realLo = candLo
            if (anyHi) realHi = candHi
        }

        val rebuild = m.rebuildsSince(snap.rebuildCountBefore)
        val nextObj = if (m.objective !== snap.objectiveBefore) m.objective else null
        val reconstruct = extraReconstruct ?: rebuild.asSampleLift()
        if (domains == null && realLo == null && realHi == null &&
            rebuild.isEmpty && reconstruct == null && nextObj == null && fDelta.isNoOp(problem.factors)
        ) {
            rebindNoOpMapping(problem.factors, fDelta)
            return PassDelta()
        }
        commitFactorMapping(fDelta.droppedIndices, fDelta.addedSlots)
        return PassDelta(
            droppedIndices = fDelta.droppedIndices,
            addedFactors = fDelta.addedFactors,
            domains = domains,
            reconstruct = reconstruct,
        ).also {
            it.rebuild = rebuild
            it.objective = nextObj
            it.realLower = realLo
            it.realUpper = realHi
        }
    }

    private fun commitFactorMapping(droppedIndices: IntArray, addedSlots: IntArrayList) {
        if (!mappingValid) return
        val dropped = if (droppedIndices.isEmpty()) {
            null
        } else {
            IntHashSet(droppedIndices.size).apply {
                for (idx in droppedIndices) add(idx)
            }
        }
        for (idx in droppedIndices) {
            val slot = factorIndexToSlot[idx]
            if (slot >= 0 && slot < slotToFactorIndex.size) slotToFactorIndex[slot] = -1
        }
        val next = IntArrayList(factorIndexToSlot.size - droppedIndices.size + addedSlots.size)
        for (i in 0 until factorIndexToSlot.size) {
            if (dropped == null || i !in dropped) {
                val slot = factorIndexToSlot[i]
                if (slot >= 0 && slot < slotToFactorIndex.size) slotToFactorIndex[slot] = next.size
                next.add(slot)
            }
        }
        for (k in 0 until addedSlots.size) {
            val slot = addedSlots[k]
            if (slot >= 0) {
                while (slotToFactorIndex.size <= slot) slotToFactorIndex.add(-1)
                slotToFactorIndex[slot] = next.size
            }
            next.add(slot)
        }
        factorIndexToSlot = next
    }

    // Rebinds factor indices in place when a no-op delta replaced slots with structurally identical factors,
    // so factorIndexToSlot never retains a tombstoned slot ID while Problem.factors stays untouched.
    private fun rebindNoOpMapping(originalFactors: Array<Factor>, delta: FactorDelta) {
        if (!mappingValid || delta.droppedIndices.isEmpty()) return
        val byKey = HashMap<StructuralKey, IntArrayList>(delta.droppedIndices.size)
        for (idx in delta.droppedIndices) {
            val oldSlot = factorIndexToSlot[idx]
            if (oldSlot >= 0 && oldSlot < slotToFactorIndex.size) slotToFactorIndex[oldSlot] = -1
            byKey.getOrPut(originalFactors[idx].structuralKey()) { IntArrayList(1) }.add(idx)
        }
        for (k in delta.addedFactors.indices) {
            val list = byKey[delta.addedFactors[k].structuralKey()]
            if (list == null || list.isEmpty()) {
                mappingValid = false
                return
            }
            val origIdx = list[list.size - 1]
            list.truncateTo(list.size - 1)
            val newSlot = delta.addedSlots[k]
            if (newSlot < 0) {
                mappingValid = false
                return
            }
            while (slotToFactorIndex.size <= newSlot) slotToFactorIndex.add(-1)
            factorIndexToSlot[origIdx] = newSlot
            slotToFactorIndex[newSlot] = origIdx
        }
    }
}
