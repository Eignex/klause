package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.presolve.structural.RedundantConstraints
import com.eignex.klause.presolve.structural.SubsetDomination
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// Bridges PresolveMatrix, MatrixRowSweep and MatrixParallelRows into the current Presolver round hosts
// (source, finite fresh, and finite incremental) so matrix-backed passes share one persistent session
// matrix across rounds without reloading or rematerializing unchanged factors. Pure-clausal models
// stay on a lightweight clause-only duplicate fast path and allocate no PresolveMatrix.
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

    // Bidirectional mapping between current Problem.factors indices and PresolveMatrix slots.
    private var factorIndexToSlot = IntArrayList(0)
    private var slotToFactorIndex = IntArrayList(0)
    private var mappingValid = false

    // Tracks Boolean columns already emitted as unit Clauses by matrix passes in this session.
    private var emittedBoolPins: Bits? = null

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
        factorIndexToSlot.clear()
        slotToFactorIndex.clear()
        mappingValid = false
        emittedBoolPins = null
        lastPureClausalFactors = null
        clauseDedupCleanFactors = null
    }

    private fun ensureLoaded(problem: Problem, control: ExecutionControl): PresolveMatrix? {
        matrix?.let { if (mappingValid) return it }
        invalidate()
        val loaded = if (isFinite && problem is BakedProblem) {
            PresolveMatrixCodec.loadFinite(problem, control = control, foldSingleVar = false)
        } else {
            PresolveMatrixCodec.load(problem, control = control, foldSingleVar = false)
        } ?: return null
        matrix = loaded
        val n = problem.factors.size
        factorIndexToSlot = IntArrayList(n)
        slotToFactorIndex = IntArrayList(loaded.slotCount)
        for (s in 0 until loaded.slotCount) slotToFactorIndex.add(-1)
        // With foldSingleVar = false, factor i lands at slot i.
        check(loaded.slotCount == n) { "expected 1-to-1 slot load without folding" }
        for (i in 0 until n) {
            factorIndexToSlot.add(i)
            slotToFactorIndex[i] = i
        }
        mappingValid = true
        emittedBoolPins = Bits(loaded.numBoolVars).apply {
            for (b in 0 until loaded.numBoolVars) {
                if (loaded.columns.isBoolPinned(b)) set(b)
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
        // A domain widen (duplicate-column aggregation) invalidates monotone column state.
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
                    emitted?.set(b)
                }
            }
        }
    }

    // --- Pass runners ---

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
        val m = ensureLoaded(problem, control) ?: return PassDelta()
        syncFiniteRootDomains(problem, control)
        val synced = matrix ?: ensureLoaded(problem, control) ?: return PassDelta()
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
        val m = ensureLoaded(problem, control) ?: return PassDelta()
        syncFiniteRootDomains(problem, control)
        val synced = matrix ?: ensureLoaded(problem, control) ?: return PassDelta()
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

    fun runSubsumeSource(problem: Problem, control: ExecutionControl): SourceDelta {
        if (isPureClausal(problem)) {
            return runPureClausalSubsume(problem, control).asSourceDelta()
        }
        val m = ensureLoaded(problem, control) ?: return SourceDelta()
        return runSubsumeOnMatrix(problem, ColumnRanges.of(problem.intBounds), m, control).asSourceDelta()
    }

    fun runSubsumeFinite(problem: BakedProblem, control: ExecutionControl): PassDelta {
        if (isPureClausal(problem)) {
            return runPureClausalSubsume(problem, control)
        }
        val m = ensureLoaded(problem, control) ?: return PassDelta()
        syncFiniteRootDomains(problem, control)
        val synced = matrix ?: ensureLoaded(problem, control) ?: return PassDelta()
        return runSubsumeOnMatrix(problem, ColumnRanges.of(problem.rootIntDomainsInPlace), synced, control)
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

    private fun runSubsumeOnMatrix(
        problem: Problem,
        ranges: ColumnRanges,
        m: PresolveMatrix,
        control: ExecutionControl,
    ): PassDelta {
        val snap = snapshotMatrixLogs(m)
        val result = parallelRows.reconcile(m, control)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (result.interrupted) return PassDelta()

        val p12 = if (result.changed) extractFactorDelta(problem, m, snap) else FactorDelta.EMPTY
        val droppedSet = if (p12.droppedIndices.isEmpty()) {
            null
        } else {
            IntHashSet(p12.droppedIndices.size).apply {
                for (i in p12.droppedIndices) add(i)
            }
        }
        val factors = problem.factors
        val survivors = ArrayList<Factor>(factors.size - p12.droppedIndices.size + p12.addedFactors.size)
        val survivorOrigIdx = IntArrayList(factors.size - p12.droppedIndices.size + p12.addedFactors.size)
        for (i in factors.indices) {
            if (droppedSet == null || i !in droppedSet) {
                survivors.add(factors[i])
                survivorOrigIdx.add(i)
            }
        }
        for (f in p12.addedFactors) {
            survivors.add(f)
            survivorOrigIdx.add(-1)
        }

        val afterPhases3to5 = RedundantConstraints.applyPhases3To5(problem, ranges, survivors, control, subsets)
        if (afterPhases3to5.size == survivors.size) {
            if (p12.isNoOp(factors)) return PassDelta()
            commitFactorMapping(p12.droppedIndices, p12.addedSlots)
            return PassDelta(droppedIndices = p12.droppedIndices, addedFactors = p12.addedFactors)
        }

        // Map drops from phases 3-5 back onto original factor indices and addedFactors, tombstoning them in matrix.
        val allDropped = IntArrayList(p12.droppedIndices.size + (survivors.size - afterPhases3to5.size))
        for (i in p12.droppedIndices) allDropped.add(i)
        val keptAdded = ArrayList<Factor>(p12.addedFactors.size)
        val keptAddedSlots = IntArrayList(p12.addedSlots.size)
        var p = 0
        val origSurvivorsCount = factors.size - p12.droppedIndices.size
        for (k in survivors.indices) {
            val f = survivors[k]
            val kept = p < afterPhases3to5.size && afterPhases3to5[p] === f
            if (kept) {
                p++
                if (k >= origSurvivorsCount) {
                    val addIdx = k - origSurvivorsCount
                    keptAdded.add(f)
                    keptAddedSlots.add(p12.addedSlots[addIdx])
                }
            } else if (k < origSurvivorsCount) {
                val origIdx = survivorOrigIdx[k]
                allDropped.add(origIdx)
                val slot = factorIndexToSlot[origIdx]
                if (slot >= 0) {
                    m.tombstone(slot, control)
                    slotToFactorIndex[slot] = -1
                }
            } else {
                val addIdx = k - origSurvivorsCount
                val slot = p12.addedSlots[addIdx]
                if (slot >= 0) {
                    m.tombstone(slot, control)
                    if (slot < slotToFactorIndex.size) slotToFactorIndex[slot] = -1
                }
            }
        }
        val droppedArr = allDropped.toIntArray()
        droppedArr.sort()
        commitFactorMapping(droppedArr, keptAddedSlots)
        return PassDelta(droppedIndices = droppedArr, addedFactors = keptAdded)
    }

    // --- Matrix delta extraction ---

    private class LogSnapshot(
        val slotCountBefore: Int,
        val slotLogBefore: Int,
        val boolLogBefore: Int,
        val intLogBefore: Int,
        val realLogBefore: Int,
    )

    private fun snapshotMatrixLogs(m: PresolveMatrix): LogSnapshot = LogSnapshot(
        slotCountBefore = m.slotCount,
        slotLogBefore = m.changeLog.slotLogSize,
        boolLogBefore = m.changeLog.boolColLogSize,
        intLogBefore = m.changeLog.intColLogSize,
        realLogBefore = m.changeLog.realColLogSize,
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

        companion object {
            val EMPTY = FactorDelta(IntArray(0), emptyList(), IntArrayList(0))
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
                        added.add(f)
                        addedSlots.add(if (emitted.size == 1) slot else -1)
                    }
                    if (emitted.size != 1) mappingValid = false
                }
            } else if (m.isLive(slot)) {
                val emitted = materializeSlot(m, slot)
                for (f in emitted) {
                    added.add(f)
                    addedSlots.add(if (emitted.size == 1) slot else -1)
                }
                if (emitted.size != 1) mappingValid = false
            }
        }

        val emittedPins = emittedBoolPins ?: Bits(m.numBoolVars).also { emittedBoolPins = it }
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

    private fun extractSourceDelta(problem: Problem, m: PresolveMatrix, snap: LogSnapshot): SourceDelta {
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
        val bounds = tightening?.build()
        val clips = clippedValueSets ?: emptyMap()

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

        val addedFactors = if (extraHoleFactors == null) {
            fDelta.addedFactors
        } else {
            mappingValid = false
            fDelta.addedFactors + extraHoleFactors
        }
        if (bounds == null && clips.isEmpty() && realLo == null && realHi == null &&
            extraHoleFactors == null && fDelta.isNoOp(problem.factors)
        ) {
            return SourceDelta()
        }
        commitFactorMapping(fDelta.droppedIndices, fDelta.addedSlots)
        return SourceDelta(
            droppedIndices = fDelta.droppedIndices,
            addedFactors = addedFactors,
            bounds = bounds,
            clippedValueSets = clips,
            realLower = realLo,
            realUpper = realHi,
        )
    }

    private fun extractFiniteDelta(problem: BakedProblem, m: PresolveMatrix, snap: LogSnapshot): PassDelta {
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
            if (next.min > prev.min || next.max < prev.max || next.holeCount > prev.holeCount) {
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

        if (domains == null && realLo == null && realHi == null && fDelta.isNoOp(problem.factors)) {
            return PassDelta()
        }
        commitFactorMapping(fDelta.droppedIndices, fDelta.addedSlots)
        return PassDelta(
            droppedIndices = fDelta.droppedIndices,
            addedFactors = fDelta.addedFactors,
            domains = domains,
        ).also {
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
}
