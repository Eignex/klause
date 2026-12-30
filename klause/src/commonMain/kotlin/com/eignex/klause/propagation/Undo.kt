package com.eignex.klause.propagation

import com.eignex.util.collections.MutableIntObjectMap

internal fun PropagationState.logBoolPin(v: Int) {
    booleanReasons.recordPosition(v, undo.size)
    val entries = undo.boolEntries
    if (entries != null) return entries.add(v)
    undo.addTagged(0, v)
    if (problem.numIntVars == 0) return
    undo.level.add(0)
    undo.minLvl.add(0)
    undo.maxLvl.add(0)
    undo.minReason.add(0)
    undo.maxReason.add(0)
    undo.carved.add(0L)
    undo.domain.add(null)
    undo.minAnt.add(null)
    undo.maxAnt.add(null)
    undo.holeHistLen.add(0)
    undo.narrowingHistLen.add(0)
}

// Must be called before the mutation.
internal fun PropagationState.logIntChange(v: Int) {
    boundHistory.recordMove(v, undo.size, intDomains[v])
    undo.addTagged(1, v)
    undo.level.add(intLevel[v])
    undo.minLvl.add(intMinLevel[v])
    undo.maxLvl.add(intMaxLevel[v])
    undo.minReason.add(intMinReason[v])
    undo.maxReason.add(intMaxReason[v])
    undo.carved.add(0L)
    undo.domain.add(intDomains[v])
    undo.minAnt.add(intMinAntecedents[v])
    undo.maxAnt.add(intMaxAntecedents[v])
    undo.holeHistLen.add(boundHistory.holeCount(v))
    undo.narrowingHistLen.add(boundHistory.narrowingFactorCount(v))
}

// Replay re-inserts the carved value: restoring a retained domain snapshot would cost O(holes) per carve and make
// deep searches on wide hole-list domains quadratic in retained heap. `UndoLog.maxReason` carries the prior
// hole-history length.
internal fun PropagationState.logIntCarve(v: Int, value: Long) {
    undo.addTagged(2, v)
    undo.level.add(intLevel[v])
    undo.minLvl.add(intMinLevel[v])
    undo.maxLvl.add(intMaxLevel[v])
    undo.minReason.add(0)
    undo.maxReason.add(boundHistory.holeCount(v))
    undo.carved.add(value)
    undo.domain.add(null)
    undo.minAnt.add(null)
    undo.maxAnt.add(null)
    undo.holeHistLen.add(0)
    undo.narrowingHistLen.add(boundHistory.narrowingFactorCount(v))
}

internal fun PropagationState.undoVarAt(i: Int): Int = undo.variableAt(i)

internal fun PropagationState.undoIsBoolAt(i: Int): Boolean = undo.tagAt(i) == 0

internal fun PropagationState.mark(): PropagationState.LevelMark = captureMark {}

internal fun PropagationState.prepareMark(): Iterator<PropagationState.LevelMark?> = sequence {
    var visits = 0
    yield(captureMark { if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null) })
}.iterator()

// The payload map is allocated only when a snapshottable payload exists, so the common case never allocates.
private inline fun PropagationState.captureMark(visit: () -> Unit): PropagationState.LevelMark {
    @Suppress("DoubleMutabilityForCollection") // lazily allocated when a snapshot is taken
    var payloads: MutableIntObjectMap<PropagationState.SnapshottablePayload>? = null
    // Only the tracked snapshottable slots need copying — no per-pin scan of every factor.
    snapshottableIndices.forEach { i ->
        visit()
        val p = refPayloadStore[i]
        if (p is PropagationState.SnapshottablePayload) {
            val m = payloads ?: MutableIntObjectMap<PropagationState.SnapshottablePayload>().also {
                payloads = it
            }
            m.put(i, p.snapshotCopy())
        }
    }
    return PropagationState.LevelMark(
        undoSize = undo.size,
        ltdvSize = levelToDecisionVar.size,
        pinOrderSize = boolPinOrder.size,
        snapshottablePayloads = payloads ?: emptyPayloads,
        revSize = undo.revTrail.size,
        atomUndoSize = atoms.undoAtomId.size,
    )
}

// Replays in reverse so a var narrowed several times since the mark lands on its mark-time value. Transient
// bookkeeping is cleared: callers mark and undo only between propagation cycles, when it is idle.
internal fun PropagationState.undoTo(mark: PropagationState.LevelMark) {
    pendingFiniteMutation = null
    replayVarUndo(mark.undoSize, mayRetractRoot = mark.ltdvSize == 0)
    undo.truncateTo(mark.undoSize)
    restoreReversibleCells(mark.revSize)
    boolPinOrder.truncateTo(mark.pinOrderSize)
    levelToDecisionVar.truncateTo(mark.ltdvSize)
    // The native-SAT BCP cursor must not point past the truncated trail; the surviving prefix is
    // already propagated, so resume from its end. Any stashed conflict reason belonged to the
    // rewound state.
    nativeConflictReason = null
    nativeConflictClause = -1
    generalConflictClause = -1
    nativeCutoffConflict = false
    nativeConflictPbRow = -1
    nativeEngine?.let {
        it.onRetraction()
        it.bcpHead = boolPinOrder.size
    }
    attachedParities?.let { parities ->
        val pinSize = boolPinOrder.size
        for (i in parities.indices) parities[i].onTrailTruncated(pinSize)
    }
    rewindMixedBaseClauses()
    generalLearnedClauses?.onRetraction(boolPinOrder.size, levelToDecisionVar.size, mayRetractRoot = mark.ltdvSize == 0)
    basePbRows?.onRetraction(boolPinOrder.size)
    generalPbRows?.onRetraction(boolPinOrder.size, levelToDecisionVar.size)
    // Copied again so a later undo to the same mark returns to the same logical state.
    mark.snapshottablePayloads.forEach { fid, payload ->
        refPayloadStore[fid] = payload.snapshotCopy()
    }
    restoreAtomTruths(mark.atomUndoSize)
    atoms.dirtyFactors.clear()
    dirtyBools.clear()
    dirtyInts.clear()
    failureReason = null
    conflictLevels = null
    conflictSeedFactors.clear()
    currentLevel = 0
    currentFactor = -1
}

internal fun interface VariableUndoListener {
    fun onVariable(encoded: Int)
}

// The replay passes of `undoTo` are separate functions: each is a loop over its own log, and one body holding
// them all is compiled again on-stack for each loop a long backjump enters.
private fun PropagationState.replayVarUndo(undoSize: Int, mayRetractRoot: Boolean) {
    // Pickers re-insert unassigned variables into their order heap (bool id `v`, int id `numBoolVars + v`).
    // Captured once so the no-listener case stays a single null check.
    val unassigned = primitiveUnassignListener
    val retracting = retractingListener
    val parities = attachedParities
    val native = nativeEngine
    val entries = undo.boolEntries
    if (native != null && entries != null &&
        assignments.denseTruth != null && booleanReasons.denseLevels != null && booleanReasons.denseFactors != null &&
        parities == null && retracting == null
    ) {
        replayPureBoolNativeUndo(entries, undoSize, mayRetractRoot, native, unassigned)
        return
    }
    val pins = assignments
    val reasons = booleanReasons
    val history = boundHistory
    val numBool = problem.numBoolVars
    val phaseSink = flatBoolPhaseSink
    var pendingCarves: PendingCarveBatch? = null
    var i = undo.size - 1
    try {
        while (i >= undoSize) {
            when (undo.tagAt(i)) {
                0 -> { // bool pin — prior state is always unassigned
                    val v = undo.variableAt(i)
                    if (phaseSink != null && pins.assignedAt(v)) {
                        phaseSink[v] = if (pins.valueAt(v)) 2 else 1
                    }
                    retracting?.onVariable(v)
                    if (parities != null) {
                        for (p in parities.indices) parities[p].onBoolUnassigned(v)
                    }
                    val reason = reasons.factorAt(v)
                    if (mayRetractRoot && reasons.levelAt(v) == 0) {
                        native?.onRootPinRetracted(reason)
                        generalLearnedClauses?.onRootPinRetracted(reason)
                    }
                    if (reason >= baseFactorCount || reason < -1) {
                        recheckRetractedLearning(reason)
                        noteLearnedBoolReason(reason, -1)
                    }
                    pins.clear(v)
                    reasons.clear(v)
                    unassigned?.onVariable(v)
                }

                1 -> replayIntChangeUndo(i, numBool, history, retracting, unassigned, pendingCarves)

                2 -> {
                    val batch = pendingCarves ?: undo.carveBatch().also { pendingCarves = it }
                    replayIntCarveUndo(i, numBool, history, retracting, unassigned, batch)
                }

                else -> error("unknown undo tag")
            }
            i--
        }
        pendingCarves?.flush(intDomains)
    } finally {
        pendingCarves?.clear()
    }
}

private fun PropagationState.replayPureBoolNativeUndo(
    entries: BooleanUndoEntries,
    undoSize: Int,
    mayRetractRoot: Boolean,
    native: NativeSatState,
    unassigned: VariableUndoListener?,
) {
    val truth = checkNotNull(assignments.denseTruth)
    val levels = checkNotNull(booleanReasons.denseLevels)
    val factors = checkNotNull(booleanReasons.denseFactors)
    val binAnts = booleanReasons.denseBinaryAntecedents
    val phaseSink = flatBoolPhaseSink
    val baseCount = baseFactorCount
    val reasons = booleanReasons
    val clearPremises = reasons.hasPremises
    val clearPositions = reasons.tracksPositions
    var cleared = 0
    entries.forEachReversedFrom(undoSize) { v ->
        val saved = truth[v]
        if (saved != 0.toByte()) {
            if (phaseSink != null) phaseSink[v] = saved
            truth[v] = 0
            cleared++
        }
        val reason = factors[v]
        if (mayRetractRoot && levels[v] == 0) native.onRootPinRetracted(reason)
        if (reason >= baseCount || reason < -1) {
            recheckRetractedLearning(reason)
            noteLearnedBoolReason(reason, -1)
        }
        levels[v] = -1
        factors[v] = -1
        binAnts?.set(v, -1)
        if (clearPremises) reasons.clearPremiseAt(v)
        if (clearPositions) reasons.clearPositionAt(v)
        unassigned?.onVariable(v)
    }
    if (cleared > 0) assignments.decrementAssignedCount(cleared)
}

private fun PropagationState.replayIntChangeUndo(
    i: Int,
    numBool: Int,
    history: BoundHistory,
    retracting: VariableUndoListener?,
    unassigned: VariableUndoListener?,
    pendingCarves: PendingCarveBatch?,
) {
    val v = undo.variableAt(i)
    retracting?.onVariable(numBool + v)
    recheckRetractedLearning(intMinReason[v])
    recheckRetractedLearning(intMaxReason[v])
    history.popMove(v)
    unassigned?.onVariable(numBool + v)
    // This snapshot predates any later interior carves buffered for `v`, so discard them.
    pendingCarves?.discard(v)
    intDomains[v] = requireNotNull(undo.domain[i])
    intLevel[v] = undo.level[i]
    intMinLevel[v] = undo.minLvl[i]
    intMaxLevel[v] = undo.maxLvl[i]
    intMinReason[v] = undo.minReason[i]
    intMaxReason[v] = undo.maxReason[i]
    intMinAntecedents[v] = undo.minAnt[i]
    intMaxAntecedents[v] = undo.maxAnt[i]
    // Truncate the interior-hole carve history back to its pre-mutation length so
    // the (value, level, reason) records stay aligned with the restored domain.
    history.truncateHoles(v, undo.holeHistLen[i])
    history.truncateNarrowingFactors(v, undo.narrowingHistLen[i])
}

private fun PropagationState.replayIntCarveUndo(
    i: Int,
    numBool: Int,
    history: BoundHistory,
    retracting: VariableUndoListener?,
    unassigned: VariableUndoListener?,
    pendingCarves: PendingCarveBatch,
) {
    val v = undo.variableAt(i)
    retracting?.onVariable(numBool + v)
    unassigned?.onVariable(numBool + v)
    pendingCarves.add(v, undo.carved[i])
    intLevel[v] = undo.level[i]
    intMinLevel[v] = undo.minLvl[i]
    intMaxLevel[v] = undo.maxLvl[i]
    history.truncateHoles(v, undo.maxReason[i])
    history.truncateNarrowingFactors(v, undo.narrowingHistLen[i])
}

private fun PropagationState.restoreReversibleCells(revSize: Int) {
    // Disjoint from the bool/int cells, so the replay order between the groups is immaterial.
    val revTrail = undo.revTrail
    var r = revTrail.size - 1
    while (r >= revSize) {
        revTrail[r].restore()
        r--
    }
    while (revTrail.size > revSize) revTrail.removeAt(revTrail.size - 1)
}

private fun PropagationState.restoreAtomTruths(atomUndoSize: Int) {
    // The atoms' own assignment trail: an atom literal forced directly by a clause is undone here even when its
    // bound never moved.
    var a = atoms.undoAtomId.size - 1
    while (a >= atomUndoSize) {
        val id = atoms.undoAtomId[a]
        atoms.truth[id] = atoms.undoTruth[a]
        atoms.lvl[id] = atoms.undoLvl[a]
        atoms.ant[id] = atoms.undoAnt[a]
        a--
    }
    atoms.undoAtomId.truncateTo(atomUndoSize)
    atoms.undoTruth.truncateTo(atomUndoSize)
    atoms.undoLvl.truncateTo(atomUndoSize)
    while (atoms.undoAnt.size > atomUndoSize) atoms.undoAnt.removeAt(atoms.undoAnt.size - 1)
}
