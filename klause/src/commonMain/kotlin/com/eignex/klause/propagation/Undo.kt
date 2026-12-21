package com.eignex.klause.propagation

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap

internal fun PropagationState.logBoolPin(v: Int) {
    booleanReasons.recordPosition(v, undo.size)
    undo.add(0, v)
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
}

// Must be called before the mutation.
internal fun PropagationState.logIntChange(v: Int) {
    (boundMoves[v] ?: IntArrayList(initialCapacity = 4).also { boundMoves[v] = it }).add(undo.size)
    val prior = intDomains[v]
    (boundMovePriorMin[v] ?: LongArrayList(initialCapacity = 4).also { boundMovePriorMin[v] = it }).add(prior.min)
    (boundMovePriorMax[v] ?: LongArrayList(initialCapacity = 4).also { boundMovePriorMax[v] = it }).add(prior.max)
    undo.add(1, v)
    undo.level.add(intLevel[v])
    undo.minLvl.add(intMinLevel[v])
    undo.maxLvl.add(intMaxLevel[v])
    undo.minReason.add(intMinReason[v])
    undo.maxReason.add(intMaxReason[v])
    undo.carved.add(0L)
    undo.domain.add(intDomains[v])
    undo.minAnt.add(intMinAntecedents[v])
    undo.maxAnt.add(intMaxAntecedents[v])
    undo.holeHistLen.add(holeHistVal[v]?.size ?: 0)
}

// Replay re-inserts the carved value: restoring a retained domain snapshot would cost O(holes) per carve and make
// deep searches on wide hole-list domains quadratic in retained heap. `UndoLog.maxReason` carries the prior
// hole-history length.
internal fun PropagationState.logIntCarve(v: Int, value: Long) {
    undo.add(2, v)
    undo.level.add(intLevel[v])
    undo.minLvl.add(intMinLevel[v])
    undo.maxLvl.add(intMaxLevel[v])
    undo.minReason.add(0)
    undo.maxReason.add(holeHistVal[v]?.size ?: 0)
    undo.carved.add(value)
    undo.domain.add(null)
    undo.minAnt.add(null)
    undo.maxAnt.add(null)
    undo.holeHistLen.add(0)
}

internal fun PropagationState.undoVarAt(i: Int): Int = undo.variableAt(i)

internal fun PropagationState.undoIsBoolAt(i: Int): Boolean = undo.tagAt(i) == 0

// The payload map is allocated only when a snapshottable payload exists, so the common case never allocates.
internal fun PropagationState.mark(): PropagationState.LevelMark {
    @Suppress("DoubleMutabilityForCollection") // lazily allocated when a snapshot is taken
    var payloads: MutableIntObjectMap<PropagationState.SnapshottablePayload>? = null
    // Only the tracked snapshottable slots need copying — no per-pin scan of every factor.
    snapshottableIndices.forEach { i ->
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

internal fun PropagationState.prepareMark(): Iterator<PropagationState.LevelMark?> = sequence {
    var visits = 0

    @Suppress("DoubleMutabilityForCollection") // lazily allocated when a snapshot is taken
    var payloads: MutableIntObjectMap<PropagationState.SnapshottablePayload>? = null
    // Only the tracked snapshottable slots need copying — no per-pin scan of every factor.
    snapshottableIndices.forEach { i ->
        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
        val p = refPayloadStore[i]
        if (p is PropagationState.SnapshottablePayload) {
            val m = payloads ?: MutableIntObjectMap<PropagationState.SnapshottablePayload>().also {
                payloads = it
            }
            m.put(i, p.snapshotCopy())
        }
    }
    yield(PropagationState.LevelMark(
        undoSize = undo.size,
        ltdvSize = levelToDecisionVar.size,
        pinOrderSize = boolPinOrder.size,
        snapshottablePayloads = payloads ?: emptyPayloads,
        revSize = undo.revTrail.size,
        atomUndoSize = atoms.undoAtomId.size,
    ))
}.iterator()

// Replays in reverse so a var narrowed several times since the mark lands on its mark-time value. Transient
// bookkeeping is cleared: callers mark and undo only between propagation cycles, when it is idle.
internal fun PropagationState.undoTo(mark: PropagationState.LevelMark) {
    pendingFiniteMutation = null
    replayVarUndo(mark.undoSize)
    undo.truncateTo(mark.undoSize)
    restoreReversibleCells(mark.revSize)
    boolPinOrder.truncateTo(mark.pinOrderSize)
    levelToDecisionVar.truncateTo(mark.ltdvSize)
    // The native-SAT BCP cursor must not point past the truncated trail; the surviving prefix is
    // already propagated, so resume from its end. Any stashed conflict reason belonged to the
    // rewound state.
    learned.unitsPending = learned.units.size > 0
    nativeConflictReason = null
    nativeEngine?.let {
        it.onRetraction()
        it.bcpHead = boolPinOrder.size
    }
    attachedParities?.let { parities ->
        val pinSize = boolPinOrder.size
        for (i in parities.indices) parities[i].onTrailTruncated(pinSize)
    }
    rewindMixedBaseClauses()
    // Copied again so a later undo to the same mark returns to the same logical state.
    mark.snapshottablePayloads.forEach { fid, payload ->
        refPayloadStore[fid] = payload.snapshotCopy()
    }
    restoreAtomTruths(mark.atomUndoSize)
    atoms.dirtyFactors.clear()
    dirtyBools.clear()
    dirtyInts.clear()
    clearPropagatorFailures()
    conflictLevels = null
    conflictSeedFactors.clear()
    lastDecisionConflictVar = -1
    currentLevel = 0
    currentFactor = -1
}

// The replay passes of `undoTo` are separate functions: each is a loop over its own log, and one body holding
// them all is compiled again on-stack for each loop a long backjump enters.
private fun PropagationState.replayVarUndo(undoSize: Int) {
    // Pickers re-insert unassigned variables into their order heap (bool id `v`, int id `numBoolVars + v`).
    // Captured once so the no-listener case stays a single null check.
    val unassigned = unassignListener
    val retracting = retractingListener
    val parities = attachedParities
    val pins = assignments
    val reasons = booleanReasons
    val numBool = problem.numBoolVars
    var i = undo.size - 1
    while (i >= undoSize) {
        when (val tag = undo.tagAt(i)) {
            0 -> { // bool pin — prior state is always unassigned
                val v = undo.variableAt(i)
                retracting?.invoke(v)
                if (parities != null) {
                    for (p in parities.indices) parities[p].onBoolUnassigned(v)
                }
                val reason = reasons.factorAt(v)
                recheckRetractedLearning(reason)
                noteLearnedBoolReason(reason, -1)
                pins.clear(v)
                reasons.clear(v)
                unassigned?.invoke(v)
            }

            1, 2 -> replayIntVarUndo(i, tag, numBool, retracting, unassigned)

            else -> error("unknown undo tag")
        }
        i--
    }
}

private fun PropagationState.replayIntVarUndo(
    i: Int,
    tag: Int,
    numBool: Int,
    retracting: ((Int) -> Unit)?,
    unassigned: ((Int) -> Unit)?,
) {
    when (tag) {
        1 -> { // int change — restore the full recorded prior int-var state
            val v = undo.variableAt(i)
            retracting?.invoke(numBool + v)
            recheckRetractedLearning(intMinReason[v])
            recheckRetractedLearning(intMaxReason[v])
            boundMoves[v]?.let { it.truncateTo(it.size - 1) }
            boundMovePriorMin[v]?.let { it.truncateTo(it.size - 1) }
            boundMovePriorMax[v]?.let { it.truncateTo(it.size - 1) }
            unassigned?.invoke(numBool + v)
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
            truncateHoleHistory(v, undo.holeHistLen[i])
        }

        2 -> { // interior carve — re-insert the carved value
            val v = undo.variableAt(i)
            retracting?.invoke(numBool + v)
            unassigned?.invoke(numBool + v)
            intDomains[v] = intDomains[v].includeInteriorValue(undo.carved[i])
            intLevel[v] = undo.level[i]
            intMinLevel[v] = undo.minLvl[i]
            intMaxLevel[v] = undo.maxLvl[i]
            truncateHoleHistory(v, undo.maxReason[i])
        }

        else -> error("unknown undo tag")
    }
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
