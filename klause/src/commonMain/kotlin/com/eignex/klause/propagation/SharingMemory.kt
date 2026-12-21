package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.factor.bool.WatchedPseudoBooleanPropagator
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.storage.borrowBackingArray
import com.eignex.util.collections.storage.primitiveCapacityBytes

internal fun PropagationState.sharingMemory(sample: SharingMemoryObservation) {
    selectedRetirements.sharingMemory(sample)
    sample.owned(this, Long.SIZE_BYTES * 2L, true)
    val protected = protectedLearnedMemory(sample)
    nativeEngine?.sharingMemory(sample, protected) ?: learnedSharingMemory(sample, protected)
    val reasons = sample.seenIdentities<IntArray>()
    var reasonBytes = 0L
    var reasonSlots = 0L
    fun add(reason: IntArray?) {
        sample.step()
        reasonSlots++
        if (reason != null) {
            sample.owned(reason, reason.size.toLong() * Int.SIZE_BYTES, true)
            if (sample.retain(reasons, reason)) reasonBytes += reason.size.toLong() * Int.SIZE_BYTES
        }
    }
    forEachBoolAntecedent(sample::step, ::add)
    intMinAntecedents.forEach(::add)
    intMaxAntecedents.forEach(::add)
    atoms.ant.forEach(::add)
    atoms.undoAnt.forEach(::add)
    undo.minAnt.forEach(::add)
    undo.maxAnt.forEach(::add)
    sample.ownedReferences(holeHistAnt, holeHistAnt.size.toLong(), true)
    holeHistAnt.forEach {
        sample.step()
        if (it != null) {
            sample.ownedReferences(it, it.size.toLong(), true)
            it.forEach(::add)
        }
    }
    sample.ownedReferences(lazyReasonMemo, lazyReasonMemo.size.toLong() * 2L, true)
    lazyReasonMemo.forEach { (marker, reason) ->
        sample.step()
        add(marker)
        add(reason)
    }
    add(nativeConflictReason)
    add(atoms.pendingMoveAnt)
    sample.record(mapOf("reasonPayloadBytes" to reasonBytes, "reasonArrays" to reasons.size.toLong(),
        "reasonReferenceSlots" to reasonSlots))

    val atomColumns = listOf(atoms.intVar, atoms.truth, atoms.lvl, atoms.undoAtomId, atoms.undoTruth, atoms.undoLvl)
    val atomRuns = sample.seenIdentities<VarAtomIndex>()
    var atomBytes = atoms.threshold.primitiveCapacityBytes
    sample.owned(atoms.threshold, atoms.threshold.primitiveCapacityBytes, true)
    for (column in atomColumns) {
        sample.step()
        atomBytes += column.borrowBackingArray().size.toLong() * Int.SIZE_BYTES
        sample.owned(column.borrowBackingArray(), column.borrowBackingArray().size.toLong() * Int.SIZE_BYTES, true)
    }
    for (indexes in listOf(atoms.byIntVar, atoms.watchedByVar)) {
        for (index in indexes) {
            sample.step()
            if (index == null || !sample.retain(atomRuns, index)) continue
            for (run in listOf(index.ge, index.le, index.eq)) {
                sample.step()
                atomBytes += run.mainKeys.primitiveCapacityBytes + run.pendKeys.primitiveCapacityBytes +
                    (run.mainIds.borrowBackingArray().size.toLong() + run.pendIds.borrowBackingArray().size) *
                    Int.SIZE_BYTES
                sample.owned(run.mainKeys, run.mainKeys.primitiveCapacityBytes, true)
                sample.owned(run.pendKeys, run.pendKeys.primitiveCapacityBytes, true)
                sample.owned(
                    run.mainIds.borrowBackingArray(),
                    run.mainIds.borrowBackingArray().size.toLong() * Int.SIZE_BYTES,
                    true,
                )
                sample.owned(
                    run.pendIds.borrowBackingArray(),
                    run.pendIds.borrowBackingArray().size.toLong() * Int.SIZE_BYTES,
                    true,
                )
            }
        }
    }
    sample.ownedReferences(atoms.byIntVar, atoms.byIntVar.size.toLong(), true)
    sample.ownedReferences(atoms.watchedByVar, atoms.watchedByVar.size.toLong(), true)
    sample.ownedReferences(atoms.kind, atoms.kind.size.toLong(), true)
    sample.ownedReferences(atoms.watchersByLit, atoms.watchersByLit.size.toLong(), true)
    sample.ownedReferences(atoms.blockersByLit, atoms.blockersByLit.size.toLong(), true)
    var channelBytes = 0L
    for (pending in pendingChanneling) {
        sample.step()
        channelBytes += pending.size.toLong() * Int.SIZE_BYTES
        sample.owned(pending, pending.size.toLong() * Int.SIZE_BYTES, true)
    }
    sample.ownedReferences(pendingChanneling, pendingChanneling.size.toLong(), true)
    sample.record(mapOf(
        "atomCapacityBytes" to atomBytes,
        "atomReferenceSlots" to atoms.kind.size.toLong() + atoms.ant.size + atoms.undoAnt.size +
            atoms.watchersByLit.size + atoms.blockersByLit.size + atoms.byIntVar.size + atoms.watchedByVar.size,
        "pendingChannelingPayloadBytes" to channelBytes,
        "pendingChannelingReferenceSlots" to pendingChanneling.size.toLong(),
        "atomCount" to atoms.intVar.size.toLong(),
    ))
    reasonIndexMemory(sample)
}

private fun PropagationState.protectedLearnedMemory(
    sample: SharingMemoryObservation,
): SharingMemoryObservation.Seen<Int> {
    val protected = sample.seenIds()
    val count = nativeEngine?.count ?: learned.size
    fun protect(fid: Int) {
        sample.step()
        val index = fid - baseFactorCount
        if (index in 0 until count) sample.retain(protected, index)
    }
    forEachBoolReasonPage(sample::step) { it.forEach(::protect) }
    intMinReason.forEach(::protect)
    intMaxReason.forEach(::protect)
    for (i in 0 until undo.size) {
        sample.step()
        if (undo.tagAt(i) == 1) {
            protect(undo.minReason[i])
            protect(undo.maxReason[i])
        }
    }
    for (i in 0 until learned.pendingAttach.size) {
        sample.step()
        val fid = learned.pendingAttach[i]
        if (learned.store[fid - baseFactorCount, GeneralLearnedRows.STAGES] and 2 == 0) protect(fid)
    }
    sample.record(mapOf("reasonProtectedObjects" to protected.size.toLong()))
    return protected
}

private fun PropagationState.protectedPosting(
    sample: SharingMemoryObservation,
    posting: IntArrayList,
    protected: SharingMemoryObservation.Seen<Int>,
): Boolean {
    for (i in 0 until posting.size) {
        sample.step()
        val factor = posting[i]
        if (factor < baseFactorCount || sample.contains(protected, factor - baseFactorCount)) return true
    }
    return false
}

private fun PropagationState.learnedSharingMemory(
    sample: SharingMemoryObservation,
    protected: SharingMemoryObservation.Seen<Int>,
) {
    val ints = sample.seenIdentities<IntArray>()
    val longs = sample.seenIdentities<LongArray>()
    var payload = 0L
    fun add(value: IntArray?) {
        sample.step()
        if (value != null && sample.retain(ints, value)) payload += value.size.toLong() * Int.SIZE_BYTES
    }
    fun addLong(value: LongArray) {
        if (sample.retain(longs, value)) payload += value.size.toLong() * Long.SIZE_BYTES
    }
    var peerImports = learned.releasedPeerImports.toLong()
    var consumedPeerImports = learned.releasedConsumedPeerImports.toLong()
    var consumed = learned.releasedConsumed.toLong()
    var protectedInteger = false
    for (i in 0 until learned.size) {
        sample.step()
        if (learned.store[i, GeneralLearnedRows.PERMANENT] == 1) sample.retain(protected, i)
        val retained = sample.contains(protected, i)
        ownLearned(sample, i, retained)
        val propagator = learned.store[i]
        add(propagator.boolVars)
        add(propagator.intVars)
        add(propagator.initialBoolWatchers)
        add(propagator.initialBoolWatcherBlockers)
        add(propagator.initialIntEventWatches)
        when (propagator) {
            is ClausePropagator -> add(propagator.literals)
            is WatchedPseudoBooleanPropagator -> {
                add(propagator.literals)
                add(propagator.byWeightDesc)
                addLong(propagator.weights)
            }
            is LearnedExactPbPropagator -> propagator.sharingMemory(sample, retained)
            is LearnedIntegerPropagator -> {
                protectedInteger = protectedInteger || retained
                add(propagator.row.variables)
                propagator.row.sharingMemory(sample, retained)
                propagator.compact?.let { addLong(it.coeffs) }
                propagator.activity?.sharingMemory(sample, retained)
            }
        }
        add(learned.store.payload(i) as? IntArray)
        val peer = learned.store[i, GeneralLearnedRows.ORIGIN] >= 0
        val used = learned.store[i, GeneralLearnedRows.STAGES] and 2 != 0
        if (peer) peerImports++
        if (peer && used) consumedPeerImports++
        if (used) consumed++
    }
    val columns = listOf(learned.units, learned.pendingAttach, learned.capCandidates)
    val protectedRows = protected.size > 0
    learned.capRanking.sharingMemory(sample, protectedRows)
    var metadata = learned.capRanking.primitiveBytes + learned.store.primitiveBytes + 44L
    sample.owned(learned, 44L, protectedRows)
    learned.store.sharingMemory(sample, protectedRows) { index ->
        learned.store[index, GeneralLearnedRows.PERMANENT] == 1 || sample.contains(protected, index)
    }
    for (column in columns) {
        sample.step()
        metadata += column.borrowBackingArray().size.toLong() * Int.SIZE_BYTES
        sample.owned(
            column.borrowBackingArray(),
            column.borrowBackingArray().size.toLong() * Int.SIZE_BYTES,
            protectedRows,
        )
    }
    sample.ownedReferences(refPayloadStore, refPayloadStore.size.toLong(), baseFactorCount > 0 || protectedRows)
    learned.integerRows?.sharingMemory(sample, protectedInteger)
    var watchers = watches.pos.primitiveCapacityBytes + (nativeBaseClauses?.baseWatchMemory(sample) ?: 0L)
    var protectedWatchIndex = false
    watchers += watches.observeStagedMemory(sample) { factor ->
        sample.step()
        val retained = factor < baseFactorCount || sample.contains(protected, factor - baseFactorCount)
        protectedWatchIndex = protectedWatchIndex || retained
        retained
    }
    sample.ownedReferences(watches.byLit, watches.byLit.size.toLong(), true)
    sample.ownedReferences(watches.blockersByLit, watches.blockersByLit.size.toLong(), true)
    for (literal in watches.byLit.indices) {
        sample.step()
        val posting = watches.byLit[literal]
        val blockers = watches.blockersByLit[literal]
        val retained = protectedPosting(sample, posting, protected)
        protectedWatchIndex = protectedWatchIndex || retained
        watchers += (posting.borrowBackingArray().size.toLong() + blockers.borrowBackingArray().size) * Int.SIZE_BYTES
        sample.owned(
            posting.borrowBackingArray(),
            posting.borrowBackingArray().size.toLong() * Int.SIZE_BYTES,
            retained,
        )
        sample.owned(
            blockers.borrowBackingArray(),
            blockers.borrowBackingArray().size.toLong() * Int.SIZE_BYTES,
            retained,
        )
    }
    sample.owned(watches.pos, watches.pos.primitiveCapacityBytes, protectedWatchIndex)
    sample.ownedReferences(watches.pos, watches.pos.referenceCapacity, protectedWatchIndex)
    sample.owned(atoms.watchPositions, atoms.watchPositions.primitiveCapacityBytes, true)
    for (literal in atoms.watchersByLit.indices) {
        sample.step()
        val posting = atoms.watchersByLit[literal] ?: continue
        val blockers = checkNotNull(atoms.blockersByLit[literal])
        val retained = protectedPosting(sample, posting, protected)
        watchers += (posting.borrowBackingArray().size.toLong() + blockers.borrowBackingArray().size) * Int.SIZE_BYTES
        sample.owned(posting.borrowBackingArray(), posting.borrowBackingArray().size.toLong() * Int.SIZE_BYTES,
            retained)
        sample.owned(blockers.borrowBackingArray(), blockers.borrowBackingArray().size.toLong() * Int.SIZE_BYTES,
            retained)
    }
    val events = intEvents
    val overflow = events.overflow
    var eventBytes = (events.baseOffsets.size.toLong() + events.baseFlat.size + events.dirtyKinds.size) * Int.SIZE_BYTES
    for (array in listOf(events.baseOffsets, events.baseFlat, events.dirtyKinds)) {
        sample.owned(array, array.size.toLong() * Int.SIZE_BYTES, true)
    }
    var protectedEvents = false
    overflow?.forEach({ units -> repeat(units.toInt()) { sample.step() } }) { _, posting ->
        val array = posting.factors.borrowBackingArray()
        val retained = protectedPosting(sample, posting.factors, protected)
        protectedEvents = protectedEvents || retained
        eventBytes += array.size.toLong() * Int.SIZE_BYTES
        sample.owned(array, array.size.toLong() * Int.SIZE_BYTES, retained)
        posting.termArray?.let { terms ->
            eventBytes += terms.size.toLong() * Int.SIZE_BYTES
            sample.owned(terms, terms.size.toLong() * Int.SIZE_BYTES, retained)
            sample.ownedReferences(posting, posting.advisorCapacity.toLong(), retained)
        }
    }
    eventBytes += overflow?.primitiveCapacityBytes ?: 0L
    if (overflow != null) {
        sample.owned(overflow, overflow.primitiveCapacityBytes, protectedEvents)
        sample.ownedReferences(overflow, overflow.referenceCapacity.toLong(), protectedEvents)
    }
    for (list in events.dirtyVars) {
        sample.step()
        eventBytes += (list?.borrowBackingArray()?.size?.toLong() ?: 0L) * Int.SIZE_BYTES
        if (list != null) {
            sample.owned(
                list.borrowBackingArray(),
                list.borrowBackingArray().size.toLong() * Int.SIZE_BYTES,
                true,
            )
        }
    }
    for (mark in events.dirtyMark) {
        sample.step()
        eventBytes += mark?.primitiveCapacityBytes ?: 0L
        if (mark != null) sample.owned(mark, mark.primitiveCapacityBytes, true)
    }
    sample.ownedReferences(events.dirtyVars, events.dirtyVars.size.toLong(), true)
    sample.ownedReferences(events.dirtyMark, events.dirtyMark.size.toLong(), true)
    sample.owned(propQueue, propQueue.primitiveCapacityBytes, true)
    propagationSchedule?.let { sample.owned(it, it.capacityBytes, true) }
    sample.owned(atoms.dirtyFactors, atoms.dirtyFactors.primitiveCapacityBytes, true)
    sample.owned(learned.importUses, learned.importUses.allocatedBytes)
    sample.record(mapOf(
        "sessionEventCapacityBytes" to eventBytes,
        "sessionEventIndexReferenceCapacity" to (overflow?.referenceCapacity?.toLong() ?: 0L),
        "sessionEventLiveReferenceSlots" to events.dirtyVars.size.toLong() + events.dirtyMark.size,
        "learnedObjects" to learned.size.toLong(),
        "learnedRetiredSlots" to learned.retiredCount.toLong(),
        "learnedPayloadBytes" to payload,
        "learnedMetadataCapacityBytes" to metadata,
        "learnedCapIndexStateBytes" to learned.capRanking.modeledBytes,
        "learnedReferenceSlots" to learned.store.referenceCapacity + (learned.integerRows?.referenceCapacity ?: 0L),
        "learnedIntegerRowCacheCapacityBytes" to (learned.integerRows?.let {
            it.primitiveCapacityBytes + it.referenceCapacity * Long.SIZE_BYTES
        } ?: 0L),
        "learnedIntegerRowIndexBytes" to (learned.integerRows?.size?.toLong() ?: 0L) * Int.SIZE_BYTES,
        "sessionWatchCapacityBytes" to watchers,
        "sessionWatchIndexReferenceSlots" to watches.pos.referenceCapacity,
        "sessionQueueCapacityBytes" to propQueue.primitiveCapacityBytes + atoms.dirtyFactors.primitiveCapacityBytes,
        "sessionQueueStampCapacityBytes" to propagationQueueStampCapacityBytes,
        "propagationScheduleCapacityBytes" to (propagationSchedule?.capacityBytes ?: 0L),
        "pendingAttachments" to learned.pendingAttach.size.toLong(),
        "importUseCapacityBytes" to learned.importUses.allocatedBytes,
        "retainedPeerImports" to peerImports,
        "retainedConsumedPeerImports" to consumedPeerImports,
        "retainedConsumed" to consumed,
    ))
}

private fun PropagationState.reasonIndexMemory(sample: SharingMemoryObservation) {
    val journal = listOf(undo.level, undo.minLvl, undo.maxLvl, undo.minReason, undo.maxReason, undo.holeHistLen)
    var journalBytes = undo.carved.primitiveCapacityBytes
    sample.owned(undo.carved, undo.carved.primitiveCapacityBytes, true)
    journalBytes += undo.observeEntryMemory(sample)
    for (column in journal) {
        sample.step()
        journalBytes += column.borrowBackingArray().size.toLong() * Int.SIZE_BYTES
        sample.owned(column.borrowBackingArray(), column.borrowBackingArray().size.toLong() * Int.SIZE_BYTES, true)
    }
    var historyBytes = 0L
    for (columns in listOf(boundMoves, holeHistLvl, holeHistPos)) {
        for (column in columns) {
            sample.step()
            historyBytes += (column?.borrowBackingArray()?.size?.toLong() ?: 0L) * Int.SIZE_BYTES
            if (column != null)
                sample.owned(
                    column.borrowBackingArray(),
                    column.borrowBackingArray().size.toLong() * Int.SIZE_BYTES,
                    true,
                )
        }
    }
    for (columns in listOf(boundMovePriorMin, boundMovePriorMax, holeHistVal)) {
        for (column in columns) {
            sample.step()
            historyBytes += column?.primitiveCapacityBytes ?: 0L
            if (column != null) sample.owned(column, column.primitiveCapacityBytes, true)
        }
    }
    for (index in holeHistIndex) {
        sample.step()
        historyBytes += index?.primitiveCapacityBytes ?: 0L
        if (index != null) sample.owned(index, index.primitiveCapacityBytes, true)
    }
    val boolIndexBytes = boolReasonIndexMemory(sample)
    for (array in listOf(intMinReason, intMaxReason)) {
        sample.owned(array, array.size.toLong() * Int.SIZE_BYTES, true)
    }
    boolAntecedentMemory(sample)
    for (refs in listOf(intMinAntecedents, intMaxAntecedents)) {
        sample.ownedReferences(refs, refs.size.toLong(), true)
    }
    for (refs in listOf(atoms.ant, atoms.undoAnt, undo.minAnt, undo.maxAnt)) {
        sample.ownedReferences(refs, refs.size.toLong(), true)
    }
    for (refs in listOf(boundMoves, holeHistLvl, holeHistPos)) {
        sample.ownedReferences(refs, refs.size.toLong(), true)
    }
    for (refs in listOf(boundMovePriorMin, boundMovePriorMax, holeHistVal)) {
        sample.ownedReferences(refs, refs.size.toLong(), true)
    }
    sample.ownedReferences(holeHistIndex, holeHistIndex.size.toLong(), true)
    sample.ownedReferences(undo.domain, undo.domain.size.toLong(), true)
    sample.ownedReferences(undo.revTrail, undo.revTrail.size.toLong(), true)
    sample.record(mapOf(
        "reasonIndexCapacityBytes" to
            boolIndexBytes + (intMinReason.size.toLong() + intMaxReason.size) * Int.SIZE_BYTES,
        "reasonJournalCapacityBytes" to journalBytes,
        "reasonHistoryCapacityBytes" to historyBytes,
        "reasonHistoryReferenceSlots" to boundMoves.size.toLong() + holeHistLvl.size + holeHistPos.size +
            boundMovePriorMin.size + boundMovePriorMax.size + holeHistVal.size + holeHistIndex.size +
            undo.domain.size + undo.revTrail.size,
    ))
}
