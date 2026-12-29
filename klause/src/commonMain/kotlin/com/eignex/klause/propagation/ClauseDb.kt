package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.factor.bool.WatchedPseudoBooleanPropagator
import com.eignex.klause.factor.litVars
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedStage
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact

// Binary clauses never relocate a watch, so the watcher index lists every binary clause on `lit`.
internal fun PropagationState.forEachBinaryPartner(lit: Int, action: (other: Int) -> Unit) {
    nativeEngine?.let {
        it.forEachBinaryPartner(lit, action)
        return
    }
    if (Lit.variable(lit) >= numBoolVars) {
        forEachAtomBinaryPartner(lit, action)
        return
    }
    nativeBaseClauses?.forEachBinaryPartner(lit, action)
    generalLearnedClauses?.forEachBinaryPartner(lit, action)
    val index = watches
    for (i in 0 until index.postingSize(lit)) {
        val factor = index.factorAt(lit, i)
        work++
        finiteWork.check()
        visitBinaryPartnerFactor(factor, lit, action)
    }
}

private fun PropagationState.forEachAtomBinaryPartner(lit: Int, action: (other: Int) -> Unit) {
    val idx = atomLitWatchIndex(lit)
    if (idx !in 0 until atoms.watchersByLit.size) return
    val posting = atoms.watchersByLit[idx] ?: return
    for (i in 0 until posting.size) {
        val factor = posting[i]
        work++
        finiteWork.check()
        visitBinaryPartnerFactor(factor, lit, action)
    }
}

private inline fun PropagationState.visitBinaryPartnerFactor(
    factor: Int,
    lit: Int,
    action: (other: Int) -> Unit,
) {
    if (retiredLearnedFactor(factor)) return
    val f = factorAt(factor)
    if (f is ClausePropagator && f.literals.size == 2) {
        val a = f.literals[0]
        val b = f.literals[1]
        when (lit) {
            a -> action(b)
            b -> action(a)
        }
    }
}

internal fun PropagationState.factorAt(fid: Int): Propagator = liveFactorAt(fid) ?: NoPropagator

internal fun PropagationState.liveFactorAt(fid: Int): Propagator? = when {
    fid < baseFactorCount -> if (nativeEngine != null || nativeBaseClauseAt(fid)) {
        problem.factors[fid].propagatorProjection()
    } else baseFactors[fid]

    nativeEngine != null -> {
        val literals = nativeEngine.literalsOf(fid - baseFactorCount)
        ClausePropagator(literals.litVars(), emptyIntArray(), literals)
    }

    retiredLearnedFactor(fid) -> null
    else -> learned.store[fid - baseFactorCount]
}

// Does not propagate; PropagationSession.addLearnedClause does.
internal fun PropagationState.addLearnedClause(
    clause: ClausePropagator,
    lbd: Int,
    permanent: Boolean = false,
    origin: Int = OWN_ORIGIN,
): Int {
    learned.lifecycle.note(LearnedKind.Clause, LearnedStage.Constructed)
    learned.lifecycle.note(LearnedKind.Clause, LearnedStage.Admitted)
    val newFid = totalFactorCount
    var initialStage = 16
    for (literal in clause.literals) {
        work++
        if (Lit.variable(literal) >= problem.numBoolVars) {
            initialStage = 0
            break
        }
    }
    addGeneralLearnedRow(clause, initialStage, lbd, permanent, origin)
    if (clause.literals.size == 1) learned.units.add(newFid)
    work += learned.trackCapObject(learned.size - 1, permanent)
    if (clause.literals.size == 2) learned.binaryClauseCount++ // keep the binary-resolution gate current
    val watchers = clause.initialBoolWatchers
    val blockers = clause.initialBoolWatcherBlockers
    if (watchers.size == 2 && watchers[0] != watchers[1] &&
        watchers.all { Lit.variable(it) < problem.numBoolVars }) {
        val index = watches
        val first = watchers[0]
        val second = watchers[1]
        work += index.pos.putPair(newFid, first, index.postingSize(first), second, index.postingSize(second))
        work += index.append(first, newFid, blockers?.getOrNull(0) ?: NO_BLOCKER)
        work += index.append(second, newFid, blockers?.getOrNull(1) ?: NO_BLOCKER)
    } else {
        for (i in watchers.indices) installLitWatch(watchers[i], newFid, blockers?.getOrNull(i) ?: NO_BLOCKER)
    }
    return newFid
}

// General-lane learned compact PB rows keep static per-literal postings in [GeneralPbRows].
internal fun PropagationState.addLearnedPb(
    weights: LongArray,
    literals: IntArray,
    degree: Long,
    lbd: Int,
    permanent: Boolean = false,
    origin: Int = OWN_ORIGIN,
): Int {
    nativeEngine?.let { return it.addLearnedPb(weights, literals, degree, lbd, permanent, origin) }
    var total = 0L
    for (w in weights) {
        checkFiniteWork()
        total += w
    }
    val (sortedWeights, sortedLiterals) = PbSlackRows.sortDescending(weights, literals)
    val pbRows = generalPbRows ?: GeneralPbRows(this).also { generalPbRows = it }
    val limit = total - degree
    val initialSlack = pbRows.computeAdmissionSlack(sortedLiterals, sortedWeights, limit)
    learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Constructed)
    val prop = WatchedPseudoBooleanPropagator(
        sortedLiterals.litVars(),
        sortedWeights,
        sortedLiterals,
        degree,
        limit,
    )
    val newFid = admitPbRow(prop, 16, lbd, permanent, origin)
    pbRows.addRow(newFid, prop, initialSlack)
    return newFid
}

internal fun PropagationState.addLearnedPb(
    weights: Array<BigInt>,
    literals: IntArray,
    degree: BigInt,
    lbd: Int,
    permanent: Boolean = false,
    origin: Int = OWN_ORIGIN,
): Int {
    nativeEngine?.let { return it.addLearnedPb(weights, literals, degree, lbd, permanent, origin) }
    val total = pbWeightTotal(weights, degree) { words, wordDegree ->
        return addLearnedPb(words, literals, wordDegree, lbd, permanent, origin)
    }
    learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Constructed)
    val n = literals.size
    val order = argsortBy(n) { a, b -> weights[b].compareTo(weights[a]) }
    val sortedWeights = Array(n) { weights[order[it]] }
    val sortedLiterals = IntArray(n) { literals[order[it]] }
    val prop = LearnedExactPbPropagator(sortedWeights, sortedLiterals, degree, total - degree)
    val factor = admitPbRow(prop, 0, lbd, permanent, origin)
    for (literal in prop.literals) installLitWatch(literal, factor, NO_BLOCKER)
    refPayload[factor] = prop.literals
    return factor
}

// The sum of [weights], unless the row's arithmetic fits words: then [narrow] takes the row over.
internal inline fun PropagationState.pbWeightTotal(
    weights: Array<BigInt>,
    degree: BigInt,
    narrow: (LongArray, Long) -> Nothing,
): BigInt {
    var total = BIG_ZERO
    var largest = BIG_ZERO
    for (weight in weights) {
        checkFiniteWork()
        checkIntegerScalarWork(total, weight)
        total += weight
        if (weight > largest) largest = weight
    }
    checkIntegerScalarWork(degree, largest)
    if (total.fitsLong() && (degree + largest).fitsLong()) {
        narrow(LongArray(weights.size) { weights[it].toLongExact() }, degree.toLongExact())
    }
    return total
}

private fun PropagationState.admitPbRow(
    prop: LearnedPropagator,
    initialStage: Int,
    lbd: Int,
    permanent: Boolean,
    origin: Int,
): Int {
    val factor = totalFactorCount
    addGeneralLearnedRow(prop, initialStage, lbd, permanent, origin)
    learned.nonClauseCount++
    admittedPbRows++
    work++
    work += learned.trackCapObject(learned.size - 1, permanent, LearnedKind.Pb)
    learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Admitted)
    arithmeticLearningTrace?.stored(factor, "pb")
    return factor
}

internal fun PropagationState.addLearnedIntegerRow(row: IntegerConflictRow, lbd: Int): Int {
    learned.lifecycle.note(LearnedKind.Integer, LearnedStage.Constructed)
    learned.lifecycle.note(LearnedKind.Integer, LearnedStage.Admitted)
    val propagator = LearnedIntegerPropagator(row, this)
    val factor = totalFactorCount
    addGeneralLearnedRow(propagator, 0, lbd, false, OWN_ORIGIN)
    learned.nonClauseCount++
    work++
    work += learned.trackCapObject(learned.size - 1, false, LearnedKind.Integer)
    val rows = learned.integerRows ?: LearnedIntegerRows().also {
        learned.integerRows = it
        work++
    }
    work += rows.admissionWork
    work += rows.admit(propagator)
    arithmeticLearningTrace?.storedRow(factor, row, this)

    val boolWatches = propagator.boolEventWatches
    for (term in boolWatches.indices) work += subscribeBoolLearnedRow(boolWatches[term], factor, propagator, term)
    val watches = propagator.initialIntEventWatches
    if (watches.isNotEmpty()) {
        intEvents.switchOn()
        val offset = propagator.boolTermCount
        for (i in watches.indices) work += intEvents.subscribeLearnedRow(watches[i], factor, propagator, offset + i)
    }
    for (guard in row.guards) installLitWatch(guard xor 1, factor)
    return factor
}

// The cutoff row is the session's bound, not a derivation, so it enters no learned-object lifecycle. Every index up to
// its own survives compaction, so the lazy reasons that name it keep naming it.
internal fun PropagationState.addObjectiveCutoff(propagator: ObjectiveCutoffPropagator): Int {
    check(nativeEngine == null && objectiveCutoffIndex < 0)
    val factor = totalFactorCount
    addGeneralLearnedRow(propagator, 0, 1, permanent = true, OWN_ORIGIN)
    learned.nonClauseCount++
    work++
    work += learned.trackCapObject(learned.size - 1, isPermanent = true)
    objectiveCutoffIndex = learned.size - 1
    return factor
}

// Deferred to the first bound, so a session that never finds an incumbent never wakes the row.
internal fun PropagationState.subscribeObjectiveCutoff(propagator: ObjectiveCutoffPropagator, factor: Int) {
    intEvents.switchOn()
    propagator.initActivity(this)
    val watches = propagator.initialIntEventWatches
    for (term in watches.indices) work += intEvents.subscribeAdvised(watches[term], factor, propagator, term)
    for (literal in propagator.initialBoolWatchers) installLitWatch(literal, factor, NO_BLOCKER)
}

internal fun PropagationState.addLearnedClause(
    clause: Clause,
    lbd: Int,
    permanent: Boolean = false,
    origin: Int = OWN_ORIGIN,
    ownedLiterals: Boolean = false,
): Int = addLearnedLiterals(clause.literals, lbd, permanent, origin, ownedLiterals)

internal fun PropagationState.addLearnedLiterals(
    literals: IntArray,
    lbd: Int,
    permanent: Boolean = false,
    origin: Int = OWN_ORIGIN,
    ownedLiterals: Boolean = false,
): Int {
    // The native-SAT lane keeps learned clauses in its own slab-backed store with its own watches
    // and policy columns, not the general learned database.
    nativeEngine?.let { return it.addLearned(literals, lbd, permanent, origin, ownedLiterals) }
    if (keepsBoolPinOrder) {
        val clauses = generalLearnedClauses ?: GeneralLearnedClauses(this).also { generalLearnedClauses = it }
        return clauses.addLearned(literals, lbd, permanent, origin)
    }
    val copy = if (ownedLiterals) literals else literals.copyOf()
    return addLearnedClause(ClausePropagator(null, emptyIntArray(), copy), lbd, permanent, origin)
}

internal fun PropagationState.learnedClauseLbd(learnedIndex: Int): Int =
    nativeEngine?.lbdOf(learnedIndex) ?: learned.store[learnedIndex, GeneralLearnedRows.LBD]

internal fun PropagationState.updateLearnedLbdIfBetter(fid: Int, newLbd: Int) {
    nativeEngine?.let {
        it.updateLbdIfBetter(fid, newLbd)
        return
    }
    val idx = fid - problem.numFactors
    if (idx !in 0 until learned.size || learned.retiredOf(idx) || idx == objectiveCutoffIndex) return
    val oldLbd = learned.store[idx, GeneralLearnedRows.LBD]
    if (newLbd < oldLbd) {
        learned.store[idx, GeneralLearnedRows.LBD] = newLbd
        val key = learned.store.admission(idx)
        if (key < exportedLearnedAdmissions) lbdImprovedAdmissions.add(key)
    }
}

internal fun PropagationState.learnedClausePermanent(learnedIndex: Int): Boolean =
    nativeEngine?.permanentOf(learnedIndex) ?: (learned.store[learnedIndex, GeneralLearnedRows.PERMANENT] == 1)

internal fun PropagationState.learnedClauseOrigin(learnedIndex: Int): Int =
    nativeEngine?.originOf(learnedIndex) ?: learned.store[learnedIndex, GeneralLearnedRows.ORIGIN]

internal fun PropagationState.learnedClauseTier(learnedIndex: Int): ClauseTier =
    nativeEngine?.tierOf(learnedIndex) ?: ClauseTier.entries[learned.store[learnedIndex, GeneralLearnedRows.TIER]]

internal fun PropagationState.setLearnedClauseTier(learnedIndex: Int, tier: ClauseTier) {
    nativeEngine?.let {
        it.setTierOf(learnedIndex, tier)
        return
    }
    if (learned.retiredOf(learnedIndex)) return
    learned.store[learnedIndex, GeneralLearnedRows.TIER] = tier.ordinal
}

internal fun PropagationState.learnedClauseUsedSinceReduction(learnedIndex: Int): Boolean =
    nativeEngine?.usedOf(learnedIndex) ?: learned.usedOf(learnedIndex)

// Survivors are cleared at the end of a reduction so the next window measures fresh activity.
internal fun PropagationState.clearLearnedClauseUsed(learnedIndex: Int) {
    nativeEngine?.let {
        it.clearUsed(learnedIndex)
        return
    }
    learned.clearUsed(learnedIndex)
}

// Drives three-tier promotion.
internal fun PropagationState.noteLearnedUse(fid: Int) {
    nativeEngine?.let {
        it.markUsed(fid)
        return
    }
    val idx = fid - problem.numFactors
    if (idx !in 0 until learned.size || learned.retiredOf(idx) || idx == objectiveCutoffIndex) return
    noteLearnedStage(idx, LearnedStage.Consumed, 2)
    if (!learned.usedOf(idx)) learned.importUses.note(learned.store[idx, GeneralLearnedRows.ORIGIN])
    learned.markUsed(idx)
}

// Survivors renumber contiguously from `problem.numFactors`, and every watcher list, queue and reason field is
// remapped. A cancellable preflight funds the whole atomic remap and its scratch before mutation; an oversized
// or cancelled preparation returns false and preserves the generation.
internal fun PropagationState.forgetLearnedClauses(
    maxWork: Long = 65_536L,
    maxScratchBytes: Long = 1_048_576L,
    cancelled: () -> Boolean = { false },
    keep: (learnedIndex: Int, lbd: Int) -> Boolean,
): Boolean {
    val budget = ReclamationPreparation(maxWork, maxScratchBytes, cancelled) { work += it }
    if (!sweepRetiredLearnedMemory(budget)) return false
    val retained = try {
        prepareReclamation(budget, keep)
    } catch (_: ReclamationPreparation.Deferred) {
        return false
    }
    nativeEngine?.let {
        it.forget(retained)
        return true
    }
    val n = learned.size
    if (n == 0) return true
    val remap = IntArray(n) // remap[i] = new learned index, or -1 if dropped
    work += n
    var newCount = 0
    var floorSurvivors = -1
    for (i in 0 until n) {
        work++
        if (i == bindingLearnedFloor) floorSurvivors = newCount
        remap[i] = if (retained[i]) newCount++ else -1
    }
    if (newCount == n) return true
    if (bindingLearnedFloor >= n) floorSurvivors = newCount
    if (bindingLearnedFloor >= 0) bindingLearnedFloor = floorSurvivors
    check(objectiveCutoffIndex < 0 || remap[objectiveCutoffIndex] == objectiveCutoffIndex)
    work += selectedRetirements.remapWork
    selectedRetirements.remap(remap)
    arithmeticLearningTrace?.remap(baseFactorCount, remap)
    for (i in 0 until n) {
        if (remap[i] < 0) {
            work++
            if (!learned.retiredOf(i)) {
                learned.lifecycle.note(learnedKind(i), LearnedStage.Retired)
            }
        }
    }

    learned.units.clear()
    learned.integerRows?.let { rows ->
        work += rows.size.toLong() + 2L
        rows.reset()
    }
    work += learned.resetCapIndex()
    work += learned.retiredBitWords
    learned.clearRetiredBits()
    var w = 0
    for (i in 0 until n) {
        work++
        if (remap[i] >= 0) {
            val propagator = learned.store[i]
            if (propagator is LearnedIntegerPropagator) {
                val rows = checkNotNull(learned.integerRows)
                work += rows.admissionWork
                work += rows.admit(propagator)
            }
            if (propagator is ClausePropagator && propagator.literals.size == 1) learned.units.add(baseFactorCount + w)
            work += learned.store.move(i, w)
            if (learned.retiredOf(w)) {
                learned.retiredCount++
                learned.markRetiredBit(w)
            } else {
                work += learned.trackCapObject(w, learned.store[w, GeneralLearnedRows.PERMANENT] == 1, learnedKind(w))
                if (propagator !is ClausePropagator && propagator !== FlatLearnedClausePropagator) {
                    learned.nonClauseCount++
                    work++
                }
            }
            w++
        }
    }
    work += learned.store.truncateTo(newCount)
    val refBase = problem.numFactors
    learned.integerRows?.let { rows ->
        work += rows.trimmingWork + 1L
        rows.trim()
        if (rows.isEmpty()) learned.integerRows = null
    }
    generalPbRows?.remap(baseFactorCount, remap)
    generalLearnedClauses?.remap(remap, newCount)

    for (lit in 0 until watches.compactionLiterals) {
        work++
        var wi = 0
        for (r in 0 until watches.postingSize(lit)) {
            work++
            val fid = remappedFactor(watches.factorAt(lit, r), remap, refBase)
            if (fid >= 0) watches.overwrite(lit, wi++, fid, watches.blockerAt(lit, r))
        }
        watches.truncateAndTrim(lit, wi)
    }

    // A learned clause watching a bound atom registers in the atom lists.
    // Renumbering invalidates every recorded atom watch position; lookups rebuild them on demand.
    atoms.watchPositions.clear()
    for (literal in atoms.watchersByLit.indices) {
        work++
        val list = atoms.watchersByLit[literal] ?: continue
        val blockers = checkNotNull(atoms.blockersByLit[literal])
        var wi = 0
        for (r in 0 until list.size) {
            work++
            val fid = remappedFactor(list[r], remap, refBase)
            if (fid >= 0) {
                blockers[wi] = blockers[r]
                list[wi++] = fid
            }
        }
        list.truncateTo(wi)
        blockers.truncateTo(wi)
        list.trim()
        blockers.trim()
    }

    // Renumbering learned fids and shifting list positions invalidates every back pointer.
    work++
    watches.pos = watches.newPositions(baseFactorCount)
    for (lit in 0 until watches.compactionLiterals) {
        work++
        for (i in 0 until watches.postingSize(lit)) {
            work++
            work += watches.pos.put(packWatch(watches.factorAt(lit, i), lit), i)
        }
    }

    // The engine forgets at the restart after a conflict return, so the queues can still hold old fids.
    work += factorQueue.size * 2L
    factorQueue.remap(remap, refBase)
    var pending = 0
    for (i in 0 until learned.pendingAttach.size) {
        work++
        val old = learned.pendingAttach[i] - refBase
        if (remap[old] >= 0 && !learned.retiredOf(remap[old])) learned.pendingAttach[pending++] = refBase + remap[old]
    }
    learned.pendingAttach.truncateTo(pending)
    work += atoms.dirtyFactors.size * 2L
    atoms.dirtyFactors.remapFactors(remap, refBase)
    if (intEvents.overflow != null) {
        work += intEvents.remapLearned(remap, refBase)
    }
    if (boolRowAdvisors != null) {
        work += remapBoolLearnedRows(remap, refBase)
    }

    // Level-0 reasons survive the restart's pop-to-root and so outlive this renumber; a stale learned fid
    // would index past the compacted store on the next conflict.
    remapReasons(boolReason, remap, refBase)
    remapReasons(intMinReason, remap, refBase)
    remapReasons(intMaxReason, remap, refBase)
    for (i in 0 until undo.size) {
        if (undo.tagAt(i) == 1) {
            work++
            undo.minReason[i] = remappedFactor(undo.minReason[i], remap, refBase)
            undo.maxReason[i] = remappedFactor(undo.maxReason[i], remap, refBase)
        }
    }
    for (column in listOf(learned.units, learned.pendingAttach, learned.capCandidates)) {
        work += column.learnedTrimmingWork
        column.trim()
    }
    return true
}

private fun PropagationState.addGeneralLearnedRow(
    propagator: LearnedPropagator,
    stage: Int,
    lbd: Int,
    permanent: Boolean,
    origin: Int,
) {
    checkBindingCurrent()
    val rows = learned.store
    work += rows.admissionWork + 1L
    check(nextLearnedAdmissionKey < Long.MAX_VALUE)
    rows.add(propagator, stage, lbd, permanent, origin, nextLearnedAdmissionKey++)
}

internal fun PropagationState.noteLearnedBoolReason(factor: Int, delta: Int) {
    nativeEngine?.let {
        it.noteBoolReason(factor, delta)
        return
    }
    val index = factor - baseFactorCount
    if (index !in 0 until learned.size) return
    work += 2L
    val count = learned.store[index, GeneralLearnedRows.BOOL_REASONS] + delta
    check(count >= 0)
    learned.store[index, GeneralLearnedRows.BOOL_REASONS] = count
}

internal fun PropagationState.remapReasons(reasons: IntArray, remap: IntArray, refBase: Int) {
    for (i in reasons.indices) {
        work++
        reasons[i] = remappedFactor(reasons[i], remap, refBase)
    }
}

// Releases what row `index` holds outside its metadata. A retirement the cap ranking did not choose also invalidates
// that ranking's handles.
internal fun PropagationState.retireLearnedRow(index: Int) {
    val propagator = learned.store[index]
    learned.retire(index, learnedKind(index))
    if (propagator is ClausePropagator) forgetDeferredClause(propagator.literals)
    if (propagator === FlatLearnedClausePropagator) generalLearnedClauses?.retire(index)
    if (propagator is WatchedPseudoBooleanPropagator) generalPbRows?.retireFactor(baseFactorCount + index)
    if (propagator is LearnedIntegerPropagator) {
        val rows = checkNotNull(learned.integerRows)
        rows.unlink(propagator)
        if (rows.isEmpty()) learned.integerRows = null
    }
    learned.store[index] = RetiredLearnedPropagator
    learned.store.setPayload(index, null)
}

internal fun PropagationState.learnedKind(index: Int): LearnedKind = when (learned.store[index]) {
    is WatchedPseudoBooleanPropagator, is LearnedExactPbPropagator -> LearnedKind.Pb
    is LearnedIntegerPropagator -> LearnedKind.Integer
    else -> LearnedKind.Clause
}

internal fun PropagationState.noteLearnedAssertion(fid: Int) {
    val index = fid - baseFactorCount
    if (index in 0 until learned.size) noteLearnedStage(index, LearnedStage.Asserted, 1)
}

internal fun PropagationState.recheckRetractedLearning(fid: Int) {
    nativeEngine?.let {
        it.recheckAfterUndo(fid)
        return
    }
    if (generalLearnedClauses?.recheckAfterUndo(fid) == true) return
    if (generalPbRows?.recheckAfterUndo(fid) == true) return
    deferLearnedAttachment(fid)
}

internal fun PropagationState.deferLearnedAttachment(fid: Int) {
    val index = fid - baseFactorCount
    if (index !in 0 until learned.size || learned.retiredOf(index)) return
    if (learned.store[index] === FlatLearnedClausePropagator) {
        generalLearnedClauses?.deferAttachment(index)
        return
    }
    if (learned.store[index, GeneralLearnedRows.STAGES] and 4 != 0) return
    learned.store[index, GeneralLearnedRows.STAGES] = learned.store[index, GeneralLearnedRows.STAGES] or 4
    learned.pendingAttach.add(fid)
}

private fun PropagationState.noteLearnedStage(index: Int, stage: LearnedStage, bit: Int) {
    if (index == objectiveCutoffIndex) return
    if (learned.store[index, GeneralLearnedRows.STAGES] and bit != 0) return
    learned.store[index, GeneralLearnedRows.STAGES] = learned.store[index, GeneralLearnedRows.STAGES] or bit
    learned.lifecycle.note(learnedKind(index), stage)
    if (stage == LearnedStage.Consumed) {
        if (learnedClauseOrigin(index) == RETAINED_QUERY_ORIGIN) learned.retainedQueryUses++
    }
}

internal fun PropagationState.collectLearnedReferences(retained: BooleanArray, visit: () -> Unit) =
    forEachLearnedReference(retained.size, visit) { retained[it] = true }

// Each learned row index below [count] that a current reason, bound reason or unattached pending row names, with
// repeats.
internal fun PropagationState.forEachLearnedReference(count: Int, visit: () -> Unit, reference: (Int) -> Unit) {
    fun protect(fid: Int) {
        visit()
        val index = fid - baseFactorCount
        if (index in 0 until count) reference(index)
    }
    booleanReasons.forEachFactorPage(visit) { it.forEach(::protect) }
    intMinReason.forEach(::protect)
    intMaxReason.forEach(::protect)
    for (i in 0 until undo.size) {
        visit()
        if (undo.tagAt(i) == 1) {
            protect(undo.minReason[i])
            protect(undo.maxReason[i])
        }
    }
    for (i in 0 until learned.pendingAttach.size) {
        visit()
        val fid = learned.pendingAttach[i]
        val index = fid - baseFactorCount
        // A retired row whose metadata slot was released reads only the retired flag, leaving bit 2 clear.
        if (index in 0 until count && !learned.retiredOf(index) &&
            learned.store[index, GeneralLearnedRows.STAGES] and 2 == 0
        ) protect(fid)
    }
    generalLearnedClauses?.forEachReferencedRow(count, visit, reference)
}

// The factor id after a learned-store compaction, or -1 when the compaction dropped the row.
internal fun remappedFactor(fid: Int, remap: IntArray, base: Int): Int {
    if (fid < base) return fid
    val index = remap.getOrElse(fid - base) { -1 }
    return if (index >= 0) base + index else -1
}
