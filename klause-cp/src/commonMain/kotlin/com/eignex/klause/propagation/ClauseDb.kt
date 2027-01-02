package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.litVars
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.factor.bool.ClausePropagator
import com.eignex.klause.propagation.factor.bool.WatchedPseudoBooleanPropagator
import com.eignex.klause.solver.search.ClauseTier
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedRowStage
import com.eignex.klause.solver.search.LearnedStage
import com.eignex.klause.solver.search.OWN_ORIGIN
import com.eignex.klause.solver.search.ReclamationPreparation
import com.eignex.klause.solver.search.remapIds
import com.eignex.util.arrays.argsortBy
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
    generalLearnedClauses?.forEachBinaryPartner(lit, action)
    if (Lit.variable(lit) >= numBoolVars) return
    nativeBaseClauses?.forEachBinaryPartner(lit, action)
    val index = watches
    for (i in 0 until index.postingSize(lit)) {
        val factor = index.factorAt(lit, i)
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

@InternalKlauseApi
fun PropagationState.factorAt(fid: Int): Propagator = liveFactorAt(fid) ?: NoPropagator

internal fun PropagationState.liveFactorAt(fid: Int): Propagator? = when {
    fid < baseFactorCount -> if (nativeEngine != null || nativeBaseClauseAt(fid)) {
        problem.factors[fid].propagatorProjection()
    } else baseFactors[fid]

    nativeEngine != null -> {
        ClausePropagator(nativeEngine.literalsOf(fid - baseFactorCount))
    }

    retiredLearnedFactor(fid) -> null
    else -> learned[fid - baseFactorCount]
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
    val newFid = admitPbRow(prop, LearnedRowStage.PURE_BOOL, lbd, permanent, origin)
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
    val factor = addGeneralLearnedRow(prop, initialStage, lbd, permanent, origin, LearnedKind.Pb)
    admittedPbRows++
    learned.lifecycle.note(LearnedKind.Pb, LearnedStage.Admitted)
    return factor
}

internal fun PropagationState.addLearnedIntegerRow(row: IntegerConflictRow, lbd: Int): Int {
    learned.lifecycle.note(LearnedKind.Integer, LearnedStage.Constructed)
    learned.lifecycle.note(LearnedKind.Integer, LearnedStage.Admitted)
    val propagator = LearnedIntegerPropagator(row, this)
    val factor = addGeneralLearnedRow(propagator, 0, lbd, false, OWN_ORIGIN, LearnedKind.Integer)
    val rows = learned.integerRows ?: LearnedIntegerRows().also {
        learned.integerRows = it
        work++
    }
    work += rows.admissionWork
    work += rows.admit(propagator)

    subscribeTerms(boolRowAdvisors, propagator.boolEventWatches, factor, propagator, 0) { boolRowAdvisors = it }
    val watches = propagator.initialIntEventWatches
    if (watches.isNotEmpty()) intEvents.switchOn()
    subscribeTerms(intEvents.overflow, watches, factor, propagator, propagator.boolTermCount) {
        intEvents.overflow = it
    }
    for (guard in row.guards) installLitWatch(guard xor 1, factor)
    return factor
}

// The cutoff row is the session's bound, not a derivation, so it enters no learned-object lifecycle. Every index up to
// its own survives compaction, so the lazy reasons that name it keep naming it.
internal fun PropagationState.addObjectiveCutoff(propagator: ObjectiveCutoffPropagator): Int {
    check(nativeEngine == null && objectiveCutoffIndex < 0)
    val factor = addGeneralLearnedRow(propagator, 0, 1, permanent = true, OWN_ORIGIN)
    objectiveCutoffIndex = learned.size - 1
    return factor
}

// Deferred to the first bound, so a session that never finds an incumbent never wakes the row.
internal fun PropagationState.subscribeObjectiveCutoff(propagator: ObjectiveCutoffPropagator, factor: Int) {
    intEvents.switchOn()
    propagator.initActivity(this)
    subscribeTerms(intEvents.overflow, propagator.initialIntEventWatches, factor, propagator, 0) {
        intEvents.overflow = it
    }
    for (literal in propagator.initialBoolWatchers) installLitWatch(literal, factor, NO_BLOCKER)
}

private inline fun PropagationState.subscribeTerms(
    existing: IntEventOverflow?,
    watches: IntArray,
    factor: Int,
    advisor: IntEventAdvisor,
    offset: Int,
    install: (IntEventOverflow) -> Unit,
) {
    if (watches.isEmpty()) return
    val index = existing ?: IntEventOverflow().also {
        install(it)
        work += 12L
    }
    for (i in watches.indices) work += index.subscribe(watches[i], factor, advisor, offset + i)
}

// Does not propagate; PropagationSession.addLearnedClause does.
@InternalKlauseApi
fun PropagationState.addLearnedClause(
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
    // Only a one-shot root state drops the pin order the clause engine reads, and it learns nothing.
    check(keepsBoolPinOrder)
    val clauses = generalLearnedClauses ?: GeneralLearnedClauses(this).also { generalLearnedClauses = it }
    return clauses.addLearned(literals, lbd, permanent, origin)
}

internal fun PropagationState.learnedClauseLbd(learnedIndex: Int): Int = learnedPolicy.lbdOf(learnedIndex)

internal fun PropagationState.updateLearnedLbdIfBetter(fid: Int, newLbd: Int) {
    val rows = learnedPolicy
    val idx = fid - baseFactorCount
    if (idx !in 0 until rows.size || rows.retiredOf(idx) || idx == objectiveCutoffIndex) return
    if (!rows.lowerLbd(idx, newLbd)) return
    val key = rows.admissionKeyOf(idx)
    if (key < exportedLearnedAdmissions) lbdImprovedAdmissions.add(key)
}

internal fun PropagationState.learnedClausePermanent(learnedIndex: Int): Boolean =
    learnedPolicy.permanentOf(learnedIndex)

internal fun PropagationState.learnedClauseOrigin(learnedIndex: Int): Int = learnedPolicy.originOf(learnedIndex)

internal fun PropagationState.learnedClauseTier(learnedIndex: Int): ClauseTier = learnedPolicy.tierOf(learnedIndex)

internal fun PropagationState.setLearnedClauseTier(learnedIndex: Int, tier: ClauseTier) =
    learnedPolicy.setTierOf(learnedIndex, tier)

internal fun PropagationState.learnedClauseUsedSinceReduction(learnedIndex: Int): Boolean =
    learnedPolicy.usedOf(learnedIndex)

// Survivors are cleared at the end of a reduction so the next window measures fresh activity.
internal fun PropagationState.clearLearnedClauseUsed(learnedIndex: Int) = learnedPolicy.clearUsed(learnedIndex)

// Drives three-tier promotion.
internal fun PropagationState.noteLearnedUse(fid: Int) {
    nativeEngine?.let {
        it.markUsed(fid)
        return
    }
    val idx = fid - problem.numFactors
    if (idx !in 0 until learned.size || learned.retiredOf(idx) || idx == objectiveCutoffIndex) return
    learned.noteUse(idx, learnedKind(idx))
}

// Survivors renumber contiguously from `problem.numFactors`, and every watcher list, queue and reason field is
// remapped. A cancellable preflight funds the whole atomic remap and its scratch before mutation; an oversized
// or cancelled preparation returns false and preserves the generation.
@InternalKlauseApi
fun PropagationState.forgetLearnedClauses(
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
    for (i in 0 until n) {
        if (remap[i] < 0) {
            work++
            if (!learned.retiredOf(i)) {
                learned.lifecycle.note(learnedKind(i), LearnedStage.Retired)
            }
        }
    }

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
            val propagator = learned[i]
            if (propagator is LearnedIntegerPropagator) {
                val rows = checkNotNull(learned.integerRows)
                work += rows.admissionWork
                work += rows.admit(propagator)
            }
            work += learned.rows.move(i, w)
            if (learned.retiredOf(w)) {
                learned.retiredCount++
                learned.markRetiredBit(w)
            } else {
                work += learned.trackCapObject(w, learned.permanentOf(w), learnedKind(w))
                if (propagator !== FlatLearnedClausePropagator) {
                    learned.nonClauseCount++
                    work++
                }
            }
            w++
        }
    }
    work += learned.rows.truncateTo(newCount)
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

    // A learned row watching a bound atom registers in the atom lists.
    for (literal in atoms.watchersByLit.indices) {
        work++
        val list = atoms.watchersByLit[literal] ?: continue
        var wi = 0
        for (r in 0 until list.size) {
            work++
            val fid = remappedFactor(list[r], remap, refBase)
            if (fid >= 0) list[wi++] = fid
        }
        list.truncateTo(wi)
        list.trim()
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
    learned.pendingAttach.remapIds(remap, baseOffset = refBase, charge = { work++ }) { !learned.retiredOf(it) }
    work += atoms.dirtyFactors.size * 2L
    atoms.dirtyFactors.remapFactors(remap, refBase)
    intEvents.overflow?.let {
        val (replacement, cost) = it.remap(remap, refBase)
        intEvents.overflow = replacement
        work += cost
    }
    boolRowAdvisors?.let {
        val (replacement, cost) = it.remap(remap, refBase)
        boolRowAdvisors = replacement
        work += cost
    }

    // Level-0 and assumption-level reasons survive the restart and outlive this renumber; stale learned fids
    // in reason columns or stored lazy markers would index the wrong row on the next conflict.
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
    if (booleanReasons.hasPremises) {
        var remapped = false
        booleanReasons.forEachPremise({ work++ }) { reason ->
            if (stageRemapLearnedLazyMarker(reason, remap, refBase)) remapped = true
        }
        if (remapped) {
            booleanReasons.forEachPremise({ work++ }) { reason ->
                finishRemapLearnedLazyMarker(reason)
            }
            lazyReasonMemo.clear()
        }
    }
    for (column in listOf(learned.pendingAttach, learned.capCandidates)) {
        work += column.learnedTrimmingWork
        column.trim()
    }
    return true
}

internal fun PropagationState.addGeneralLearnedRow(
    propagator: LearnedPropagator,
    stage: Int,
    lbd: Int,
    permanent: Boolean,
    origin: Int,
    kind: LearnedKind = LearnedKind.Clause,
): Int {
    checkBindingCurrent()
    val index = learned.size
    val rows = learned.rows
    work += rows.admissionWork + 1L
    check(nextLearnedAdmissionKey < Long.MAX_VALUE)
    rows.add(stage, lbd, permanent, origin, nextLearnedAdmissionKey++, propagator)
    if (propagator !== FlatLearnedClausePropagator) {
        learned.nonClauseCount++
        work++
    }
    work += learned.trackCapObject(index, permanent, kind)
    return baseFactorCount + index
}

internal fun PropagationState.noteLearnedBoolReason(factor: Int, delta: Int) {
    nativeEngine?.let {
        it.noteBoolReason(factor, delta)
        return
    }
    val index = factor - baseFactorCount
    if (index !in 0 until learned.size) return
    work += 2L
    learned.addBoolReasons(index, delta)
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
    val propagator = learned[index]
    learned.retire(index, learnedKind(index))
    if (propagator === FlatLearnedClausePropagator) generalLearnedClauses?.retire(index)
    if (propagator is WatchedPseudoBooleanPropagator) generalPbRows?.retireFactor(baseFactorCount + index)
    if (propagator is LearnedIntegerPropagator) {
        val rows = checkNotNull(learned.integerRows)
        rows.unlink(propagator)
        if (rows.isEmpty()) learned.integerRows = null
    }
}

internal fun PropagationState.learnedKind(index: Int): LearnedKind = when (learned[index]) {
    is WatchedPseudoBooleanPropagator, is LearnedExactPbPropagator -> LearnedKind.Pb
    is LearnedIntegerPropagator -> LearnedKind.Integer
    else -> LearnedKind.Clause
}

internal fun PropagationState.noteLearnedAssertion(fid: Int) {
    val index = fid - baseFactorCount
    if (index !in 0 until learned.size || index == objectiveCutoffIndex) return
    if (learned.hasStage(index, LearnedRowStage.ASSERTED)) return
    learned.addStage(index, LearnedRowStage.ASSERTED)
    learned.lifecycle.note(learnedKind(index), LearnedStage.Asserted)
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
    if (learned[index] === FlatLearnedClausePropagator) {
        generalLearnedClauses?.deferAttachment(index)
        return
    }
    if (learned.hasStage(index, LearnedRowStage.PENDING_ATTACH)) return
    learned.addStage(index, LearnedRowStage.PENDING_ATTACH)
    learned.pendingAttach.add(fid)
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
    if (nativeEngine == null && booleanReasons.hasPremises) {
        booleanReasons.forEachPremise(visit) { reason ->
            val index = learnedRowIndexOfLazyMarker(reason, baseFactorCount)
            if (index in 0 until count) reference(index)
        }
    }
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
        // A retired row whose metadata slot was released reads only the retired flag, so it looks unconsumed.
        if (index in 0 until count && !learned.retiredOf(index) &&
            !learned.hasStage(index, LearnedRowStage.CONSUMED)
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
