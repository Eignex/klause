package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList

internal fun packWatch(fid: Int, lit: Int): Long =
    (fid.toLong() shl 32) or (lit.toLong() and 0xFFFFFFFFL)

internal fun PropagationState.moveBoolWatcher(factorId: Int, oldLit: Int, newLit: Int, blocker: Int = NO_BLOCKER) {
    if (oldLit == newLit) return
    val oldV = Lit.variable(oldLit)
    if (oldV < problem.numBoolVars) {
        removeBoolWatch(factorId, oldLit)
    } else {
        val index = atomLitWatchIndex(oldLit)
        val posting = atoms.watchersByLit[index]
        if (posting != null) {
            val position = atomWatchPosition(factorId, index, posting)
            if (position >= 0) {
                dropAtomWatchPosition(factorId, index, posting, position)
                swapPopWatch(posting, checkNotNull(atoms.blockersByLit[index]), position)
                rewindWatchCleanup(problem.numBoolVars * 2 + index, position)
            }
        }
    }
    installLitWatch(newLit, factorId, blocker)
}

// A stale back pointer falls back to a linear scan and self-heals, so it never removes the wrong watcher.
internal fun PropagationState.removeBoolWatch(factorId: Int, lit: Int, onlyIndexed: Boolean = false) {
    val index = watches
    if (index.hasPresolveSeed) work += index.prepareMutation(lit)
    val size = index.postingSize(lit)
    val key = packWatch(factorId, lit)
    val recorded = index.pos.removeAndGet(key, -1)
    work += index.pos.lastWork
    if (recorded < 0 && onlyIndexed) return
    if (recorded < 0 || recorded >= size || index.factorAt(lit, recorded) != factorId) {
        // Index desync: linear scan, then resync this literal's positions.
        for (i in 0 until size) {
            if (index.factorAt(lit, i) == factorId) {
                index.removeAtSwap(lit, i)
                rewindWatchCleanup(lit, i)
                break
            }
        }
        resyncBoolWatchPos(lit)
        return
    }
    val last = size - 1
    if (recorded != last) {
        val movedFid = index.factorAt(lit, last)
        work += index.pos.put(packWatch(movedFid, lit), recorded)
    }
    index.removeAtSwap(lit, recorded)
    rewindWatchCleanup(lit, recorded)
}

internal fun PropagationState.removeInlineBoolWatches(factor: Int, pairExpected: Boolean): Boolean {
    val watches = watches
    val positions = watches.pos.detachInline(factor, pairExpected) { literal, position ->
        literal in 0 until watches.compactionLiterals &&
            position in 0 until watches.postingSize(literal) && watches.factorAt(literal, position) == factor
    }
    work += watches.pos.lastWork
    if (positions == null) return false
    val firstLiteral = positions.firstKey
    val firstPosition = positions.firstValue
    val secondLiteral = positions.secondKey
    val secondPosition = positions.secondValue
    fun moved(literal: Int, position: Int): Int {
        if (literal < 0) return -1
        val last = watches.postingSize(literal) - 1
        val movedFactor = if (position < last) watches.factorAt(literal, last) else -1
        watches.removeAtSwap(literal, position)
        rewindWatchCleanup(literal, position)
        return movedFactor
    }
    val firstMoved = moved(firstLiteral, firstPosition)
    val secondMoved = moved(secondLiteral, secondPosition)
    if (firstMoved >= 0 && firstMoved == secondMoved) {
        work += watches.pos.updatePair(firstMoved, firstLiteral, firstPosition, secondLiteral, secondPosition)
    } else {
        if (firstMoved >= 0) work += watches.pos.put(packWatch(firstMoved, firstLiteral), firstPosition)
        if (secondMoved >= 0) work += watches.pos.put(packWatch(secondMoved, secondLiteral), secondPosition)
    }
    return true
}

internal fun PropagationState.swapPopWatch(list: IntArrayList, blockers: IntArrayList, pos: Int) {
    val last = list.size - 1
    if (pos != last) {
        list[pos] = list[last]
        blockers[pos] = blockers[last]
    }
    list.truncateTo(last)
    blockers.truncateTo(last)
}

internal fun PropagationState.rewindWatchCleanup(lit: Int, index: Int) {
    if (lit == learned.watchCleanupLiteral && index < learned.watchCleanupIndex) learned.watchCleanupIndex = index
}

internal fun PropagationState.resyncBoolWatchPos(lit: Int) {
    val index = watches
    for (i in 0 until index.postingSize(lit)) {
        work += index.pos.put(packWatch(index.factorAt(lit, i), lit), i)
    }
}

// A false watched bound literal whose clause the other watch satisfies takes that watch as its blocker, so later
// falsifications skip the clause while the watch stays true. Boolean postings keep their installed blocker.
internal fun PropagationState.refreshAtomBlocker(factorId: Int, watched: Int, blocker: Int) {
    if (Lit.variable(watched) < problem.numBoolVars) return
    val index = atomLitWatchIndex(watched)
    val posting = atoms.watchersByLit[index] ?: return
    val position = atomWatchPosition(factorId, index, posting)
    if (position >= 0) checkNotNull(atoms.blockersByLit[index])[position] = blocker
}

// A short posting scans faster than a hash probe; a longer one records the position its first scan finds.
internal fun PropagationState.atomWatchPosition(factorId: Int, slot: Int, posting: IntArrayList): Int {
    if (posting.size <= SCANNED_ATOM_POSTING) return posting.indexOf(factorId)
    val key = packWatch(factorId, slot)
    val recorded = atoms.watchPositions.getOrDefault(key, -1)
    if (recorded in 0 until posting.size && posting[recorded] == factorId) return recorded
    val found = posting.indexOf(factorId)
    if (found >= 0) atoms.watchPositions.put(key, found) else if (recorded >= 0) atoms.watchPositions.remove(key)
    return found
}

// Runs before the swap-pop at [position], which moves the posting's last factor into that position.
internal fun PropagationState.dropAtomWatchPosition(factorId: Int, slot: Int, posting: IntArrayList, position: Int) {
    if (atoms.watchPositions.isEmpty()) return
    atoms.watchPositions.remove(packWatch(factorId, slot))
    val last = posting.size - 1
    if (position == last) return
    val moved = packWatch(posting[last], slot)
    if (atoms.watchPositions.containsKey(moved)) atoms.watchPositions.put(moved, position)
}

private const val SCANNED_ATOM_POSTING = 16
