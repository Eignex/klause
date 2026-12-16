package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList

internal val Propagator.hasInitialBoolWatchers: Boolean
    get() = this is ClausePropagator || initialBoolWatchers != null

internal inline fun Propagator.forEachInitialBoolWatch(visit: (literal: Int, blocker: Int) -> Unit) {
    if (this is ClausePropagator) {
        val first = literals[0]
        if (literals.size == 1) {
            visit(first, NO_BLOCKER)
        } else {
            val second = literals[1]
            visit(first, second)
            visit(second, first)
        }
    } else {
        val watchers = initialBoolWatchers ?: return
        val blockers = initialBoolWatcherBlockers
        for (i in watchers.indices) visit(watchers[i], blockers?.getOrNull(i) ?: NO_BLOCKER)
    }
}

internal fun PropagationState.packWatch(fid: Int, lit: Int): Long =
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
            val position = posting.indexOf(factorId)
            if (position >= 0) {
                posting.removeAtSwap(position)
                rewindWatchCleanup(problem.numBoolVars * 2 + index, position)
            }
        }
    }
    installLitWatch(newLit, factorId, blocker)
}

// A stale back pointer falls back to a linear scan and self-heals, so it never removes the wrong watcher.
internal fun PropagationState.removeBoolWatch(factorId: Int, lit: Int, onlyIndexed: Boolean = false) {
    val index = watches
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
    val positions = watches.pos.detachInline(factor, pairExpected, watches.byLit)
    work += watches.pos.lastWork
    if (positions == null) return false
    val firstLiteral = positions.firstKey
    val firstPosition = positions.firstValue
    val secondLiteral = positions.secondKey
    val secondPosition = positions.secondValue
    fun moved(literal: Int, position: Int): Int {
        if (literal < 0) return -1
        val list = watches.byLit[literal]
        val movedFactor = if (position < list.size - 1) list[list.size - 1] else -1
        swapPopWatch(list, watches.blockersByLit[literal], position)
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
