package com.eignex.klause.propagation

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.storage.borrowBackingArray

internal fun PropagationState.sweepRetiredGeneralWatches(budget: ReclamationPreparation) {
    if (incremental || nativeEngine != null || learned.retiredCount == 0) return
    if (learned.sweepingRetirements < 0) {
        if (learned.sweptRetirements == learned.retiredCount &&
            (learned.deferredWatchTrimWork == 0L ||
                !budget.supports(learned.deferredWatchTrimWork, learned.deferredWatchTrimScratch))
        ) {
            return
        }
        budget.visit(8L)
        budget.visit(0L)
        learned.sweepingRetirements = learned.retiredCount
        learned.deferredWatchTrimWork = 0L
        learned.deferredWatchTrimScratch = 0L
    }
    val boolCount = problem.numBoolVars * 2
    val index = initializedWatches
    if (index == null && learned.watchCleanupLiteral < boolCount) {
        budget.visit(4L)
        budget.visit(0L)
        learned.watchCleanupLiteral = boolCount
        learned.watchCleanupIndex = 0
        budget.advanced()
    }
    while (learned.watchCleanupLiteral < boolCount + atoms.watchersByLit.size) {
        budget.visit(4L)
        budget.visit(0L)
        val literal = learned.watchCleanupLiteral
        if (literal < boolCount && index?.staged == true) {
            if (!sweepStagedBooleanPosting(index, literal, budget)) return
            budget.advanced()
            continue
        }
        val posting = if (literal < boolCount) index?.byLit?.get(literal)
        else atoms.watchersByLit[literal - boolCount]
        if (posting == null || learned.watchCleanupIndex >= posting.size) {
            posting?.let {
                trimWatchPosting(it, if (literal < boolCount) index?.blockersByLit?.get(literal)
                else atoms.blockersByLit[literal - boolCount], budget)
            }
            learned.watchCleanupLiteral++
            learned.watchCleanupIndex = 0
        } else if (retiredLearnedFactor(posting[learned.watchCleanupIndex])) {
            if (!removeRetiredWatch(literal, posting, budget)) return
        } else learned.watchCleanupIndex++
        budget.advanced()
    }
    budget.visit(4L)
    budget.visit(0L)
    learned.sweptRetirements = learned.sweepingRetirements
    learned.sweepingRetirements = -1
    learned.watchCleanupLiteral = 0
    learned.watchCleanupIndex = 0
}

private fun PropagationState.sweepStagedBooleanPosting(
    index: BoolWatcherIndex,
    literal: Int,
    budget: ReclamationPreparation,
): Boolean {
    val size = index.postingSize(literal)
    val position = learned.watchCleanupIndex
    if (position >= size) {
        if (index.trimStagedTail(literal) { work, scratch -> fundPostingTrim(budget, work, scratch) }) budget.advanced()
        learned.watchCleanupLiteral++
        learned.watchCleanupIndex = 0
    } else {
        val factor = index.factorAt(literal, position)
        if (retiredLearnedFactor(factor)) {
            budget.visit(12L)
            val moved = index.factorAt(literal, size - 1)
            if (!unlinkRetiredBooleanWatch(literal, position, size, factor, moved, budget)) return false
            index.removeAtSwap(literal, position)
        } else learned.watchCleanupIndex++
    }
    return true
}

private fun PropagationState.removeRetiredWatch(
    literal: Int,
    posting: IntArrayList,
    budget: ReclamationPreparation,
): Boolean {
    val position = learned.watchCleanupIndex
    budget.visit(12L)
    val boolCount = problem.numBoolVars * 2
    if (literal < boolCount) {
        val factor = posting[position]
        val moved = posting[posting.size - 1]
        if (!unlinkRetiredBooleanWatch(literal, position, posting.size, factor, moved, budget)) return false
        swapPopWatch(posting, watches.blockersByLit[literal], position)
    } else {
        budget.visit(0L)
        dropAtomWatchPosition(posting[position], literal - boolCount, posting, position)
        swapPopWatch(posting, checkNotNull(atoms.blockersByLit[literal - boolCount]), position)
    }
    return true
}

private fun PropagationState.unlinkRetiredBooleanWatch(
    literal: Int,
    position: Int,
    size: Int,
    factor: Int,
    moved: Int,
    budget: ReclamationPreparation,
): Boolean {
    val replacement = if (position != size - 1 && factor != moved) packWatch(moved, literal) else null
    return watches.pos.removeAndUpdate(packWatch(factor, literal), replacement, position,
        { budget.visit(it) }, { budget.visit(0L) })
}

private fun PropagationState.trimWatchPosting(
    posting: IntArrayList,
    blockers: IntArrayList?,
    budget: ReclamationPreparation,
) {
    trimPostingArray(posting, budget)
    if (blockers != null) trimPostingArray(blockers, budget)
}

private fun PropagationState.trimPostingArray(posting: IntArrayList, budget: ReclamationPreparation) {
    val size = posting.size.coerceAtLeast(1).toLong()
    if (posting.borrowBackingArray().size <= size) return
    val work = 5L + size * 2L
    val scratch = size * Int.SIZE_BYTES
    if (!fundPostingTrim(budget, work, scratch)) return
    posting.trim()
    budget.advanced()
}

private fun PropagationState.fundPostingTrim(budget: ReclamationPreparation, work: Long, scratch: Long): Boolean {
    if (!budget.supports(work, scratch)) {
        if (learned.deferredWatchTrimWork == 0L || work < learned.deferredWatchTrimWork) {
            budget.visit(4L)
            budget.visit(0L)
            learned.deferredWatchTrimWork = work
            learned.deferredWatchTrimScratch = scratch
        }
        return false
    }
    budget.visit(work, scratch)
    budget.visit(0L)
    return true
}
