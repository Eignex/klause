package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.collections.IntArrayList

// The index drifts across snapshot / restore on purpose: the invariant is "watch is on a non-false literal",
// and a pop only reverts pins, which adds non-false literals.
internal class BoolWatcherIndex(
    numBoolVars: Int,
    baseFactorCount: Int = 0,
    compactRoot: Boolean = false,
    val staged: Boolean = false,
) {
    private val rootPostings = if (staged || compactRoot) {
        RootBoolWatchPostings(numBoolVars, chargeGrowth = staged)
    } else null
    val compactionLiterals: Int = if (staged || rootPostings == null) 2 * numBoolVars else 0

    /** Factor ids to fire when the literal ([Lit.make] encoding) becomes false. */
    val byLit: Array<IntArrayList> = densePostings(numBoolVars)

    // Index-aligned with `byLit`: a true blocker proves the watcher satisfied, so the wake is skipped. A stale
    // blocker is sound because it is still a real literal of the factor. `NO_BLOCKER` always fires.
    val blockersByLit: Array<IntArrayList> = densePostings(numBoolVars)

    // Back pointers map a factor and literal to its position in the mutable posting list.
    // `removeBoolWatch` verifies the position and falls back to a scan on mismatch.
    var pos: BoolWatchPositionIndex = newPositions(baseFactorCount)

    fun newPositions(baseFactorCount: Int): BoolWatchPositionIndex =
        BoolWatchPositionIndex(baseFactorCount, packedBase = staged)

    private fun densePostings(numBoolVars: Int): Array<IntArrayList> =
        if (rootPostings == null) Array(2 * numBoolVars) { IntArrayList(initialCapacity = 2) } else emptyArray()

    fun postingSize(literal: Int): Int {
        val compact = rootPostings ?: return byLit[literal].size
        return compact.size(literal)
    }

    fun factorAt(literal: Int, position: Int): Int {
        val compact = rootPostings ?: return byLit[literal][position]
        return compact.factorAt(literal, position)
    }

    fun blockerAt(literal: Int, position: Int): Int {
        val compact = rootPostings ?: return blockersByLit[literal][position]
        return compact.blockerAt(literal, position)
    }

    fun append(literal: Int, factor: Int, blocker: Int): Long {
        rootPostings?.let { return it.append(literal, factor, blocker) }
        byLit[literal].add(factor)
        blockersByLit[literal].add(blocker)
        return 0L
    }

    fun overwrite(literal: Int, position: Int, factor: Int, blocker: Int) {
        if (rootPostings != null) rootPostings.set(literal, position, factor, blocker)
        else {
            byLit[literal][position] = factor
            blockersByLit[literal][position] = blocker
        }
    }

    fun truncateAndTrim(literal: Int, size: Int) {
        if (rootPostings != null) rootPostings.truncateAndTrim(literal, size)
        else {
            val factors = byLit[literal]
            val blockers = blockersByLit[literal]
            factors.truncateTo(size)
            blockers.truncateTo(size)
            factors.trim()
            blockers.trim()
        }
    }

    fun trimStagedTail(literal: Int, fund: (work: Long, scratch: Long) -> Boolean): Boolean =
        checkNotNull(rootPostings).trimTail(literal, fund)

    fun prepareStagedRemap(budget: ReclamationPreparation) {
        if (staged) checkNotNull(rootPostings).prepareRemap(budget, compactionLiterals)
    }

    fun observeStagedMemory(sample: SharingMemoryObservation, protected: (Int) -> Boolean): Long =
        if (staged) checkNotNull(rootPostings).observeMemory(sample, protected) else 0L

    fun removeAtSwap(literal: Int, position: Int) {
        if (rootPostings == null) {
            byLit[literal].removeAtSwap(position)
            blockersByLit[literal].removeAtSwap(position)
        } else {
            rootPostings.removeAtSwap(literal, position)
        }
    }

    inline fun forEach(literal: Int, charge: (Int) -> Unit, visit: (factor: Int, blocker: Int) -> Unit) {
        if (rootPostings == null) {
            val factors = byLit[literal]
            val blockers = blockersByLit[literal]
            charge(factors.size)
            for (i in 0 until factors.size) visit(factors[i], blockers[i])
        } else {
            rootPostings.forEach(literal, charge, visit)
        }
    }

    companion object {
        fun preparation(numBoolVars: Int, baseFactorCount: Int): Sequence<BoolWatcherIndex?> = sequence {
            yield(null)
            yield(BoolWatcherIndex(numBoolVars, baseFactorCount = baseFactorCount, staged = true))
        }
    }
}
