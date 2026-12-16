package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.portfolio.sheepHeapCheckpoint
import com.eignex.util.collections.IntArrayList

// The index drifts across snapshot / restore on purpose: the invariant is "watch is on a non-false literal",
// and a pop only reverts pins, which adds non-false literals.
internal class BoolWatcherIndex(
    numBoolVars: Int,
    preparedWatches: Array<IntArrayList>? = null,
    preparedBlockers: Array<IntArrayList>? = null,
    preparedPositions: BoolWatchPositionIndex? = null,
    baseFactorCount: Int = 0,
    compactRoot: Boolean = false,
) {
    private val rootPostings = if (compactRoot) RootBoolWatchPostings(numBoolVars) else null

    /** Factor ids to fire when the literal ([Lit.make] encoding) becomes false. */
    val byLit: Array<IntArrayList> = preparedWatches ?: densePostings(numBoolVars)

    // Index-aligned with [byLit]: a true blocker proves the watcher satisfied, so the wake is skipped. A stale
    // blocker is sound because it is still a real literal of the factor. [NO_BLOCKER] always fires.
    val blockersByLit: Array<IntArrayList> = preparedBlockers ?: densePostings(numBoolVars)

    // Back pointers `pack(fid, lit)` → position in `byLit[lit]`, so removing a moved watch is a swap-pop instead
    // of a scan of a popular literal's list. `removeBoolWatch` verifies `list[pos] == fid` and falls back to the
    // scan on mismatch, so a desynced index never removes the wrong watcher.
    var pos: BoolWatchPositionIndex = preparedPositions ?: BoolWatchPositionIndex(baseFactorCount)

    private fun densePostings(numBoolVars: Int): Array<IntArrayList> {
        if (rootPostings != null) return emptyArray()
        sheepHeapCheckpoint("watch-before", "immediate")
        return Array(2 * numBoolVars) {
            if (it == numBoolVars / 32) sheepHeapCheckpoint("watch-early", "immediate")
            IntArrayList(initialCapacity = 2)
        }
    }

    fun postingSize(literal: Int): Int = rootPostings?.size(literal) ?: byLit[literal].size

    fun factorAt(literal: Int, position: Int): Int =
        rootPostings?.factorAt(literal, position) ?: byLit[literal][position]

    fun append(literal: Int, factor: Int, blocker: Int) {
        if (rootPostings == null) {
            byLit[literal].add(factor)
            blockersByLit[literal].add(blocker)
        } else {
            rootPostings.append(literal, factor, blocker)
        }
    }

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
            sheepHeapCheckpoint("watch-before", "retained")
            val watches = arrayOfNulls<IntArrayList>(2 * numBoolVars)
            yield(null)
            val blockers = arrayOfNulls<IntArrayList>(2 * numBoolVars)
            sheepHeapCheckpoint("watch-columns", "retained")
            yield(null)
            for (lit in watches.indices) {
                if (lit == watches.size / 64) sheepHeapCheckpoint("watch-early", "retained")
                watches[lit] = IntArrayList(initialCapacity = 2)
                blockers[lit] = IntArrayList(initialCapacity = 2)
                if ((lit + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            val positions = BoolWatchPositionIndex(baseFactorCount)
            yield(null)
            @Suppress("UNCHECKED_CAST")
            yield(BoolWatcherIndex(
                numBoolVars, watches as Array<IntArrayList>, blockers as Array<IntArrayList>, positions,
            ))
        }
    }
}
