package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.storage.borrowBackingArray

// The index drifts across snapshot / restore on purpose: the invariant is "watch is on a non-false literal",
// and a pop only reverts pins, which adds non-false literals.
internal class BoolWatcherIndex(
    numBoolVars: Int,
    preparedWatches: Array<IntArrayList>? = null,
    preparedBlockers: Array<IntArrayList>? = null,
    preparedPositions: BoolWatchPositionIndex? = null,
    baseFactorCount: Int = 0,
    compactRoot: Boolean = false,
    private val presolveSeed: PresolveClauseWatchSeed? = null,
    private val emptyPosting: IntArrayList? = null,
) {
    private val rootPostings = if (compactRoot || presolveSeed != null) RootBoolWatchPostings(numBoolVars) else null
    private val privatePostings = presolveSeed?.let { Bits(2 * numBoolVars) }

    val hasPresolveSeed: Boolean get() = presolveSeed != null
    val presolveSeedWork: Long? get() = presolveSeed?.constructionWork
    val sharedEmptyPostingStorage: IntArray? get() = emptyPosting?.borrowBackingArray()

    /** Factor ids to fire when the literal ([Lit.make] encoding) becomes false. */
    val byLit: Array<IntArrayList> = preparedWatches ?: densePostings(numBoolVars)

    // Index-aligned with [byLit]: a true blocker proves the watcher satisfied, so the wake is skipped. A stale
    // blocker is sound because it is still a real literal of the factor. [NO_BLOCKER] always fires.
    val blockersByLit: Array<IntArrayList> = preparedBlockers ?: densePostings(numBoolVars)

    // Back pointers map a factor and literal to its position in the mutable posting list.
    // `removeBoolWatch` verifies the position and falls back to a scan on mismatch.
    var pos: BoolWatchPositionIndex =
        preparedPositions ?: BoolWatchPositionIndex(if (presolveSeed == null) baseFactorCount else 0)

    private fun densePostings(numBoolVars: Int): Array<IntArrayList> =
        if (rootPostings == null) Array(2 * numBoolVars) { IntArrayList(initialCapacity = 2) } else emptyArray()

    private fun seedFor(literal: Int): PresolveClauseWatchSeed? =
        presolveSeed?.takeUnless { checkNotNull(privatePostings).get(literal) }

    fun postingSize(literal: Int): Int {
        val compact = rootPostings ?: return byLit[literal].size
        return seedFor(literal)?.size(literal) ?: compact.size(literal)
    }

    fun factorAt(literal: Int, position: Int): Int {
        val compact = rootPostings ?: return byLit[literal][position]
        return seedFor(literal)?.factorAt(literal, position) ?: compact.factorAt(literal, position)
    }

    // Only a changed literal needs mutable postings and a materialized reverse index.
    fun prepareMutation(literal: Int): Long {
        val seed = seedFor(literal) ?: return 0L
        val postings = checkNotNull(rootPostings)
        var work = 0L
        var position = 0
        seed.forEach(literal, { work += it }) { factor, blocker ->
            work += pos.put(packWatch(factor, literal), position++)
            postings.append(literal, factor, blocker)
        }
        checkNotNull(privatePostings).set(literal)
        return work
    }

    fun append(literal: Int, factor: Int, blocker: Int) {
        if (rootPostings == null) {
            var factors = byLit[literal]
            var blockers = blockersByLit[literal]
            if (factors === emptyPosting) {
                factors = IntArrayList(initialCapacity = 2)
                blockers = IntArrayList(initialCapacity = 2)
                byLit[literal] = factors
                blockersByLit[literal] = blockers
            }
            factors.add(factor)
            blockers.add(blocker)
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
            val seed = seedFor(literal)
            if (seed == null) rootPostings.forEach(literal, charge, visit)
            else seed.forEach(literal, charge, visit)
        }
    }

    companion object {
        fun preparation(numBoolVars: Int, baseFactorCount: Int): Sequence<BoolWatcherIndex?> = sequence {
            // A one-slot empty list makes truncation and trimming during compaction no-ops.
            val empty = IntArrayList(initialCapacity = 1)
            val watches = arrayOfNulls<IntArrayList>(2 * numBoolVars)
            yield(null)
            val blockers = arrayOfNulls<IntArrayList>(2 * numBoolVars)
            yield(null)
            for (lit in watches.indices) {
                watches[lit] = empty
                blockers[lit] = empty
                if ((lit + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            val positions = BoolWatchPositionIndex(baseFactorCount)
            yield(null)
            @Suppress("UNCHECKED_CAST")
            yield(BoolWatcherIndex(
                numBoolVars, watches as Array<IntArrayList>, blockers as Array<IntArrayList>, positions,
                emptyPosting = empty,
            ))
        }
    }
}
