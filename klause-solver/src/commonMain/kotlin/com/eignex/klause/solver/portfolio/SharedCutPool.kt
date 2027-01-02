@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.solver.portfolio
import com.eignex.klause.lp.cut.CutExchange
import com.eignex.klause.lp.cut.CutSharing
import com.eignex.klause.lp.cut.SharedCut
import com.eignex.klause.lp.cut.SourceCutKey
import com.eignex.klause.portfolio.Contribution
import com.eignex.klause.portfolio.ContributionTally
import com.eignex.klause.portfolio.SHARED_CUT_POOL_CAP
import com.eignex.klause.portfolio.SharedCutStore
import com.eignex.klause.portfolio.SharingMeter
import com.eignex.klause.portfolio.metered
import com.eignex.klause.stats.SharingChannel
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.concurrent.Mutex
import kotlin.concurrent.atomics.AtomicInt
import kotlin.concurrent.atomics.ExperimentalAtomicApi

// Append-only, de-duplicated pool of globally valid cuts shared across the LP-bearing arms of one problem. The
// `lock` comes from the executor's `Concurrency`. Reaching `cap` stops growth without evicting, so per-arm
// cursors stay valid and `publishedSize` lets up-to-date readers return without acquiring `lock`.
internal class SharedCutPool(
    private val lock: Mutex = Mutex(concurrent = false),
    private val cap: Int = SHARED_CUT_POOL_CAP,
) : SharedCutStore {
    private val cuts = ArrayList<SharedCut>()
    private val keys = HashSet<SourceCutKey>()
    private val origins = IntArrayList()
    private val publishedSize = AtomicInt(0)

    // A cut already pooled keeps the arm that published it first.
    fun publish(batch: List<SharedCut>, origin: Int = NO_ORIGIN) {
        if (batch.isEmpty()) return
        lock.withLock {
            for (c in batch) {
                if (cuts.size >= cap) break
                if (keys.add(c.key)) {
                    cuts.add(c)
                    origins.add(origin)
                }
            }
            publishedSize.store(cuts.size)
        }
    }

    fun drainSince(cursor: Int): Drained {
        if (cursor >= publishedSize.load()) return Drained(emptyList(), emptyIntArray(), cursor)
        return lock.withLock {
            val size = cuts.size
            if (cursor >= size) {
                Drained(emptyList(), emptyIntArray(), size)
            } else {
                Drained(ArrayList(cuts.subList(cursor, size)), IntArray(size - cursor) { origins[cursor + it] }, size)
            }
        }
    }

    internal class Drained(val cuts: List<SharedCut>, val origins: IntArray, val cursor: Int)

    internal companion object {
        const val NO_ORIGIN = -1
    }
}

// CutSharing re-maps each cut onto the arm's relaxation, dropping any whose variables it has no column for. The
// `seen` key-set keeps this arm from re-importing a cut it published or re-exporting one twice.
internal class PoolCutExchange(
    private val pool: SharedCutPool,
    private val origin: Int = SharedCutPool.NO_ORIGIN,
    private val tally: ContributionTally? = null,
    private val meter: SharingMeter? = null,
) : CutExchange {
    private var cursor = 0
    private val seen = HashSet<SourceCutKey>()

    override fun exchange(sharing: CutSharing) = meter.metered(SharingChannel.Cuts) {
        val drained = pool.drainSince(cursor)
        cursor = drained.cursor
        val imported: Int
        val duplicates: Int
        if (drained.cuts.isNotEmpty()) {
            val fresh = drained.cuts.indices.filter { seen.add(drained.cuts[it].key) }
            if (fresh.isNotEmpty()) {
                val origins = IntArray(fresh.size) {
                    drained.origins[fresh[it]].takeIf { o -> o != origin } ?: SharedCutPool.NO_ORIGIN
                }
                sharing.importCuts(fresh.map { drained.cuts[it] }, origins)
            }
            imported = fresh.size
            duplicates = drained.cuts.size - fresh.size
        } else {
            imported = 0
            duplicates = 0
        }
        tally?.let { t -> sharing.drainImportUses { from, uses -> t.note(Contribution.Cut, from, uses.toDouble()) } }
        val candidates = sharing.exportNewGlobalCuts()
        val exported = if (candidates.isEmpty()) emptyList() else candidates.filter { seen.add(it.key) }
        if (exported.isNotEmpty()) pool.publish(exported, origin)
        meter?.imported(SharingChannel.Cuts, imported, drained.cursor.toLong())
        meter?.duplicates(SharingChannel.Cuts, duplicates)
        meter?.exported(SharingChannel.Cuts, exported.size)
    }
}
