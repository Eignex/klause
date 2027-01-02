package com.eignex.klause.bound

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.DEFAULT_MAKESPAN_LINK_ROUNDS
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.scheduling.SchedulingView
import com.eignex.klause.factor.scheduling.energeticRhs
import com.eignex.klause.factor.scheduling.prepareMakespanLinks
import com.eignex.klause.factor.scheduling.prepareSchedulingViews
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.CONSTRUCTION_BATCH_SIZE
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact

// Tasks proven to end by the minimized objective `o` (`MakespanLinks.offsetsTo` gives `o ≥ s + d`) need room
// for their energy before it (Baptiste, Le Pape and Nuijten, Constraint-Based Scheduling, Springer
// 2001, https://doi.org/10.1007/978-1-4615-1479-4). For every left edge `t1`,
// `cap·o ≥ cap·t1 + Σ rᵢ·clamp(estᵢ + dᵢ − t1, 0, dᵢ)`, and `o ≥ ⌈rhs / cap⌉` since `o` is integral. A resource
// is a cumulative, or a constant-size diffn projected onto either axis with its perpendicular extent as
// capacity. Starts the model leaves open below, and perpendicular coordinates open on either side, are skipped:
// a search-box endpoint states no schedule or packing limit.
@InternalKlauseApi
class StripEnergyMakespanBound(
    private val problem: Problem,
    val objectiveVar: Int,
    deferred: Boolean = false,
    private val makespanLinkRounds: Long = DEFAULT_MAKESPAN_LINK_ROUNDS,
) {

    private class Strip(
        val starts: IntArray,
        val durations: LongArray,
        val demands: LongArray,
        // `0` when the capacity is the live extent of across.
        val capacity: Long,
        val across: IntArray,
        val acrossSizes: LongArray,
        val laneJobs: List<LaneJobs> = emptyList(),
    )

    private class LaneJobs(val duration: Long, jobs: IntArray, val tails: LongArray) {
        private val byTail = argsortBy(jobs.size) { left, right -> tails[jobs[right]].compareTo(tails[jobs[left]]) }
            .also { order -> for (i in order.indices) order[i] = jobs[order[i]] }

        // Among n equal-duration jobs released at or after r with a tail of at
        // least q, one of k lanes must accommodate ceil(n/k) whole jobs. This
        // proves a makespan floor r + q + duration * ceil(n/k).
        fun floor(est: LongArray, lanes: Long, scan: LaneScan): Long {
            if (lanes >= byTail.size.toLong()) return individualFloor(est, scan)
            val releases = LongArray(byTail.size)
            val releaseRank = IntArray(byTail.size)
            val releaseCount = indexReleases(est, releases, releaseRank, scan)
            if (releaseCount == 0) return Long.MIN_VALUE
            // Widen the tail window by activating its jobs, and sweep distinct releases only.
            val active = LongArray(releaseCount)
            var best = Long.MIN_VALUE
            var next = 0
            while (next < byTail.size) {
                val tail = tails[byTail[next]]
                do {
                    if (!scan.visit()) return best
                    active[releaseRank[next++]]++
                } while (next < byTail.size && tails[byTail[next]] == tail)
                var count = 0L
                var covered = 0L
                for (rank in active.indices) {
                    if (!scan.visit()) return best
                    count += active[rank]
                    // Lower releases with the same number of waves cannot improve the floor.
                    if (count <= covered) continue
                    val waves = (count - 1L) / lanes + 1L
                    covered = waves * lanes
                    best = maxOf(best, windowFloor(releases[rank], tail, duration, waves))
                }
            }
            return best
        }

        private fun individualFloor(est: LongArray, scan: LaneScan): Long {
            var best = Long.MIN_VALUE
            for (job in byTail) {
                if (!scan.visit()) break
                best = maxOf(best, windowFloor(est[job], tails[job], duration, waves = 1L))
            }
            return best
        }

        private fun indexReleases(est: LongArray, releases: LongArray, rank: IntArray, scan: LaneScan): Int {
            var comparisons = 0L
            val releaseOrder = argsortBy(byTail.size) { left, right ->
                comparisons++
                est[byTail[right]].compareTo(est[byTail[left]])
            }
            if (!scan.visit(comparisons)) return 0
            var count = 0
            for (index in releaseOrder) {
                if (!scan.visit()) return 0
                val release = est[byTail[index]]
                if (count == 0 || releases[count - 1] != release) releases[count++] = release
                rank[index] = count - 1
            }
            return count
        }
    }

    private class LaneScan(val cancellation: ExecutionControl, val charge: (Long) -> Unit) {
        private var pendingVisits = 0L
        var stopped = false
            private set

        fun visit(count: Long = 1L): Boolean {
            if (stopped) return false
            pendingVisits += count
            if (pendingVisits >= CONSTRUCTION_BATCH_SIZE) {
                flush()
                stopped = cancellation()
            }
            return !stopped
        }

        fun flush() {
            if (pendingVisits > 0L) charge(pendingVisits)
            pendingVisits = 0L
        }
    }

    private var strips: List<Strip> = emptyList()
    private var visits = 0

    init {
        if (!deferred) preparation().forEach { }
    }

    fun preparation(): Iterator<Unit> = sequence<Unit> {
        strips = buildStrips()
    }.iterator()

    val applicable: Boolean get() = strips.isNotEmpty()

    // The floor need not exceed the objective's current lower bound.
    fun floor(
        session: PropagationSession,
        cancellation: ExecutionControl = ExecutionControl.Never,
        charge: (Long) -> Unit = {},
    ): StripEnergyFloor? {
        var best: Strip? = null
        var bestValue = Long.MIN_VALUE
        var wholeJobs = false
        val scan = LaneScan(cancellation, charge)
        for (strip in strips) {
            val cap = capacityOf(strip, session) ?: continue
            if (cap <= 0L) continue
            val est = LongArray(strip.starts.size) { session.intDomain(strip.starts[it]).min }
            val areaFloor = areaFloor(cap, strip, est)
            if (areaFloor > bestValue || (areaFloor == bestValue && wholeJobs)) {
                best = strip
                bestValue = areaFloor
                wholeJobs = false
            }
            for (group in strip.laneJobs) {
                if (scan.stopped) break
                val roundedFloor = group.floor(est, cap, scan)
                if (roundedFloor > bestValue) {
                    best = strip
                    bestValue = roundedFloor
                    wholeJobs = true
                }
            }
        }
        scan.flush()
        return best?.let { strip -> StripEnergyFloor(bestValue, wholeJobs) { reasonOf(strip, session) } }
    }

    private fun areaFloor(cap: Long, strip: Strip, est: LongArray): Long = try {
        val rhs = energeticRhs(cap, est, strip.durations, strip.demands)
        // Truncation already rounds a negative quotient up.
        if (rhs % cap > 0L) rhs / cap + 1L else rhs / cap
    } catch (_: CheckedLongOverflowException) {
        Long.MIN_VALUE
    }

    private fun capacityOf(strip: Strip, session: PropagationSession): Long? = try {
        if (strip.capacity > 0L) strip.capacity else liveExtent(strip, session)
    } catch (_: CheckedLongOverflowException) {
        null
    }

    private fun liveExtent(strip: Strip, session: PropagationSession): Long {
        var hi = Long.MIN_VALUE
        var lo = Long.MAX_VALUE
        for (k in strip.across.indices) {
            val d = session.intDomain(strip.across[k])
            val end = addExact(d.max, strip.acrossSizes[k])
            if (end > hi) hi = end
            if (d.min < lo) lo = d.min
        }
        return subExact(hi, lo)
    }

    private fun reasonOf(strip: Strip, session: PropagationSession): IntArray {
        val seen = IntHashSet()
        val lits = IntArrayList()
        fun add(lit: Int) {
            if (seen.add(lit)) lits.add(lit)
        }
        for (v in strip.starts) add(session.boundGeLit(v, session.intDomain(v).min, positive = false))
        for (v in strip.across) {
            val d = session.intDomain(v)
            add(session.boundGeLit(v, d.min, positive = false))
            add(session.boundLeLit(v, d.max, positive = false))
        }
        return lits.toIntArray()
    }

    private suspend fun SequenceScope<Unit>.tick() {
        if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
    }

    private suspend fun SequenceScope<Unit>.buildStrips(): List<Strip> {
        var scheduling = false
        for (f in problem.factors) {
            tick()
            if (f is Cumulative || f is Diffn) {
                scheduling = true
                break
            }
        }
        if (!scheduling) return emptyList()
        val links = prepareMakespanLinks(problem)
        val offsets = with(links) { offsetsTo(objectiveVar, makespanLinkRounds) }
        val out = ArrayList<Strip>()
        for (view in prepareSchedulingViews(problem)) {
            cumulativeStrip(view, offsets)?.let(out::add)
        }
        for (f in problem.factors) {
            tick()
            if (f !is Diffn || f.widthVars != null || f.heightVars != null) continue
            diffnStrip(f.xs, f.widths, f.ys, f.heights, offsets)?.let(out::add)
            diffnStrip(f.ys, f.heights, f.xs, f.widths, offsets)?.let(out::add)
        }
        return out
    }

    private fun objectiveOffset(offsets: MutableIntLongMap, start: Int): Long =
        if (problem.intBounds.hasLower(start)) offsets.getOrDefault(start, Long.MIN_VALUE) else Long.MIN_VALUE

    private suspend fun SequenceScope<Unit>.cumulativeStrip(view: SchedulingView, offsets: MutableIntLongMap): Strip? {
        val starts = IntArrayList()
        val durations = LongArrayList()
        val demands = LongArrayList()
        for (i in view.starts.indices) {
            tick()
            val dur = view.durations[i]
            val dem = view.resources[i]
            if (dur <= 0L || dem <= 0L || objectiveOffset(offsets, view.starts[i]) < dur) continue
            starts.add(view.starts[i])
            durations.add(dur)
            demands.add(dem)
        }
        if (starts.isEmpty()) return null
        return Strip(starts.toIntArray(), durations.toLongArray(), demands.toLongArray(), view.capacity,
            emptyIntArray(), emptyLongArray())
    }

    private suspend fun SequenceScope<Unit>.diffnStrip(
        coords: IntArray,
        sizes: LongArray,
        across: IntArray,
        acrossSizes: LongArray,
        offsets: MutableIntLongMap,
    ): Strip? {
        val starts = IntArrayList()
        val durations = LongArrayList()
        val demands = LongArrayList()
        val perpendicular = IntArrayList()
        val tails = LongArrayList()
        var unitHeight = true
        for (i in coords.indices) {
            tick()
            val duration = sizes[i]
            val offset = objectiveOffset(offsets, coords[i])
            if (duration <= 0L || acrossSizes[i] <= 0L || offset < duration) continue
            if (!problem.intBounds.hasLower(across[i]) || !problem.intBounds.hasUpper(across[i])) continue
            starts.add(coords[i])
            durations.add(duration)
            demands.add(acrossSizes[i])
            perpendicular.add(across[i])
            tails.add(offset - duration)
            unitHeight = unitHeight && acrossSizes[i] == 1L
        }
        if (starts.isEmpty()) return null
        val durationArray = durations.toLongArray()
        val demandArray = demands.toLongArray()
        val laneJobs = if (unitHeight) groupLaneJobs(durationArray, tails.toLongArray()) else emptyList()
        return Strip(starts.toIntArray(), durationArray, demandArray, 0L,
            perpendicular.toIntArray(), demandArray, laneJobs)
    }

    private suspend fun SequenceScope<Unit>.groupLaneJobs(durations: LongArray, tails: LongArray): List<LaneJobs> {
        val groups = LinkedHashMap<Long, IntArrayList>()
        for (i in durations.indices) {
            tick()
            // The area bound already covers the zero-tail threshold for unit durations.
            if (durations[i] == 1L && tails[i] == 0L) continue
            groups.getOrPut(durations[i]) { IntArrayList() }.add(i)
        }
        return groups.map { (duration, jobs) ->
            tick()
            LaneJobs(duration, jobs.toIntArray(), tails)
        }
    }
}

private fun windowFloor(release: Long, tail: Long, duration: Long, waves: Long): Long = try {
    addExact(addExact(release, mulExact(duration, waves)), tail)
} catch (_: CheckedLongOverflowException) {
    Long.MIN_VALUE
}

// `objective ≥ value ∨ reason` holds at every solution. The reason allocates bound atoms, so it is built on first
// read from the bounds at that time, and a caller reads it before those bounds move.
@InternalKlauseApi
class StripEnergyFloor(val value: Long, val fromWholeJobs: Boolean, explain: () -> IntArray) {
    val reason: IntArray by lazy(LazyThreadSafetyMode.NONE, explain)
}
