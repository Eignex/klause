package com.eignex.klause.bound

import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.relaxation.MakespanLinks
import com.eignex.klause.lp.relaxation.SchedulingView
import com.eignex.klause.lp.relaxation.energeticRhs
import com.eignex.klause.lp.relaxation.prepareMakespanLinks
import com.eignex.klause.lp.relaxation.prepareSchedulingViews
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.CONSTRUCTION_BATCH_SIZE
import com.eignex.klause.util.ExecutionControl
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

/**
 * Tasks proven to end by the minimized objective `o` ([MakespanLinks.offsetsTo] gives `o ≥ s + d`) need room
 * for their energy before it (Baptiste, Le Pape and Nuijten, *Constraint-Based Scheduling*, Springer
 * 2001, https://doi.org/10.1007/978-1-4615-1479-4). For every left edge `t1`,
 * `cap·o ≥ cap·t1 + Σ rᵢ·clamp(estᵢ + dᵢ − t1, 0, dᵢ)`, and `o ≥ ⌈rhs / cap⌉` since `o` is integral. A resource
 * is a cumulative, or a constant-size diffn projected onto either axis with its perpendicular extent as
 * capacity. Starts the model leaves open below, and perpendicular coordinates open on either side, are skipped:
 * a search-box endpoint states no schedule or packing limit.
 */
internal class StripEnergyMakespanBound(
    private val problem: Problem,
    val objectiveVar: Int,
    deferred: Boolean = false,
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

    private class LaneJobs(val duration: Long, val jobs: IntArray, val tails: LongArray) {
        val tailThresholds = LongArray(jobs.size) { tails[jobs[it]] }.apply { sortDescending() }

        fun floor(est: LongArray, lanes: Long, cancellation: ExecutionControl): Long {
            if (lanes >= jobs.size.toLong()) {
                return jobs.maxOf { windowFloor(est[it], tails[it], duration, waves = 1L) }
            }
            val releaseOrder = argsortBy(jobs.size) { left, right -> est[jobs[right]].compareTo(est[jobs[left]]) }
            var best = Long.MIN_VALUE
            var visits = 0
            for (i in tailThresholds.indices) {
                val tail = tailThresholds[i]
                if (i > 0 && tail == tailThresholds[i - 1]) continue
                var count = 0L
                for (index in releaseOrder) {
                    if (++visits % CONSTRUCTION_BATCH_SIZE == 0 && cancellation()) return best
                    val job = jobs[index]
                    if (tails[job] < tail) continue
                    // Lower releases with the same number of waves cannot improve the floor.
                    if (count % lanes == 0L) {
                        best = maxOf(best, windowFloor(est[job], tail, duration, count / lanes + 1L))
                    }
                    count++
                }
            }
            return best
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
    fun floor(session: PropagationSession, cancellation: ExecutionControl = ExecutionControl.Never): StripEnergyFloor? {
        var best: Strip? = null
        var bestValue = Long.MIN_VALUE
        var wholeJobs = false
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
                if (cancellation()) break
                val roundedFloor = group.floor(est, cap, cancellation)
                if (roundedFloor > bestValue) {
                    best = strip
                    bestValue = roundedFloor
                    wholeJobs = true
                }
            }
        }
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
        val offsets = with(links) { offsetsTo(objectiveVar) }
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
internal class StripEnergyFloor(val value: Long, val fromWholeJobs: Boolean, explain: () -> IntArray) {
    val reason: IntArray by lazy(LazyThreadSafetyMode.NONE, explain)
}
