package com.eignex.klause.lp.bounding

import com.eignex.klause.ir.Term
import com.eignex.klause.lp.cut.NumericalMpsCuts
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.propagation.PropagationSession
import kotlin.math.ceil
import kotlin.math.floor

// Observe the worker's existing work ledgers. The trace never extends a scope or grants work.
internal class NumericalCutScopeTrace(private val columns: IntArray) {
    private val sourceInts = columns.indices.filter { j ->
        columns[j] != NumericalMpsCuts.UNMAPPED_TERM && Term.isInt(columns[j])
    }.toIntArray()

    private class Work(val visits: Long, val decisions: Long, val propagation: Long, val lp: Long,
        val solves: Long, val models: Long) {
        fun since(start: Work): String =
            "${visits - start.visits}_${decisions - start.decisions}_${propagation - start.propagation}_" +
                "${lp - start.lp}_${solves - start.solves}_${models - start.models}"
    }

    private class Window(
        val id: Int,
        val depth: Int,
        val action: String,
        val bound: Double,
        val cutFree: Double,
        val intervals: LongArray?,
        val start: Work,
        var live: Boolean = true,
        var foundCrossing: Boolean = false,
        var foundReadCrossing: Boolean = false,
    )

    private val windows = ArrayList<Window>()
    private var attached: PropagationSession? = null
    private var sequence = 0
    private var visits = 0L
    private var models = 0L
    private var lastCutoff = Double.NaN
    private var lastCutoffVisit = 0L
    private var lastRead = Double.NaN
    private var arrivals = 0

    fun beforeNode(engine: LpEngine, session: PropagationSession, local: Double, external: Double, cutoff: Double) {
        attach(engine, session)
        visits++
        if (cutoff == lastCutoff) return
        lastCutoff = cutoff
        lastCutoffVisit = visits
        if (arrivals++ < MAX_ARRIVALS) {
            event(engine, "ARRIVAL", "N${visits}_D${session.decisionLevel}_L${bits(local)}" +
                "_E${bits(external)}_T${bits(cutoff)}")
        }
        observeCrossings(engine, session, cutoff, read = false)
    }

    fun incumbentRead(engine: LpEngine, session: PropagationSession, local: Double, external: Double, cutoff: Double) {
        attach(engine, session)
        if (cutoff == lastRead) return
        lastRead = cutoff
        if (arrivals++ < MAX_ARRIVALS) {
            event(engine, "READ", "N${visits}_D${session.decisionLevel}_L${bits(local)}" +
                "_E${bits(external)}_T${bits(cutoff)}")
        }
        observeCrossings(engine, session, cutoff, read = true)
    }

    private fun observeCrossings(engine: LpEngine, session: PropagationSession, cutoff: Double, read: Boolean) {
        for (window in windows) {
            val observed = if (read) window.foundReadCrossing else window.foundCrossing
            if (window.action != "OPEN" || observed || !cutoff.isFinite() || cutoff > window.bound) continue
            if (read) window.foundReadCrossing = true else window.foundCrossing = true
            val (premises, point) = compatibility(session, window.intervals)
            event(engine, if (read) "READ_CROSSING" else "CROSSING",
                "I${window.id}_N${visits}_D${session.decisionLevel}_T${bits(cutoff)}" +
                "_LIVE${if (window.live) 1 else 0}_BOX${if (premises) 1 else 0}_POINT${if (point) 1 else 0}" +
                "_BELOW${if (window.cutFree < cutoff) 1 else 0}")
        }
    }

    fun observeModel() {
        models++
    }

    @Suppress("LongParameterList")
    fun consultation(
        engine: LpEngine, depth: Int, cutoff: Double, baseline: Double, sourcePoint: Double,
        sourceBound: Double, selectedBound: Double, grant: Long, paid: Long, outcome: String,
    ) {
        event(engine, "CONSULTATION", "N${visits}_D${depth}_Z${visits - lastCutoffVisit}_T${bits(cutoff)}" +
            "_B${bits(baseline)}_P${bits(sourcePoint)}_U${bits(sourceBound)}_S${bits(selectedBound)}" +
            "_G${grant}_K${paid}_${outcome}")
    }

    @Suppress("LongParameterList")
    fun record(engine: LpEngine, session: PropagationSession, bound: Double, cutFree: Double,
        point: DoubleArray, action: String, receipt: String, paidWork: Long) {
        attach(engine, session)
        if (action == "OPEN") {
            val previous = windows.indexOfFirst { it.action == "OPEN" }
            if (previous >= 0) finish(engine, session, windows.removeAt(previous), "SUPERSEDED", session.decisionLevel)
        }
        val window = Window(++sequence, session.decisionLevel, action, bound, cutFree,
            if (action == "OPEN") intervals(session, point) else null, snapshot(engine, session))
        windows.add(window)
        event(engine, "PROOF", "I${window.id}_N${visits}_K${paidWork}_${action}_$receipt")
    }

    fun close(engine: LpEngine) {
        val session = attached ?: return
        for (window in windows) finish(engine, session, window, "RETIRED", session.decisionLevel)
        session.beforeTracePop = null
        windows.clear()
        attached = null
    }

    private fun attach(engine: LpEngine, session: PropagationSession) {
        if (attached === session) return
        close(engine)
        attached = session
        session.beforeTracePop = { level ->
            for (window in windows) {
                if (level < window.depth) finish(engine, session, window, "RETRACT", level)
            }
        }
    }

    private fun finish(engine: LpEngine, session: PropagationSession, window: Window, reason: String, level: Int) {
        if (!window.live) return
        window.live = false
        val work = snapshot(engine, session).since(window.start)
        event(engine, "WINDOW", "I${window.id}_${reason}_N${visits}_D${level}_W$work")
    }

    private fun snapshot(engine: LpEngine, session: PropagationSession): Work = Work(visits,
        engine.sink.search.nodes.read().sum.toLong(), session.work, engine.totalSolveWork(),
        engine.sink.lp.solves.read().sum.toLong(), models)

    private fun intervals(session: PropagationSession, point: DoubleArray): LongArray? {
        val out = LongArray(4 * sourceInts.size)
        for (i in sourceInts.indices) {
            val j = sourceInts[i]
            val value = point[j]
            if (!value.isFinite() || value < Long.MIN_VALUE.toDouble() || value >= Long.MAX_VALUE.toDouble()) return null
            val domain = session.intDomain(Term.intVar(columns[j]))
            out[4 * i] = domain.min
            out[4 * i + 1] = domain.max
            out[4 * i + 2] = floor(value).toLong()
            out[4 * i + 3] = ceil(value).toLong()
        }
        return out
    }

    private fun compatibility(session: PropagationSession, intervals: LongArray?): Pair<Boolean, Boolean> {
        if (intervals == null) return false to false
        var premises = true
        var point = true
        for (i in sourceInts.indices) {
            val domain = session.intDomain(Term.intVar(columns[sourceInts[i]]))
            val k = 4 * i
            premises = premises && domain.min >= intervals[k] && domain.max <= intervals[k + 1]
            point = point && domain.min <= intervals[k + 2] && domain.max >= intervals[k + 3]
        }
        return premises to point
    }

    private fun event(engine: LpEngine, stage: String, outcome: String) {
        engine.sink.lp.cutLifecycle.event(CutFamily.SOURCE_AGGREGATION, "FLOAT_SCOPE_$stage", outcome)
    }

    private fun bits(value: Double): String = value.toBits().toULong().toString(16)

    private companion object {
        const val MAX_ARRIVALS = 128
    }
}
