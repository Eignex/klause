package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPivotObserver
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.TableauCutSolver
import com.eignex.klause.util.ExecutionControl
import kotlin.time.TimeSource

internal interface RootOpeningLpObserver {
    val openingLpTrace: RootOpeningLpTrace
}

internal class RootOpeningLpTrace : LpPivotObserver {
    private val samples = ArrayList<PivotSample>()
    private var opened = false
    private var completed = false
    private var instrumented = false
    private var clockMillis = -1L
    private var stop = 0L
    private var stopInQuery = false
    private var started: TimeSource.Monotonic.ValueTimeMark? = null
    private var queryNanos = -1L
    private var workLimit = -1L
    private var returned = false
    private var optimal = false
    private var termination = -1L
    private var columns = -1L
    private var rows = -1L
    private var matrixHash = 0L
    private var boundsHash = 0L
    private var objectiveHash = 0L
    private var finalWork = -1L
    private var finalPivots = -1L
    private var pivotCount = 0
    private var pivotHash = 1L

    fun observeClock(clock: ExecutionControl, millis: Long): ExecutionControl {
        if (completed) return clock
        if (clockMillis < 0L) clockMillis = millis
        return object : ExecutionControl() {
            override fun deadline() = clock.deadline()
            override fun isCancelled(): Boolean {
                val stopped = clock()
                if (stopped) observeStop(1L)
                return stopped
            }
        }
    }

    fun observeStop(reason: Long) {
        if (!completed && stop == 0L) {
            stop = reason
            stopInQuery = opened
        }
    }

    fun begin(solver: TableauCutSolver, workLimit: Long): Boolean {
        if (opened) return false
        opened = true
        this.workLimit = workLimit
        if (solver is RevisedSimplex) {
            instrumented = true
            solver.diagnosticOpeningPivots = this
        }
        started = TimeSource.Monotonic.markNow()
        return true
    }

    override fun onPivot(row: Int, entering: Int, leaving: Int, leavingStatus: Int, work: Long) {
        pivotHash = mix(mix(mix(mix(pivotHash, row.toLong()), entering.toLong()), leaving.toLong()), leavingStatus.toLong())
        pivotCount++
        if (pivotCount <= 128 || (pivotCount <= 4096 && pivotCount % 32 == 0)) {
            samples.add(PivotSample(pivotCount, pivotHash, work))
        }
    }

    fun finish(model: LpModel, solver: TableauCutSolver, result: FloatLpResult?) {
        completed = true
        queryNanos = started?.elapsedNow()?.inWholeNanoseconds ?: -1L
        returned = result != null
        optimal = result?.optimal == true
        (solver as? RevisedSimplex)?.diagnosticOpeningPivots = null
        termination = solver.lastTermination?.ordinal?.toLong() ?: -1L
        val metrics = solver.lastMetrics
        finalWork = metrics.workOps
        finalPivots = metrics.pivots.toLong()
        columns = model.n.toLong()
        rows = model.m.toLong()
        matrixHash = mix(columns, rows)
        objectiveHash = model.objConstantD.toRawBits()
        boundsHash = 1L
        for (i in 0 until model.m) boundsHash = mix(boundsHash, model.rhsD(i).toRawBits())
        for (j in 0 until model.numVars) {
            matrixHash = mix(matrixHash, j.toLong())
            if (j < model.n) {
                model.forEachInColumnD(j) { row, value ->
                    matrixHash = mix(mix(matrixHash, row.toLong()), value.toRawBits())
                }
                boundsHash = mix(boundsHash, model.loShiftD(j).toRawBits())
            }
            objectiveHash = mix(objectiveHash, model.costD(j).toRawBits())
            val lower = model.hasFiniteLower(j)
            val upper = model.hasFiniteUpper(j)
            boundsHash = mix(boundsHash, (if (lower) 1L else 0L) + (if (upper) 2L else 0L))
            if (lower) boundsHash = mix(boundsHash, model.lowerD(j).toRawBits())
            if (upper) boundsHash = mix(boundsHash, model.upperD(j).toRawBits())
        }
    }

    fun record(output: MutableMap<String, Long>) {
        output["rootOpeningCaptured"] = if (completed) 1L else 0L
        output["rootOpeningPivotObserver"] = if (instrumented) 1L else 0L
        output["rootOpeningMillis"] = clockMillis
        output["rootOpeningQueryNanos"] = queryNanos
        output["rootOpeningWorkLimit"] = workLimit
        output["rootOpeningReturned"] = if (returned) 1L else 0L
        output["rootOpeningOptimal"] = if (optimal) 1L else 0L
        output["rootOpeningStop"] = stop
        output["rootOpeningStopInQuery"] = if (stopInQuery) 1L else 0L
        output["rootOpeningTermination"] = termination
        output["rootOpeningColumns"] = columns
        output["rootOpeningRows"] = rows
        output["rootOpeningMatrixHash"] = matrixHash
        output["rootOpeningBoundsHash"] = boundsHash
        output["rootOpeningObjectiveHash"] = objectiveHash
        output["rootOpeningFinalWork"] = finalWork
        output["rootOpeningFinalPivots"] = finalPivots
        output["rootOpeningPivotEvents"] = pivotCount.toLong()
        output["rootOpeningPivotHash"] = pivotHash
        output["rootOpeningSamples"] = samples.size.toLong()
        for ((i, sample) in samples.withIndex()) {
            val prefix = "rootOpeningSample$i"
            output[prefix + "Ordinal"] = sample.ordinal.toLong()
            output[prefix + "Hash"] = sample.hash
            output[prefix + "Work"] = sample.work
        }
    }

    private fun mix(hash: Long, value: Long): Long = (hash xor value) * 1_099_511_628_211L

    private data class PivotSample(val ordinal: Int, val hash: Long, val work: Long)
}
