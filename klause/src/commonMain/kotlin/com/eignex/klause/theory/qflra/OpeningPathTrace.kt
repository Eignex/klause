package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.util.numbers.BigFraction

internal class OpeningPathTrace {
    private class Work {
        var queries = 0
        var nanos = 0L
        var pivots = 0L
        var refactors = 0L
        var basisWork = 0L
        var work = 0L

        fun record(metrics: LpSolveMetrics, elapsed: Long, builds: Int) {
            queries++
            nanos += elapsed
            pivots += metrics.pivots
            refactors += builds
            basisWork += metrics.basisBuildWork
            work += metrics.workOps
        }

        fun report(scope: String) {
            println(
                "; LPOPEN_PATH|kind=total|scope=$scope|queries=$queries|ns=$nanos|pivots=$pivots" +
                    "|refactors=$refactors|basisWork=$basisWork|work=$work",
            )
        }
    }

    private val root = Work()
    private val later = Work()
    private var pointCaptures = 0
    private var hintConsultations = 0
    private var assignments = 0

    @Suppress("LongParameterList")
    fun query(
        depth: Int,
        claim: String,
        result: CertifiedLpResult?,
        metrics: LpSolveMetrics,
        nanos: Long,
        booleans: IntArray,
    ) {
        val builds = metrics.initialRefactorizations + metrics.warmStartRefactorizations +
            metrics.singularRecoveryRefactorizations + metrics.updateLimitRefactorizations +
            metrics.backendRequestedRefactorizations + metrics.reconcileRecoveryRefactorizations +
            metrics.numericalRecoveryRefactorizations + metrics.primalRefactorizations
        val work = if (depth == 0) root else later
        work.record(metrics, nanos, builds)
        val serial = root.queries + later.queries
        if (serial > 32) return
        val float = result?.float
        val point = result?.exactPrimal
        println(
            "; LPOPEN_PATH|kind=query|n=$serial|depth=$depth|claim=$claim|ns=$nanos|pivots=${metrics.pivots}" +
                "|fpivots=${float?.pivots}|refactors=$builds|frefactors=${float?.refactorizations}" +
                "|basisWork=${metrics.basisBuildWork}|work=${metrics.workOps}|indexed=${metrics.dualLeavingIndexedSelections}" +
                "|bound=${result?.lowerBound}|verdict=${result?.verdict?.name}|point=${point?.hashCode()}" +
                "|basis=${float?.basis?.basicVars?.contentHashCode()}|bools=${booleans.contentHashCode()}",
        )
        if (serial <= 4 && point != null) {
            println("; LPOPEN_PATH|kind=coordinates|n=$serial|values=${point.joinToString(",")}")
        }
        if (serial == 1) {
            println("; LPOPEN_PATH|kind=rootBooleans|values=${booleans.joinToString(",")}")
        }
    }

    fun capture(point: List<BigFraction>, depth: Int, source: Boolean, reused: Boolean) {
        val serial = ++pointCaptures
        if (serial > 160) return
        println(
            "; LPOPEN_PATH|kind=capture|n=$serial|depth=$depth|query=${root.queries + later.queries}" +
                "|source=$source|reused=$reused|point=${point.hashCode()}",
        )
    }

    fun hint(variable: Int, value: Boolean?, available: Boolean, source: Boolean) {
        val serial = ++hintConsultations
        if (serial > 160) return
        println(
            "; LPOPEN_PATH|kind=hint|n=$serial|variable=$variable|value=$value|available=$available" +
                "|source=$source|capture=$pointCaptures|query=${root.queries + later.queries}",
        )
    }

    fun close() {
        root.report("root")
        later.report("advance")
    }

    fun assignment(literal: Int, depth: Int) {
        val serial = ++assignments
        if (serial > 512) return
        println("; LPOPEN_PATH|kind=assignment|n=$serial|literal=$literal|depth=$depth")
    }
}
