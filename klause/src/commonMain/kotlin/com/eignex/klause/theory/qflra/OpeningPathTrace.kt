package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactLpPremises
import com.eignex.klause.lp.engine.LpExactSupport
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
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
    private var refutations = 0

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

    @Suppress("LongParameterList")
    fun refutation(
        result: CertifiedLpResult,
        support: LpExactSupport?,
        margin: Boolean,
        depth: Int,
        booleans: IntArray,
        boundPremise: (Long) -> SearchAtomPremise,
    ) {
        val serial = ++refutations
        if (serial > 2) return
        val route = when {
            margin -> "margin"
            result.boundConflict != null -> "crossed"
            result.farkasRay != null -> "integer-ray"
            result.rationalConflict != null -> "rational-conflict"
            else -> "other"
        }
        val rational = result.rationalConflict
        val multipliers = rational?.rows?.indices?.joinToString(",") { i ->
            "${rational.rows[i]}:${rational.multipliers[i]}"
        }
        val integer = result.farkasRay?.let { ray ->
            ray.indices.asSequence().filter { ray[it] != 0L }.take(256).joinToString(",") { "$it:${ray[it]}" }
        }
        println(
            "; LPOPEN_PATH|kind=refutation|n=$serial|query=${root.queries + later.queries}|depth=$depth" +
                "|route=$route|rows=${support?.rows?.size}|sides=${support?.sides?.size}" +
                "|rational=$multipliers|integer=$integer|bools=${booleans.joinToString(",")}",
        )
        if (support == null) return
        for ((row, metadata) in support.rows.take(128)) {
            println(
                "; LPOPEN_PATH|kind=citedRow|n=$serial|row=$row|rhs=${support.state.model.rhs(row).value}" +
                    "|strict=${metadata.strict}|global=${metadata.global}|premise=${explicit(metadata.premises)}",
            )
        }
        for (cited in support.sides.take(128)) {
            val witness = cited.witness
            val source = if (witness != null && witness >= 0L) raw(boundPremise(witness)) else "root"
            println(
                "; LPOPEN_PATH|kind=citedSide|n=$serial|column=${cited.column}|upper=${cited.upper}" +
                    "|number=${cited.side.number.value}|strict=${cited.side.strict}|witness=$witness" +
                    "|source=$source|premise=${explicit(cited.side.premises)}",
            )
        }
    }

    fun explanation(explanation: SearchExplanation?) {
        if (refutations > 2) return
        println("; LPOPEN_PATH|kind=explanation|n=$refutations|clause=${explanation?.literals?.joinToString(",")}")
    }

    private fun explicit(premises: ExactLpPremises?): String = if (premises == null) "none" else
        premises.literalEntries().joinToString(",") + ":" +
            premises.boundEntries().joinToString(",") { "${it.variable}:${it.upper}:${it.threshold.value}" }

    private fun raw(premise: SearchAtomPremise): String {
        val remaining = ArrayDeque<SearchAtomPremise>()
        val recorded = ArrayList<String>()
        remaining.add(premise)
        var allowance = 128
        while (remaining.isNotEmpty() && allowance-- > 0) {
            when (val current = remaining.removeFirst()) {
                is SearchAtomPremise.Asserted ->
                    recorded += (current.decision as? SearchDecision.Bool)?.literal?.toString() ?: "theory"
                is SearchAtomPremise.All -> if (current.replay != null) recorded += "deferred"
                else remaining.addAll(current.premises.take(allowance))
                SearchAtomPremise.Unavailable -> recorded += "unavailable"
            }
        }
        if (remaining.isNotEmpty()) recorded += "truncated"
        return recorded.joinToString(",")
    }
}
