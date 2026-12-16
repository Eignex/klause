package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.LpBranchTraceObserver
import com.eignex.klause.backtrack.PooledGuidanceKind
import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.backtrack.PooledGuidanceObserver
import com.eignex.klause.lp.bounding.LpRootPointObserver
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.lp.engine.LpScalingView
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef

internal class PortfolioBranchTrace(
    seed: Long,
    private val emit: (SearchEvent) -> Unit,
) {
    private val decisions = arrayOfNulls<SearchDecision>(65_536)
    private val levels = IntArray(decisions.size)
    private val positions = IntArray(decisions.size)
    private val metadata = ArrayList<String>()
    private val owners = ArrayList<Any>()
    private val slices = ArrayList<SliceSnapshot>()
    private var sequence = 0
    private var count = 0
    private var queries = 0
    private var rootSolvers = 0
    private var rootRows = 0
    private var omitted = 0
    private var lastCutoff: Long? = null
    private var lastVersion: Long? = null

    init {
        record("seed $seed")
    }

    fun observer(delegate: SearchBranchAttemptObserver?): SearchBranchAttemptObserver {
        val guidance = delegate as? PooledGuidanceObserver
        val observer = object : LpBranchTraceObserver {
            override var traceSelection: Boolean = true
                private set

            override fun tracesScore(variable: Int): Boolean = variable == 25 || variable == 155

            override fun onScore(variable: Int, available: Boolean, value: Double, cost: Double, score: Double) {
                record("lp-score $variable $available $value $cost $score")
            }

            override fun onNomination(highestScore: VarRef?, nominated: VarRef?) {
                record("lp-nomination $highestScore $nominated")
            }

            override fun onSelection(guided: VarRef?, baseline: VarRef, selected: VarRef, replayed: Long?) {
                record("selection $guided $baseline $selected $replayed")
                traceSelection = false
            }

            override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                branch(decision, context.decisionLevel)
                delegate?.onAttempt(decision, context)
            }

            override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                branch(decision, -decisionLevel - 1)
                delegate?.onCommit(decision, decisionLevel)
            }

            override fun accepts(kind: PooledGuidanceKind): Boolean = kind == PooledGuidanceKind.IMPORT ||
                kind == PooledGuidanceKind.LOCAL || guidance?.accepts(kind) == true

            override fun onGuidance(observation: PooledGuidanceObservation) {
                if (guidance?.accepts(observation.kind) == true) guidance.onGuidance(observation)
                if (observation.kind == PooledGuidanceKind.IMPORT || observation.kind == PooledGuidanceKind.LOCAL) {
                    record("guidance ${observation.kind} ${observation.site} ${observation.version}" +
                        " ${observation.objective?.toBits()} ${observation.lastCutoff?.toBits()} ${observation.preferred}")
                }
            }
        }
        return if (delegate is LpRootPointObserver) {
            object : LpBranchTraceObserver by observer, LpRootPointObserver by delegate {}
        } else observer
    }

    private fun branch(decision: SearchDecision, level: Int) {
        val position = sequence++
        if (count == decisions.size) {
            omitted++
            return
        }
        decisions[count] = decision
        levels[count] = level
        positions[count] = position
        count++
    }

    fun cutoff(value: Double, version: Long) {
        val bits = value.toBits()
        if (bits != lastCutoff || version != lastVersion) {
            lastCutoff = bits
            lastVersion = version
            record("cutoff $bits $version")
        }
    }

    fun query(query: LpQueryObservation) {
        if (queries++ >= 256) {
            omitted++
            sequence++
            return
        }
        val model = query.model
        val basis = query.captureBasis()
        val knownOwner = owners.indexOfFirst { it === query.owner }
        val owner = if (knownOwner >= 0) knownOwner else owners.size.also { owners.add(query.owner) }
        val basisStatus = basis?.status?.fold(1) { digest, status -> 31 * digest + status.ordinal }
        record("query $owner ${query.sequence} ${query.route} ${query.retained}" +
            " ${query.workLimit} ${query.iterationLimit} ${query.pricing.tieSeed}" +
            " ${model.n} ${model.m} ${model.objConstantD.toBits()} ${fingerprint(model)}" +
            " ${basis?.basicVars?.contentHashCode()} $basisStatus")
    }

    fun openRootSimplex(model: LpModel, scaled: LpScalingView, workLimit: Long, pivotLimit: Int): ((String) -> Unit)? {
        if (slices.isNotEmpty()) return null
        val owner = rootSolvers++
        val matrix = listOf(scaled.colPtr.contentHashCode(), scaled.rowIdx.contentHashCode(),
            scaled.colVal.contentHashCode()).joinToString(":")
        val rhs = DoubleArray(scaled.m, scaled::rhsD).contentHashCode()
        val cost = DoubleArray(scaled.numVars, scaled::costD).contentHashCode()
        val lower = DoubleArray(scaled.numVars, scaled::lowerD).contentHashCode()
        val upper = DoubleArray(scaled.numVars, scaled::upperD).contentHashCode()
        record("root-lp $owner open $workLimit $pivotLimit ${model.n} ${model.m}" +
            " ${model.objConstantD.toBits()} ${fingerprint(model)}" +
            " ${scaled.version} $matrix $rhs:$cost:$lower:$upper")
        return { row ->
            if (slices.isEmpty()) {
                if (rootRows++ < 1024) record("root-lp $owner $row") else omitted++
            }
        }
    }

    private fun fingerprint(model: LpModel): String {
        val view = model.doubleView
        val shape = if (view == null) {
            listOf(model.csc.colPtr.contentHashCode(), model.csc.rowIdx.contentHashCode(),
                model.csc.colVal.contentHashCode(), model.rhs.contentHashCode(), model.cost.contentHashCode(),
                model.upper.contentHashCode(), model.hasUpper.contentHashCode(), model.loShift.contentHashCode())
        } else {
            listOf(view.colPtr.contentHashCode(), view.rowIdx.contentHashCode(), view.colVal.contentHashCode(),
                view.rhs.contentHashCode(), view.cost.contentHashCode(), view.upper.contentHashCode(),
                view.hasUpper.contentHashCode(), view.loShift.contentHashCode())
        }
        return shape.joinToString(":")
    }

    fun enter(segment: Long) = record("segment $segment")

    fun settle(segment: Long, stats: SolveStats, previous: SolveStats) {
        val position = sequence++
        if (slices.size < 32) slices.add(SliceSnapshot(position, segment, stats, previous)) else omitted++
    }

    fun incumbent(value: Double) {
        record("incumbent ${value.toBits()}")
    }

    private fun record(text: String) {
        val position = sequence++
        if (metadata.size < 4096) metadata.add("$position $text") else omitted++
    }

    fun emitJournal() {
        emit(SearchEvent.PortfolioDiagnostic(PortfolioEvent.BranchJournalEnd(count, metadata.size + slices.size, omitted)))
        for (start in 0 until count step 64) {
            val rows = (start until minOf(start + 64, count)).joinToString("|") { index ->
                "${positions[index]} branch ${levels[index]} ${decisions[index]}"
            }
            emit(SearchEvent.PortfolioDiagnostic(PortfolioEvent.BranchJournal(rows)))
        }
        for (batch in metadata.chunked(64)) {
            emit(SearchEvent.PortfolioDiagnostic(PortfolioEvent.BranchJournal(batch.joinToString("|"))))
        }
        for (slice in slices) {
            emit(SearchEvent.PortfolioDiagnostic(PortfolioEvent.BranchJournal(slice.render())))
        }
    }

    private data class SliceSnapshot(
        val position: Int,
        val segment: Long,
        val current: SolveStats,
        val previous: SolveStats,
    ) {
        fun render(): String = buildString {
            append("$position settled $segment")
            append(" nodes=${current.search.nodes.sum - previous.search.nodes.sum}")
            append(" propagation=${current.search.propagationWork.sum - previous.search.propagationWork.sum}")
            append(" rootOps=${current.lp.rootWorkOps.sum - previous.lp.rootWorkOps.sum}")
            append(" rootPivots=${current.lp.rootPivots.sum - previous.lp.rootPivots.sum}")
            append(" nodeOps=${current.lp.workOps.sum - previous.lp.workOps.sum}")
            append(" overhead=${current.lp.overheadOps.sum - previous.lp.overheadOps.sum}")
            for ((name, value) in current.lp.phases.entries.sortedBy { it.key }) {
                if (!name.endsWith("_ROOT")) continue
                val old = previous.lp.phases[name]
                val work = value.work - (old?.work ?: 0L)
                val calls = value.calls - (old?.calls ?: 0L)
                val pivots = value.pivots - (old?.pivots ?: 0L)
                val outcomes = value.outcomes.entries.sortedBy { it.key }.mapNotNull { (outcome, total) ->
                    val delta = total - (old?.outcomes?.get(outcome) ?: 0L)
                    if (delta == 0L) null else "$outcome=$delta"
                }
                if (work == 0L && calls == 0L && pivots == 0L && outcomes.isEmpty()) continue
                append(" $name:$work:$calls:$pivots")
                for (outcome in outcomes) append(",$outcome")
            }
        }
    }
}
