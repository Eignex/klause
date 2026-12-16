package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.PooledGuidanceKind
import com.eignex.klause.backtrack.PooledGuidanceObservation
import com.eignex.klause.backtrack.PooledGuidanceObserver
import com.eignex.klause.lp.bounding.LpRootPointObserver
import com.eignex.klause.lp.engine.LpQueryObservation
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision

internal class PortfolioBranchTrace(
    seed: Long,
    private val emit: (SearchEvent) -> Unit,
) {
    private val decisions = arrayOfNulls<SearchDecision>(65_536)
    private val levels = IntArray(decisions.size)
    private val positions = IntArray(decisions.size)
    private val metadata = ArrayList<String>()
    private val owners = ArrayList<Any>()
    private var sequence = 0
    private var count = 0
    private var queries = 0
    private var omitted = 0
    private var lastCutoff: Long? = null
    private var lastVersion: Long? = null

    init {
        record("seed $seed")
    }

    fun observer(delegate: SearchBranchAttemptObserver?): SearchBranchAttemptObserver {
        val guidance = delegate as? PooledGuidanceObserver
        val observer = object : PooledGuidanceObserver {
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
            object : PooledGuidanceObserver by observer, LpRootPointObserver by delegate {}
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
        val view = model.doubleView
        val basis = query.captureBasis()
        val knownOwner = owners.indexOfFirst { it === query.owner }
        val owner = if (knownOwner >= 0) knownOwner else owners.size.also { owners.add(query.owner) }
        val shape = if (view == null) {
            listOf(model.csc.colPtr.contentHashCode(), model.csc.rowIdx.contentHashCode(),
                model.csc.colVal.contentHashCode(), model.rhs.contentHashCode(), model.cost.contentHashCode(),
                model.upper.contentHashCode(), model.hasUpper.contentHashCode(), model.loShift.contentHashCode())
        } else {
            listOf(view.colPtr.contentHashCode(), view.rowIdx.contentHashCode(), view.colVal.contentHashCode(),
                view.rhs.contentHashCode(), view.cost.contentHashCode(), view.upper.contentHashCode(),
                view.hasUpper.contentHashCode(), view.loShift.contentHashCode())
        }
        val basisStatus = basis?.status?.fold(1) { digest, status -> 31 * digest + status.ordinal }
        record("query $owner ${query.sequence} ${query.route} ${query.retained}" +
            " ${query.workLimit} ${query.iterationLimit} ${query.pricing.tieSeed}" +
            " ${model.n} ${model.m} ${model.objConstantD.toBits()} ${shape.joinToString(":")}" +
            " ${basis?.basicVars?.contentHashCode()} $basisStatus")
    }

    fun enter(segment: Long) = record("segment $segment")

    fun incumbent(value: Double) {
        record("incumbent ${value.toBits()}")
    }

    private fun record(text: String) {
        val position = sequence++
        if (metadata.size < 4096) metadata.add("$position $text") else omitted++
    }

    fun emitJournal() {
        emit(SearchEvent.PortfolioDiagnostic(PortfolioEvent.BranchJournalEnd(count, metadata.size, omitted)))
        for (start in 0 until count step 64) {
            val rows = (start until minOf(start + 64, count)).joinToString("|") { index ->
                "${positions[index]} branch ${levels[index]} ${decisions[index]}"
            }
            emit(SearchEvent.PortfolioDiagnostic(PortfolioEvent.BranchJournal(rows)))
        }
        for (batch in metadata.chunked(64)) {
            emit(SearchEvent.PortfolioDiagnostic(PortfolioEvent.BranchJournal(batch.joinToString("|"))))
        }
    }
}
