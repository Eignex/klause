package com.eignex.klause.cli.driver

import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.nowMillis
import com.eignex.klause.portfolio.ArmFault
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.util.process.printErrorLine

internal fun describeEvent(e: SearchEvent, t: Long, worker: String? = null): String {
    val who = worker?.let { " $it" }.orEmpty()
    return when (e) {
        is SearchEvent.BacktrackIncomplete ->
            "[$t ms]$who incomplete optimization: path=${e.path} stop=${e.stopCause}"
        is SearchEvent.BacktrackComponentStop -> e.stop.let {
            "[$t ms]$who component terminal: origin=${it.site} firstStop=${it.stopCause} cancelled=${it.cancelled}" +
                " unresolved=${it.unresolvedCoverage} level=${it.decisionLevel} replayed=${e.replayed}"
        }
        is SearchEvent.Restart -> "[$t ms]$who restart #${e.index} after ${e.steps} decisions"
        is SearchEvent.LearnedDbSweep -> "[$t ms]$who learned-DB sweep: kept ${e.kept}, dropped ${e.dropped}"
        is SearchEvent.Incumbent -> "[$t ms]$who incumbent objective ${e.objective}"
        is SearchEvent.WorkerAdmission -> "admission ${e.recipe} admitted=${e.admitted} " +
            "selected=${e.selected}${e.role?.let { role -> " role=$role" }.orEmpty()} " +
            "${e.requirements} declines=${e.declines}"
        is SearchEvent.PortfolioDiagnostic -> "portfolio ${e.event}"
        is SearchEvent.CompanionComparison -> "companion $e"
    }
}

// Null when not verbose so the engines skip observation.
internal fun verboseListener(
    verbose: Boolean,
    emit: (String) -> Unit = ::printErrorLine,
    commentPrefix: String = "%",
): ((SearchEvent) -> Unit)? {
    if (!verbose) return null
    val log = cliLogger(verbose = true, emit = emit, commentPrefix = commentPrefix)
    val start = nowMillis()
    return { e -> log.v { describeEvent(e, nowMillis() - start) } }
}

// Printed whatever the verbosity: an arm claiming a result the model refutes is a configuration bug the
// run survives but nobody should miss.
internal fun warnPortfolioFault(fault: ArmFault, emit: (String) -> Unit = ::printErrorLine) {
    emit("% WARNING: portfolio arm ${fault.workerLabel} quarantined: ${fault.reason}")
}

// Workers run concurrently; the logger writes whole lines, which is the only shared state.
internal fun portfolioVerboseListener(
    verbose: Boolean,
    emit: (String) -> Unit = ::printErrorLine,
    commentPrefix: String = "%",
): ((String, SearchEvent) -> Unit)? {
    if (!verbose) return null
    val log = cliLogger(verbose = true, emit = emit, commentPrefix = commentPrefix)
    val start = nowMillis()
    return { worker, e -> log.v { describeEvent(e, nowMillis() - start, worker) } }
}
