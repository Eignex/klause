package com.eignex.klause.cli

import com.eignex.klause.cli.mode.SmtSessionOutput
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.util.numbers.BigFraction
import kotlin.test.assertIs

// Accepts every arithmetic incumbent and keeps it with the terminal callbacks, which `delegate` does not receive.
// Every other callback still reaches `delegate`.
internal open class RecordingOutput(delegate: OutputProtocol = SmtSessionOutput()) : OutputProtocol by delegate {
    val incumbents = mutableListOf<Pair<String, SourceValue>>()
    var sourceResult: SourceExecutionResult? = null
        private set
    var verdictContext: VerdictContext? = null
        private set
    var verdict: Verdict? = null
        private set

    val rationalIncumbents: List<Pair<String, BigFraction>>
        get() = incumbents.map { (rendered, objective) -> rendered to assertIs<SourceValue.Rational>(objective).value }

    override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean =
        incumbents.add(rendered to objective)

    override fun onLinearSourceResult(result: SourceExecutionResult) {
        sourceResult = result
    }

    override fun onVerdictContext(context: VerdictContext) {
        verdictContext = context
    }

    override fun onComplete(verdict: Verdict) {
        this.verdict = verdict
    }
}
