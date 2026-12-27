package com.eignex.klause.cli.mode

import com.eignex.klause.cli.output.BufferedBestOutput
import com.eignex.klause.cli.output.Verdict

internal class CompetitionOutput(
    override val streamFiniteWitness: Boolean = true,
    enumerate: Boolean = false,
) : BufferedBestOutput(streamEnumeratedWitness = enumerate) {
    override val commentPrefix: String = "c"
    override val streamObjective: Boolean = true

    override fun statusLine(verdict: Verdict): String = when (verdict) {
        Verdict.SATISFIABLE, Verdict.BEST_FOUND, Verdict.UNBOUNDED -> "s SATISFIABLE"
        Verdict.OPTIMAL -> "s OPTIMUM FOUND"
        Verdict.UNSATISFIABLE -> "s UNSATISFIABLE"
        Verdict.UNKNOWN -> "s UNKNOWN"
    }

    // Clause-learning counters are irrelevant to the search shape reported here.
    override fun keepStat(key: String): Boolean = key !in OMITTED_KEYS

    private companion object {
        private val OMITTED_KEYS = setOf("learned", "relearned")
    }
}
