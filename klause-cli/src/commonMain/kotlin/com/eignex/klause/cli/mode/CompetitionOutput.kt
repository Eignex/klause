package com.eignex.klause.cli.mode

import com.eignex.klause.cli.output.BufferedBestOutput

internal class CompetitionOutput(
    streamFiniteWitness: Boolean = true,
    enumerate: Boolean = false,
) : BufferedBestOutput(enumerate, supportsOptimization = true, streamFiniteWitness = streamFiniteWitness) {
    // Clause-learning counters are irrelevant to the search shape reported here.
    override fun keepStat(key: String): Boolean = key !in OMITTED_KEYS

    private companion object {
        private val OMITTED_KEYS = setOf("learned", "relearned")
    }
}
