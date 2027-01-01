package com.eignex.klause.cli.mode

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.output.BufferedBestOutput
import com.eignex.klause.cli.stats.StatFormat

@InternalKlauseApi
class CompetitionOutput(
    streamFiniteWitness: Boolean = true,
    enumerate: Boolean = false,
) : BufferedBestOutput(
    enumerate,
    supportsOptimization = true,
    streamFiniteWitness = streamFiniteWitness,
    statFormat = StatFormat.COMPETITION,
)
