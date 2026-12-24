package com.eignex.klause.backtrack

import kotlin.test.Test

internal class ClauseDbRankingTest {
    @Test
    @Suppress("FunctionNaming") // Native platform tests follow the common test naming convention.
    internal fun `production caps should rank locals without a permanent floor`() {
        for ((cap, nativeSat) in listOf(4_000 to false, 4_000 to true, 20_000 to false, 20_000 to true)) {
            localRankingScenario(cap, nativeSat, randomSeed = null)
        }
    }
}
