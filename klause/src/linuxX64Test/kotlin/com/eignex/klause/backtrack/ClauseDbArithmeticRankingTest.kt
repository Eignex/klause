package com.eignex.klause.backtrack

import kotlin.test.Test

internal class ClauseDbArithmeticRankingTest {

    @Test
    @Suppress("FunctionNaming") // Native platform tests follow the common test naming convention.
    internal fun `production caps should rank arithmetic rows with local clauses`() {
        for ((cap, integer) in listOf(4_000 to false, 4_000 to true, 20_000 to false, 20_000 to true)) {
            arithmeticRankingScenario(cap, integer, randomSeed = null)
        }
    }
}
