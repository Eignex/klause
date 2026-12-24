package com.eignex.klause.backtrack

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test

@RunWith(Parameterized::class)
class ClauseDbArithmeticRankingTest(private val cap: Int, private val integer: Boolean) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "cap={0}, integer={1}")
        fun parameters(): List<Array<Any>> = listOf(
            arrayOf<Any>(4_000, false), arrayOf<Any>(4_000, true),
            arrayOf<Any>(20_000, false), arrayOf<Any>(20_000, true),
        )
    }

    @Test
    fun `production caps should rank arithmetic rows with local clauses`() {
        arithmeticRankingScenario(cap, integer, randomSeed = 0L)
    }
}
