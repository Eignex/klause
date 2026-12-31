package com.eignex.klause.stats

import com.eignex.kumulant.stat.summary.MaxResult
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.test.Test
import kotlin.test.assertEquals

class SolveStatsTest {

    @Test
    fun `merge should keep the lowest residual with its breakdown`() {
        val left = SolveStats(ls = LocalSearchStats(bestResidual = LocalSearchResidual(8, mapOf("Linear" to 8L))))
        val right = SolveStats(
            ls = LocalSearchStats(
                bestResidual = LocalSearchResidual(
                    3,
                    mapOf("Clause" to 3L),
                    listOf(LocalSearchResidualFactor(1, "Clause", 3, mapOf(2 to false), emptyMap())),
                ),
            ),
        )

        val merged = left.mergedWith(right)

        assertEquals(right.ls.bestResidual, merged.ls.bestResidual)
        assertEquals(right.ls.bestResidual, right.mergedWith(left).ls.bestResidual)
        assertEquals(right.ls.bestResidual, SolveStats.EMPTY.mergedWith(right).ls.bestResidual)
    }

    private fun stats(backend: String, nodes: Double, peak: Double, wallMs: Long) =
        SolveStats(
            run = RunStats(backend = backend, wallMs = wallMs),
            search = SearchStats(
                nodes = SumResult(nodes),
                peakDepth = MaxResult(peak),
            ),
        )
}
