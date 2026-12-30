package com.eignex.klause.stats

import kotlin.test.Test
import kotlin.test.assertEquals

class LpStatsTest {
    @Test
    fun `basis verification merge should keep failed work and routes`() {
        val first = LpBasisVerificationStats(
            calls = 1L, factoryCalls = 1L, builds = 2L, restarts = 1L,
            work = mapOf("FACTOR" to 19L), allocation = mapOf("FACTOR" to 29L),
            declines = mapOf("WORK" to 1L), terminalDeclines = mapOf("FACTOR_WORK" to 1L), routes = mapOf("NODE" to 1L),
        )
        val second = LpBasisVerificationStats(
            calls = 1L, eligible = 1L, reuse = 1L, solves = 2L, checks = 3L,
            declines = mapOf("WORK" to 1L), terminalDeclines = mapOf("VERIFICATION_WORK" to 1L),
            work = mapOf("FACTOR" to 0L, "VERIFICATION" to 11L), routes = mapOf("COMPONENT" to 1L),
        )

        val combined = first.mergedWith(second)

        assertEquals(2L, combined.calls)
        assertEquals(2L, combined.builds)
        assertEquals(1L, combined.restarts)
        assertEquals(30L, combined.work.values.sum())
        assertEquals(29L, combined.allocation.values.sum())
        assertEquals(mapOf("WORK" to 2L), combined.declines)
        assertEquals(mapOf("FACTOR_WORK" to 1L, "VERIFICATION_WORK" to 1L), combined.terminalDeclines)
        assertEquals(mapOf("NODE" to 1L, "COMPONENT" to 1L), combined.routes)
    }

    @Test
    fun `solve stats sink merges attached LP collector with presolve LP stats`() {
        val emptySink = SolveStatsSink(backend = "cp")
        assertEquals(LpStats(), emptySink.snapshot().lp)

        val sink = SolveStatsSink(backend = "cp")
        sink.presolve = PresolveStats(lpStats = LpStats(rootBound = 2.0))
        sink.lpCollector = object : LpStatsCollector {
            override fun snapshot(): LpStats = LpStats(rootBound = 5.0)
        }

        assertEquals(5.0, sink.snapshot().lp.rootBound)
    }
}
