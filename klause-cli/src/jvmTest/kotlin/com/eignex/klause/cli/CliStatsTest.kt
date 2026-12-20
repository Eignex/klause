package com.eignex.klause.cli
import com.eignex.klause.cli.stats.lpStatPairs
import com.eignex.klause.cli.stats.lsStatPairs
import com.eignex.klause.cli.stats.openTheoryStatPairs
import com.eignex.klause.cli.stats.portfolioStatPairs
import com.eignex.klause.cli.stats.presolveStatPairs
import com.eignex.klause.cli.stats.searchStatPairs
import com.eignex.klause.solver.result.ArmFailure
import com.eignex.klause.solver.result.ArmSchedule
import com.eignex.klause.solver.result.CoreGuidedStats
import com.eignex.klause.solver.result.LocalSearchStats
import com.eignex.klause.solver.result.LpStats
import com.eignex.klause.solver.result.OpenTheoryWorkStats
import com.eignex.klause.solver.result.PortfolioStats
import com.eignex.klause.solver.result.PresolveStats
import com.eignex.klause.solver.result.RunStats
import com.eignex.klause.solver.result.SearchStats
import com.eignex.klause.solver.result.SmtStats
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.SourceLpWorkStats
import com.eignex.kumulant.stat.summary.SumResult
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class CliStatsTest {
    @Test
    fun `core continuation telemetry should combine grants and retain the largest allowance`() {
        val first = SolveStats(coreGuided = CoreGuidedStats(1, 2, parseBigInt("1"), null, 2_000L, 1L))
        val second = SolveStats(coreGuided = CoreGuidedStats(2, 3, parseBigInt("2"), null, 30_000L, 2L))

        val pairs = searchStatPairs(first.mergedWith(second)).toMap()

        assertEquals("3", pairs["coreGuidedContinuationGrants"])
        assertEquals("30000", pairs["coreGuidedActiveMillisLimit"])
        assertEquals("2", pairs["coreGuidedLowerBound"])
    }

    @Test
    fun `core bounds should preserve exact integers when worker snapshots combine`() {
        val first = SolveStats(coreGuided = CoreGuidedStats(1, 2, parseBigInt("9007199254740993")))
        val second = SolveStats(coreGuided = CoreGuidedStats(2, 3, parseBigInt("9007199254740995")))

        val pairs = searchStatPairs(first.mergedWith(second)).toMap()

        assertEquals("9007199254740995", pairs["coreGuidedLowerBound"])
        assertEquals("3", pairs["coreGuidedCores"])
        assertEquals("3", pairs["coreGuidedLargestCore"])
    }

    @Test
    fun `presolve stats should report fired passes and the constraint drop under presolve-prefixed keys`() {
        val stats = SolveStats(
            run = RunStats(backend = "backtrack"),
            presolve = PresolveStats(passes = listOf("strengthen", "affine"), constraintsRemoved = 3),
        )
        val pairs = presolveStatPairs(stats)
        val m = pairs.toMap()
        assertEquals("strengthen,affine", m["presolvePasses"])
        assertEquals("3", m["presolveConstraintsRemoved"])
        for ((k, _) in pairs) assertTrue(k.startsWith("presolve"), "key not presolve-prefixed: $k")
    }

    @Test
    fun `LP stats should derive the bound-pruned split and rates`() {
        val stats = SolveStats(
            run = RunStats(backend = "backtrack"),
            lp = LpStats(
                solves = SumResult(8.0),
                pruned = SumResult(5.0),
                infeasible = SumResult(2.0),
                pivots = SumResult(20.0),
                workOps = SumResult(63.0),
                nodePasses = SumResult(3.0),
                rootBound = 12.5,
            ),
        )
        val m = lpStatPairs(stats).toMap()
        assertEquals("8", m["lpSolves"])
        assertEquals("5", m["lpPruned"])
        assertEquals("2", m["lpInfeasible"])
        assertEquals("3", m["lpBoundPruned"]) // 5 - 2
        assertEquals("0.625", m["lpPruneRate"]) // 5 / 8
        assertEquals("2.5", m["lpPivotsPerSolve"]) // 20 / 8
        assertEquals("21", m["lpWorkOpsPerNode"]) // 63 / 3
        assertEquals("12.5", m["lpRootBound"])
    }

    @Test
    fun `continuous root statistics should preserve the complete floating bound`() {
        for (bound in listOf(0.123456789, -0.123456789, 9007199254740994.0, Double.MAX_VALUE)) {
            val stats = SolveStats(
                run = RunStats(backend = "backtrack"),
                lp = LpStats(solves = SumResult(1.0), rootBound = bound),
            )

            val published = lpStatPairs(stats).toMap().getValue("lpRootBound")

            assertEquals(bound, published.toDouble())
        }
    }

    @Test
    fun `ls stats should derive move rates and the incumbent`() {
        val stats = SolveStats(
            run = RunStats(backend = "ls", wallMs = 2000L),
            search = SearchStats(restarts = SumResult(5.0)),
            ls = LocalSearchStats(
                moves = SumResult(1000.0),
                stalls = SumResult(3.0),
                timeToBestMs = 500L,
                incumbentObjective = 12.0,
                incumbentViolation = 0.0,
            ),
        )
        val m = lsStatPairs(stats, solveTimeMs = 2_000).toMap()
        assertEquals("1000", m["lsMoves"])
        assertEquals("5", m["lsRestarts"])
        assertEquals("3", m["lsStalls"])
        assertEquals("500", m["lsMovesPerSec"]) // 1000 / (2000ms = 2s)
        assertEquals("0.5", m["lsTimeToBest"])
        assertEquals("12.0", m["lsIncumbentObjective"])
        assertEquals("0", m["lsIncumbentViolation"])
    }

    @Test
    fun `incumbent statistics should preserve the complete floating objective`() {
        for (objective in listOf(1.4142135623730951, -1.4142135623730951, 1.0e-12, Double.MAX_VALUE)) {
            val stats = SolveStats(
                run = RunStats(backend = "ls"),
                ls = LocalSearchStats(incumbentObjective = objective),
            )

            val published = lsStatPairs(stats, solveTimeMs = 0).toMap().getValue("lsIncumbentObjective")

            assertEquals(objective, published.toDouble())
        }
    }

    @Test
    fun `infeasible ls run should report residual violation and no objective`() {
        val stats = SolveStats(
            run = RunStats(backend = "ls"),
            ls = LocalSearchStats(moves = SumResult(800.0), incumbentViolation = 7.0),
        )
        val m = lsStatPairs(stats, solveTimeMs = 0).toMap()
        assertEquals("7", m["lsIncumbentViolation"])
        assertTrue("lsIncumbentObjective" !in m)
        assertTrue("lsTimeToBest" !in m)
    }

    @Test
    fun `SMT stats should report source work without zero-denominator rates`() {
        val stats = SolveStats(
            run = RunStats(backend = "exact-lira"),
            openTheory = OpenTheoryWorkStats(openTheoryChecks = 5),
            smt = SmtStats(sourceLp = SourceLpWorkStats(operations = 2, modeledWork = 7, floatWork = 3,
                boundCertificationWork = 11, conflictCertificationWork = 13)),
        )

        val pairs = openTheoryStatPairs(stats, solveTimeMs = 0).toMap()

        assertEquals("2", pairs["smtSourceLpOperations"])
        assertEquals("7", pairs["smtSourceLpModeledWork"])
        assertEquals("3", pairs["smtSourceLpFloatWork"])
        assertEquals("11", pairs["smtSourceLpBoundCertificationWork"])
        assertEquals("13", pairs["smtSourceLpConflictCertificationWork"])
        assertTrue("smtPrivateChecks" !in pairs)
        assertTrue("smtSimplexAttempts" !in pairs)
        assertEquals("5", pairs["smtTheoryChecks"])
        assertTrue("smtTheoryChecksPerSec" !in pairs)
        assertTrue("smtLiteralsPerExplainedConflict" !in pairs)
        assertTrue("smtWitnessAcceptance" !in pairs)
    }

    @Test
    fun `SMT check rate should use the whole solve duration`() {
        val stats = SolveStats(
            run = RunStats(backend = "exact-lira", wallMs = 10),
            openTheory = OpenTheoryWorkStats(openTheoryChecks = 100),
            smt = SmtStats(reductionRequests = 1),
        )

        val pairs = openTheoryStatPairs(stats, solveTimeMs = 1_000).toMap()

        assertEquals("100", pairs["smtTheoryChecksPerSec"])
    }

    @Test
    fun `the root coefficient spread should keep the magnitude of a small coefficient`() {
        val stats = SolveStats(
            run = RunStats(backend = "backtrack"),
            lp = LpStats(
                solves = SumResult(1.0),
                rootMatrixMinValue = 1.0e-7,
                rootMatrixMaxValue = 2.5e6,
                rootRowRatio = 1.0e9,
            ),
        )

        val m = lpStatPairs(stats).toMap()

        assertEquals("1.0E-7", m["lpRootMatrixMin"])
        assertEquals("2500000.0", m["lpRootMatrixMax"])
        assertEquals("1.0E9", m["lpRootRowRatio"])
    }

    @Test
    fun `portfolio pairs should report each arm with its schedule and credit`() {
        val credit = mapOf("ClauseUses" to 4.0)
        val arm = ArmSchedule(
            "bt-0",
            segments = 3,
            work = 15_000,
            millis = 1_200,
            meanReward = 0.5,
            failures = 0,
            credit = credit,
            maxMillis = 500,
            initializationMillis = 100,
            reseeds = 2,
            failure = ArmFailure(7, "IllegalStateException", "row \"R\"\n\t\\", "slice", 2, 30, "cause\r\nframe"),
        )
        val stats = SolveStats(
            portfolio = PortfolioStats(
                listOf(arm),
                reseedStaleThreshold = 4,
                baseSliceWork = 1_000L,
                maxSliceWork = 8_000L,
                sliceGrowth = 2.0,
            ),
        )

        val pairs = portfolioStatPairs(stats).toMap()

        assertEquals(
            "segments=3 work=15000 ms=1200 reward=0.5 failures=0 faults=0 maxMs=500 initMs=100 reseeds=2 " +
                "initWork=0 initCancelled=0 ClauseUses=4",
            pairs["arm.bt-0"],
        )
        assertEquals(
            "{\"armId\":7,\"phase\":\"slice\",\"segment\":2,\"work\":30,\"type\":\"IllegalStateException\"," +
                "\"message\":\"row \\\"R\\\"\\u000a\\u0009\\\\\",\"trace\":\"cause\\u000d\\u000aframe\"}",
            pairs["armFailure.bt-0"],
        )
        assertEquals("4", pairs["portfolioReseedStaleThreshold"])
        assertEquals("1000", pairs["portfolioBaseSliceWork"])
        assertEquals("8000", pairs["portfolioMaxSliceWork"])
        assertEquals("2.0", pairs["portfolioSliceGrowth"])
    }
}
