package com.eignex.klause.portfolio

import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.kumulant.stat.summary.MaxResult
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class RewardLedgerTest {

    @Test
    fun `the same credit over more work should score lower`() {
        fun rewardFor(work: Long): Double {
            val ledger = RewardLedger(2)
            ledger.credit(0, Signal.Improvement, 4.0)
            ledger.settle(0, 100)
            ledger.credit(1, Signal.Improvement, 4.0)
            return ledger.settle(1, work)
        }

        assertTrue(rewardFor(400) < rewardFor(100))
    }

    @Test
    fun `credit posted to an idle arm should settle at its next segment`() {
        val ledger = RewardLedger(2)
        ledger.credit(0, Signal.Improvement, 4.0)
        ledger.settle(0, 100)
        ledger.credit(1, Signal.Improvement, 4.0)

        ledger.settle(0, 100)

        assertTrue(ledger.settle(1, 100) > 0.0)
    }

    @Test
    fun `an arm should not be scored on a signal it cannot earn`() {
        // Arm 0 is backtrack, arm 1 local search: only arm 1 can lower violation.
        val ledger = RewardLedger(2) { arm, signal -> signal != Signal.Violation || arm == 1 }
        ledger.credit(1, Signal.Violation, 0.5)
        ledger.settle(1, 100)
        ledger.credit(0, Signal.RootFixings, 3.0)

        assertEquals(1.0, ledger.settle(0, 100), 1e-9)
    }

    @Test
    fun `a new phase should forget the pooled rates`() {
        val ledger = RewardLedger(2)
        ledger.credit(0, Signal.Improvement, 1_000.0)
        ledger.settle(0, 100)

        ledger.resetPhase()
        ledger.credit(1, Signal.Improvement, 1.0)

        assertEquals(1.0, ledger.settle(1, 100), 1e-9)
    }

    private fun stats(rootFixed: Double = Double.NEGATIVE_INFINITY, violation: Double = Double.NaN) = SolveStats(
        search = SearchStats(rootFixed = MaxResult(rootFixed)),
        ls = LocalSearchStats(incumbentViolation = violation),
    )

    @Test
    fun `root fixings an arm already showed should earn nothing again`() {
        for (newSearch in listOf(false, true)) {
            val ledger = RewardLedger(1)
            val progress = ProgressCredit(1)
            progress.observe(ledger, 0, stats(rootFixed = 5.0))
            ledger.settle(0, 100)

            if (newSearch) progress.startSearch(0)
            progress.observe(ledger, 0, stats(rootFixed = 5.0))

            assertEquals(0.0, ledger.settle(0, 100), "newSearch=$newSearch")
        }
    }

    @Test
    fun `root fixings already reached by a peer should earn nothing for a later arm`() {
        val ledger = RewardLedger(2)
        val progress = ProgressCredit(2)
        progress.observe(ledger, 0, stats(rootFixed = 26.0))
        ledger.settle(0, 100)
        ledger.resetPhase()

        progress.observe(ledger, 1, stats(rootFixed = 26.0))
        assertEquals(0.0, ledger.settle(1, 100))

        progress.observe(ledger, 1, stats(rootFixed = 30.0))
        assertEquals(1.0, ledger.settle(1, 100), 1e-9)
    }

    @Test
    fun `a retained search should earn only subsequent clause growth`() {
        val ledger = RewardLedger(1)
        val progress = ProgressCredit(1)
        progress.observe(ledger, 0, SolveStats(search = SearchStats(glueClauses = SumResult(3.0))))
        ledger.settle(0, 100)

        progress.observe(ledger, 0, SolveStats(search = SearchStats(glueClauses = SumResult(5.0))))

        assertEquals(mapOf("Glue" to 2.0), ledger.pendingCreditOf(0))
    }

    @Test
    fun `a new search should preserve the record violation`() {
        val ledger = RewardLedger(1)
        val progress = ProgressCredit(1)
        progress.observe(ledger, 0, stats(violation = 8.0))
        ledger.settle(0, 100)

        progress.startSearch(0)
        progress.observe(ledger, 0, stats(violation = 2.0))

        assertEquals(mapOf("Violation" to 0.75), ledger.creditOf(0))
    }

    @Test
    fun `only lowering the record violation should earn credit`() {
        val ledger = RewardLedger(3)
        val progress = ProgressCredit(3)
        progress.observe(ledger, 0, stats(violation = 8.0))
        ledger.settle(0, 100)

        progress.observe(ledger, 1, stats(violation = 8.0))
        progress.observe(ledger, 2, stats(violation = 2.0))

        assertEquals(0.0, ledger.settle(1, 100))
        assertTrue(ledger.settle(2, 100) > 0.0)
    }

    @Test
    fun `a small violation reduction should earn less than a large one even without competing reductions`() {
        val ledger = RewardLedger(2)
        val progress = ProgressCredit(2)
        progress.observe(ledger, 0, stats(violation = 100.0))
        ledger.settle(0, 100)

        progress.observe(ledger, 1, stats(violation = 99.0))
        val small = ledger.settle(1, 100)
        progress.observe(ledger, 1, stats(violation = 9.0))
        val large = ledger.settle(1, 100)

        assertTrue(small > 0.0 && small < large)
    }

    @Test
    fun `withholding violation credit should ignore lower violation while keeping search progress`() {
        val ledger = RewardLedger(1)
        val progress = ProgressCredit(1)
        progress.observe(ledger, 0, stats(violation = 8.0))
        ledger.settle(0, 100)

        progress.observe(ledger, 0, stats(violation = 2.0), creditViolation = false)
        assertEquals(0.0, ledger.settle(0, 100))

        progress.observe(ledger, 0, stats(rootFixed = 4.0, violation = 1.0), creditViolation = false)
        assertEquals(1.0, ledger.settle(0, 100), 1e-9)
    }

    @Test
    fun `a branch and bound backend without CP diagnostics should not be penalized for Glue or RootFixings`() {
        val ledger = RewardLedger(2) { _, signal -> signal in SEARCH_SIGNALS || signal == Signal.Floor }
        val progress = ProgressCredit(2)

        progress.observe(
            ledger,
            0,
            SolveStats(
                run = RunStats(backend = "backtrack"),
                search = SearchStats(rootFixed = MaxResult(4.0), glueClauses = SumResult(12.0)),
            ),
        )
        ledger.settle(0, 100)

        progress.observe(ledger, 1, SolveStats(run = RunStats(backend = "bnb")))
        ledger.credit(1, Signal.Floor, 5.0)
        ledger.credit(1, Signal.Improvement, 1.0)

        assertEquals(1.0, ledger.settle(1, 100), 1e-9)
    }

    @Test
    fun `a branch and bound backend emitting root fixings or glue should receive normal credit`() {
        val ledger = RewardLedger(2) { _, signal -> signal in SEARCH_SIGNALS }
        val progress = ProgressCredit(2)

        progress.observe(ledger, 0, SolveStats(run = RunStats(backend = "bnb")))
        ledger.settle(0, 100)

        progress.observe(
            ledger,
            0,
            SolveStats(
                run = RunStats(backend = "bnb"),
                search = SearchStats(rootFixed = MaxResult(3.0), glueClauses = SumResult(2.0)),
            ),
        )

        assertEquals(1.0, ledger.settle(0, 100), 1e-9)
        assertEquals(0.0, ledger.settle(1, 100), 1e-9)
    }
}
