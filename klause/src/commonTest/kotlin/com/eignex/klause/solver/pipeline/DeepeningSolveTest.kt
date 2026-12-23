package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.ResumableSolve
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.result.RunStats
import com.eignex.klause.solver.result.SearchStats
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull

class DeepeningSolveTest {
    private val undecided = SolveResult.Unknown(TerminationReason.BudgetExhausted, decisions(2))

    @Test
    fun `truncated passes should repeat until one decides the source`() {
        val passes = ArrayDeque(listOf(undecided, undecided, SolveResult.Unsat(stats = decisions(2))))

        val result = deepening(deepen = { true }) { Pass(passes.removeFirst()) }.finish()

        assertEquals(6.0, assertIs<SolveResult.Unsat>(result).stats.search.nodes.sum)
    }

    @Test
    fun `the reported time should cover every pass`() {
        val timed = undecided.copy(stats = SolveStats(run = RunStats(wallMs = 5)))
        val passes = ArrayDeque(listOf(timed, timed, SolveResult.Unsat(stats = timed.stats)))

        val result = deepening(deepen = { true }) { Pass(passes.removeFirst()) }.finish()

        assertEquals(15L, assertIs<SolveResult.Unsat>(result).stats.run.wallMs)
    }

    @Test
    fun `an undecided pass without truncation should end the traversal`() {
        val result = deepening(deepen = { false }) { Pass(undecided) }.finish()

        assertIs<SolveResult.Unknown>(result)
    }

    @Test
    fun `passes should share the caller decision limit`() {
        val limits = ArrayList<Long>()

        val result = deepening(maximumDecisions = 5, deepen = { true }) { left ->
            limits += left
            Pass(undecided)
        }.finish()

        assertIs<SolveResult.Unknown>(result)
        assertEquals(listOf(5L, 3L, 1L), limits)
    }

    @Test
    fun `a slice spent by a truncated pass should pause before the next one`() {
        val passes = ArrayDeque(listOf(undecided, SolveResult.Sat(Sample(booleanArrayOf(), longArrayOf()))))
        val solve = deepening(deepen = { true }) { Pass(passes.removeFirst()) }

        assertNull(solve.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 2))
        assertIs<SolveResult.Sat>(solve.finish())
    }

    private fun deepening(
        maximumDecisions: Long = Long.MAX_VALUE,
        deepen: () -> Boolean,
        open: (Long) -> ResumableSolve,
    ) = DeepeningSolve(maximumDecisions, stopped = { false }, deepen, open)

    private fun ResumableSolve.finish(): SolveResult? = runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L)

    private fun decisions(count: Int) = SolveStats(search = SearchStats(nodes = SumResult(count.toDouble())))

    private class Pass(private val verdict: SolveResult) : ResumableSolve {
        override var isDone = false
            private set
        override val stats: SolveStats get() = if (isDone) verdict.stats else SolveStats.EMPTY

        override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
            if (sliceNodes == 0L) return null
            isDone = true
            return verdict
        }
    }
}
