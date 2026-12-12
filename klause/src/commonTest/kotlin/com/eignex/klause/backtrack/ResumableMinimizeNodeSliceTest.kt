package com.eignex.klause.backtrack

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.SlicePausableSearch
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ResumableMinimizeNodeSliceTest {

    private fun problem(): Problem {
        val n = 6
        val vars = IntArray(n) { it }
        return Problem(
            numBoolVars = 0,
            numIntVars = n,
            intDomains = Array(n) { IntDomain(0, 3) },
            factors = arrayOf<Factor>(
                Linear(LongArray(n) { 1L }, vars, LinearOp.GE, 11L),
                Linear(LongArray(n) { if (it % 2 == 0) 2L else 1L }, vars, LinearOp.LE, 19L),
                Linear(LongArray(n) { if (it % 3 == 0) 3L else 1L }, vars, LinearOp.LE, 20L),
            ),
        )
    }

    private fun objective() = LinearObjective(intCoefficients = LongArray(6) { (it % 4 + 1).toLong() })

    private fun handle() = BacktrackSolver(problem().bake()).resumable(objective(), BacktrackParams(randomSeed = 0L))

    private fun fullSearchNodes(): Double = handle().use { search ->
        search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = -1L) { }
        search.stats.search.nodes.sum
    }

    private fun nodesAfterOneSlice(budget: Long): Double = handle().use { search ->
        search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = budget) { }
        search.stats.search.nodes.sum
    }

    @Test
    fun `an exhausted optimization slice should publish learned clauses`() {
        val events = mutableListOf<String>()
        val exchange = object : ClauseExchange {
            override fun onRestart(session: PropagationSession) = Unit
            override fun onSearchEnd(session: PropagationSession) {
                events += "end"
            }
            override fun onSearchPause(session: PropagationSession) {
                events += "pause"
            }
        }
        val search = BacktrackSolver(problem().bake()).resumable(
            objective(), BacktrackParams(randomSeed = 0L, clauseExchange = exchange),
        )

        search.use { it.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = 8L) { } }

        assertEquals(listOf("end"), events)
    }

    @Test
    fun `a local pause stops before the next shared decision`() {
        val budget = NodeBudget(1_000L)
        val search = BacktrackSolver(problem().bake()).resumable(
            objective(), BacktrackParams(randomSeed = 0L, nodeBudget = budget),
        )

        assertIs<SlicePausableSearch>(search).use {
            val result = it.runSliceWithPause(ExecutionControl.Never, 60_000L, 1_000L,
                Cancellation { budget.spent >= 2L }) { }

            assertNull(result)
            assertEquals(2L, budget.spent)
            assertIs<MinimizeResult.Optimal>(it.runSlice(ExecutionControl.Never, 60_000L, -1L) { })
        }
    }

    @Test
    fun `node budgeted slice should stop on its budget`() {
        val full = fullSearchNodes()
        assertTrue(full > 12.0, "full=$full")

        val budgeted = nodesAfterOneSlice((full / 4).toLong())

        assertTrue(budgeted < full, "$budgeted of $full")
    }

    @Test
    fun `node budgeted slice should be reproducible`() {
        val budget = 8L

        val first = nodesAfterOneSlice(budget)
        val second = nodesAfterOneSlice(budget)

        assertTrue(first > 0.0)
        assertEquals(first, second)
    }

    @Test
    fun `successive node budgeted slices should resume instead of restart`() {
        val budget = 8L
        handle().use { search ->
            search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = budget) { }
            val afterFirst = search.stats.search.nodes.sum
            search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = budget) { }
            val afterSecond = search.stats.search.nodes.sum

            assertTrue(afterFirst > 0.0)
            assertTrue(afterSecond > afterFirst)
        }
    }

    @Test
    fun `mixed search sliced one node at a time should prove its optimum`() {
        val n = 3
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = n,
            intDomains = Array(n) { IntDomain(0, 2) },
            factors = arrayOf<Factor>(
                Linear(LongArray(n) { 1L }, IntArray(n) { it }, doubleArrayOf(1.0), intArrayOf(0), LinearOp.GE, 5L),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(2L, 3L, 1L),
            realCoefficients = doubleArrayOf(1.5),
        )
        val search = BacktrackSolver(problem).resumable(objective, BacktrackParams(randomSeed = 0L))

        var terminal: MinimizeResult? = null
        var slices = 0
        while (terminal == null && slices < 1000) {
            terminal = search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = 1L) { }
            slices++
        }
        search.close()

        assertTrue(slices > 1)
        assertEquals(6.5, assertIs<MinimizeResult.Optimal>(terminal).objective)
    }

    private fun knapsack(n: Int = 20, rows: Int = 3): Problem {
        val vars = IntArray(n) { it }
        return Problem(
            numBoolVars = 0,
            numIntVars = n,
            intDomains = Array(n) { IntDomain(0, 1) },
            factors = Array<Factor>(rows) { row ->
                Linear(LongArray(n) { ((it * 7 + row * 13) % 17 + 3).toLong() }, vars, LinearOp.LE, 4L * n + row * 7)
            },
        )
    }

    private fun knapsackLp(n: Int = 20, rows: Int = 3) = BacktrackSolver(knapsack(n, rows).bake()).resumable(
        LinearObjective(intCoefficients = LongArray(n) { -((it * 11 % 19) + 5).toLong() }),
        BacktrackParams(randomSeed = 0L, lpConfig = LpConfig.AGGRESSIVE),
    )

    @Test
    fun `LP arm slice should spend its LP work as nodes`() {
        knapsackLp(n = 10, rows = 2).use { search ->
            val budget = 8L

            val terminal = search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = budget) { }

            assertTrue(search.stats.lp.workOps.sum + search.stats.lp.overheadOps.sum > 0.0)
            assertTrue(search.work > search.stats.search.nodes.sum)
            assertTrue(
                terminal == null && search.stats.search.nodes.sum < budget,
                "slice ${search.stats.search.nodes.sum} of $budget, terminal $terminal",
            )
        }
    }

    @Test
    fun `LP arm should repay overspent LP work with idle slices`() {
        val search = knapsackLp()

        val idle = (1..50).count {
            val before = search.stats.search.nodes.sum
            search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = 1L) { } == null &&
                search.stats.search.nodes.sum == before
        }

        assertTrue(idle > 0)
    }

    @Test
    fun `single node slices should preserve the optimum and node count`() {
        val whole = handle()
        val expected = whole.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = -1L) { }
        val search = handle()
        var terminal: MinimizeResult? = null
        var slices = 0

        while (terminal == null && slices++ < 1_000) {
            terminal = search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = 1L) { }
        }

        assertEquals(
            assertIs<MinimizeResult.Optimal>(expected).objective,
            assertIs<MinimizeResult.Optimal>(terminal).objective,
        )
        assertEquals(whole.stats.search.nodes, search.stats.search.nodes)
        assertEquals(whole.stats.search.propagationWork, search.stats.search.propagationWork)
        assertTrue(search.stats.search.propagationWork.sum > 0.0)
    }

    @Test
    fun `leaf LP completions should charge work without a node LP arm`() {
        val reals = 20
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 1)),
            numRealVars = reals,
            realLower = DoubleArray(reals),
            realUpper = DoubleArray(reals) { 2.0 },
            factors = Array<Factor>(reals) { v ->
                Linear(longArrayOf(1L), intArrayOf(0), doubleArrayOf(1.0), intArrayOf(v), LinearOp.GE, 1L)
            },
        ).bake()
        val search = BacktrackSolver(problem).resumable(
            LinearObjective(realCoefficients = DoubleArray(reals) { 1.0 }),
            BacktrackParams(randomSeed = 0L),
        )

        search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = -1L) { }
        val leafWork = search.stats.lp.standaloneWorkOps.sum.toLong() / LP_WORK_PER_NODE

        assertTrue(leafWork > 0L)
        assertTrue(search.work >= search.stats.search.nodes.sum.toLong() + leafWork)
    }

    @Test
    fun `root refutation should return infeasible within the first slice`() {
        val variables = 5_000
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = variables,
            intDomains = Array(variables) { IntDomain(0, 1) },
            factors = arrayOf<Factor>(
                Linear(LongArray(variables) { 1L }, IntArray(variables) { it }, LinearOp.GE, variables + 1L),
            ),
        ).bake()
        val search = BacktrackSolver(problem).resumable(LinearObjective(), BacktrackParams(randomSeed = 0L))

        val verdict = search.runSlice(ExecutionControl.Never, sliceMillis = 60_000, sliceNodes = 1L) { }

        assertIs<MinimizeResult.Infeasible>(verdict)
    }
}
