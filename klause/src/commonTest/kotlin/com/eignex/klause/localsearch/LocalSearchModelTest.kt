package com.eignex.klause.localsearch

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.internals.CumulativeEventProfile
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.openBounds
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.validation.verifyOpenWitness
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LocalSearchModelTest {

    private fun openProblem(vararg factors: Linear): Problem = intProblem(openBounds(2), *factors)

    @Test
    fun `a finite model refuted at the root should be reported unsatisfiable`() {
        val contradiction = intProblem(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 5), IntDomain(0, 3)).bake()

        val model = LocalSearchModel.of(contradiction)

        assertNull(model.pinsUnder(Assumptions.None))
        assertIs<SolveResult.Unsat>(LocalSearchSolver(contradiction).solve(LocalSearchParams(
            randomSeed = 0L,
            maxFlips = 10,
        )))
    }

    @Test
    fun `an open side should be searched through a window around zero`() {
        val model = LocalSearchModel.open(openProblem())

        assertEquals(-(1L shl 30) + 1, model.domains[0].min)
        assertEquals((1L shl 30) - 1, model.domains[0].max)
        assertFalse(model.refutesModel)
    }

    @Test
    fun `wide open cumulative windows should use task events in either constructor`() {
        val last = 1L shl 21
        val windows = arrayOf(IntDomain(0, last))
        val source = Problem(0, 1, arrayOf(IntDomain(0, 0)), listOf(
            Cumulative(intArrayOf(0), longArrayOf(1), longArrayOf(1), 1),
        ), openIntHi = booleanArrayOf(true))
        val selection = FactorProjectionProviders.Default.prepare(source)
        val models = listOf(
            LocalSearchModel.open(source, windows),
            LocalSearchModel.open(source, selection, windows),
        )
        for (model in models) {
            val state = LocalSearchState(model, Random(3))
            state.assignment.setInt(0, last)

            state.recompute()

            assertIs<CumulativeEventProfile>(state.refPayload[0])
        }
    }

    @Test
    fun `exhausting a cumulative search window should leave the open source undecided`() {
        val blockerLength = 1L shl 21
        val windows = arrayOf(IntDomain(0, 1), IntDomain(0, 0))
        val source = Problem(0, 2, windows, listOf(
            Cumulative(intArrayOf(0, 1), longArrayOf(1, blockerLength), longArrayOf(1, 1), 1),
        ), openIntHi = booleanArrayOf(true, false))
        val selection = FactorProjectionProviders.Default.prepare(source)
        val witness = Sample(booleanArrayOf(), longArrayOf(blockerLength, 0))
        assertIs<Verification.Accepted<*, *>>(verifyOpenWitness(source, witness))

        val models = listOf(
            LocalSearchModel.open(source, windows),
            LocalSearchModel.open(source, selection, windows),
        )
        for (model in models) {
            val result = LocalSearchEngine(model).solve(LocalSearchParams(maxFlips = 8, randomSeed = 3), warm = null)

            assertEquals(TerminationReason.BudgetExhausted, assertIs<SolveResult.Unknown>(result).reason)
        }
    }

    @Test
    fun `open local search should preserve large one sided bounds`() {
        val large = 5_000_000_000_000_000_000L
        val lowerBounded = Problem(
            0, 1, arrayOf(IntDomain(large, large)), emptyList(), openIntHi = booleanArrayOf(true),
        )
        val upperBounded = Problem(
            0, 1, arrayOf(IntDomain(-large, -large)), emptyList(), openIntLo = booleanArrayOf(true),
        )

        val lowerModel = LocalSearchModel.open(lowerBounded)
        assertEquals(large, lowerModel.domains[0].min)
        assertTrue(lowerModel.domains[0].max >= large)
        val lowerSat = assertIs<SolveResult.Sat>(
            LocalSearchEngine(lowerModel).solve(LocalSearchParams(maxFlips = 4, randomSeed = 0L), warm = null),
        )
        assertTrue(lowerSat.assignment.intValue(0) >= large)

        val upperModel = LocalSearchModel.open(upperBounded)
        assertEquals(-large, upperModel.domains[0].max)
        assertTrue(upperModel.domains[0].min <= -large)
        val upperSat = assertIs<SolveResult.Sat>(
            LocalSearchEngine(upperModel).solve(LocalSearchParams(maxFlips = 4, randomSeed = 0L), warm = null),
        )
        assertTrue(upperSat.assignment.intValue(0) <= -large)
    }

    @Test
    fun `assumption propagation should observe cancellation and charge the caller work meter`() {
        val length = 1_536
        val clauses = Array<Factor>(length) { i -> Clause(intArrayOf(Lit.make(i, false), Lit.make(i + 1, true))) }
        val baked = boolProblem(length + 1, *clauses).bake()
        val pin = Assumptions.None.withBool(0, true)

        var charged = 0L
        var cancelled = false
        val control = ExecutionControl(
            cancellationPredicate = Cancellation { cancelled },
            accounting = WorkMeter { units ->
                charged += units
                if (charged >= 16L) cancelled = true
            },
        )
        val pins = assertNotNull(LocalSearchModel.of(baked).pinsUnder(pin, control))
        assertTrue(charged > 0L)
        assertTrue(pins.numBools < length + 1)

        var solveCharged = 0L
        val solveControl = ExecutionControl(
            cancellationPredicate = Cancellation { solveCharged > 0L },
            accounting = WorkMeter { solveCharged += it },
        )
        val solveResult = LocalSearchSolver(baked, greedyRepairOnRestart = false).solve(
            LocalSearchParams(maxFlips = 4, randomSeed = 0L, assumptions = pin, cancellation = solveControl),
        )
        assertTrue(solveCharged > 0L)
        assertEquals(TerminationReason.Cancelled, assertIs<SolveResult.Unknown>(solveResult).reason)

        var sliceCharged = 0L
        val sliceControl = ExecutionControl(
            cancellationPredicate = Cancellation.Never,
            accounting = WorkMeter { sliceCharged += it },
        )
        LocalSearchSolver(baked, greedyRepairOnRestart = false).resumableSolve(
            LocalSearchParams(maxFlips = 4, randomSeed = 0L, assumptions = pin, cancellation = sliceControl),
        ).use { handle ->
            assertEquals(0L, sliceCharged)
            assertNull(handle.runSlice(ExecutionControl { true }, Long.MAX_VALUE, -1L))
            assertEquals(0L, sliceCharged)
            assertIs<SolveResult.Sat>(handle.runSlice(sliceControl, Long.MAX_VALUE, -1L))
            assertTrue(sliceCharged > 0L)
            assertTrue(handle.auxiliaryWork > 0L)
        }
    }
}
