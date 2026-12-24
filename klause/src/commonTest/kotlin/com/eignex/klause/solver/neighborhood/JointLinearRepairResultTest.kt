package com.eignex.klause.solver.neighborhood

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class JointLinearRepairResultTest {
    private val joined = joinedColumns(LinearOp.GE, integerUpper = 2, realLower = 0.75, realUpper = 2.0)
    private val integerCost = LinearObjective(intCoefficients = longArrayOf(1))
    private val joinedSource = joined.minimizedSource(integerCost)

    private fun JointLinearRepair.attemptRepeatedly(condition: ExactNeighborhoodCondition): JointRepairAttempt {
        var last = attempt(condition, ExecutionControl.Never)
        repeat(64) {
            if (last.result == ExactNeighborhoodResult.Paused) last = attempt(condition, ExecutionControl.Never)
        }
        return last
    }

    private fun JointLinearRepair.hasClosedLeaf(): Boolean =
        (stats.smt.completeSearchStages?.get("jointRepairClosedLeaves") ?: 0L) > 0

    @Test
    fun `an unconsumed improving ray should not report conditioned exhaustion`() {
        val model = Problem(0, 0, emptyArray(), emptyArray(), numRealVars = 1,
            realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(Double.POSITIVE_INFINITY))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))
        val source = model.minimizedSource(objective)
        val condition = ExactNeighborhoodCondition(emptyMap(), emptyMap(), emptyMap(), BigFraction.MINUS_ONE)
        JointLinearRepair(model, source, objective, TheoryParams(), boundOrdered = true).use { repair ->
            val attempt = repair.attemptRepeatedly(condition)

            assertEquals(ExactNeighborhoodResult.Undecided, attempt.result)
            assertEquals(TerminationReason.Unsupported, attempt.reason)
        }
    }

    @Test
    fun `attempt should distinguish a slice pause from lifetime budget exhaustion`() {
        val model = Problem(0, intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(1), null, null),
            factors = emptyArray())
        val source = model.minimizedSource(integerCost)
        JointLinearRepair(model, source, integerCost, TheoryParams(sourceLpWorkLimit = 0)).use { repair ->
            val result = repair.attempt(unrestricted, ExecutionControl.Never)

            assertEquals(ExactNeighborhoodResult.Undecided, result.result)
            assertEquals(TerminationReason.BudgetExhausted, result.reason)
        }
        JointLinearRepair(model, source, integerCost, TheoryParams()).use { repair ->
            val result = repair.attempt(unrestricted, ExecutionControl { true })

            assertEquals(ExactNeighborhoodResult.Paused, result.result)
            assertEquals(null, result.reason)
            assertEquals(0L, repair.stats.smt.completeSearchStages?.get("jointRepairCandidates") ?: 0L)
        }
    }

    @Test
    fun `attempt should expose a nonimproving feasible center alongside its scoped cutoff closure`() {
        val model = Problem(0, intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(1), null, null),
            factors = emptyArray())
        val source = model.minimizedSource(integerCost)
        val center = Sample(BooleanArray(0), longArrayOf(1))
        val condition = pinned(0 to BigFraction.ONE).copy(cutoff = BigFraction.ONE)
        JointLinearRepair(model, source, integerCost, TheoryParams(), boundOrdered = true,
            external = { center }).use { repair ->
            val attempt = repair.attemptRepeatedly(condition)

            assertEquals(ExactNeighborhoodResult.Refuted, attempt.result)
            assertEquals(TerminationReason.SearchExhausted, attempt.reason)
            assertEquals(1L, assertNotNull(attempt.feasiblePoint).intValue(0))
            assertIs<SourceClaim.Bound>(assertNotNull(attempt.bound).claim)
        }
    }

    @Test
    fun `a publication lifetime should retain a checked point after its query slice expires`() {
        val condition = pinned(0 to BigFraction.ONE)
        for (atomic in listOf(false, true)) {
            JointLinearRepair(joined, joinedSource, integerCost, TheoryParams(),
                publicationLifetime = if (atomic) ExecutionControl.Never else null).use { repair ->
                val slice = ExecutionControl { repair.hasClosedLeaf() }

                val result = repair.checkRepeatedly(condition, slice)

                assertTrue(slice())
                if (atomic) assertEquals(1L, assertIs<ExactNeighborhoodResult.Witness>(result).sample.intValue(0))
                else assertEquals(ExactNeighborhoodResult.Paused, result)
            }
        }
    }

    @Test
    fun `a cancelled publication lifetime should withhold the completed point`() {
        val condition = pinned(0 to BigFraction.ONE)
        lateinit var repair: JointLinearRepair
        val lifetime = ExecutionControl { repair.hasClosedLeaf() }
        repair = JointLinearRepair(joined, joinedSource, integerCost, TheoryParams(), publicationLifetime = lifetime)

        val result = repair.use { it.checkRepeatedly(condition) }

        assertTrue(lifetime())
        assertEquals(ExactNeighborhoodResult.Undecided, result)
    }

    @Test
    fun `joint repair should find a checked point within a priced LP node allowance`() {
        val repair = JointLinearRepair(joined, joinedSource, integerCost,
            TheoryParams(maxFlips = 1, nodeBudget = NodeBudget(1000)))

        val result = repair.use { it.search(adaptive = false).minimizeToEnd(1000) }

        assertEquals(1L, assertNotNull(result.assignment).intValue(0))
    }

    @Test
    fun `wide repair refutations should discharge only their pinned candidate and account certificate work`() {
        val model = coupledBinaries(reals = 127)
        val objective = LinearObjective(realCoefficients = DoubleArray(127) { if (it == 0) 1.0 else 0.0 })
        val source = model.minimizedSource(objective)
        JointLinearRepair(model, source, objective, TheoryParams(), boundOrdered = true).use { repair ->
            var result = repair.checkRepeatedly(pinned(0 to BigFraction.ZERO))

            assertEquals(ExactNeighborhoodResult.Refuted, result)
            assertEquals(1L, repair.stats.smt.completeSearchStages?.get("jointRepairLpConflicts"))
            assertTrue(repair.stats.smt.sourceLp.conflictCertificationWork > 0L)
            result = repair.checkRepeatedly(pinned(0 to BigFraction.ONE, 1 to BigFraction.ONE))

            val witness = assertIs<ExactNeighborhoodResult.Witness>(result).sample
            source.assertWitness(witness)
        }
    }

    @Test
    fun `a checked incumbent should close a nonimproving repair without global proof`() {
        for (inputPass in listOf(false, true)) {
            val repair = JointLinearRepair(joined, joinedSource, integerCost, TheoryParams(maxFlips = 2),
                sourceIntegers = intArrayOf(0))

            val result = repair.use {
                it.search(adaptive = false, sourceInputPass = inputPass).minimizeToEnd(1_000_000)
            }

            assertIs<MinimizeResult.BestFound>(result)
            assertEquals(1L, assertNotNull(result.assignment).intValue(0))
            assertEquals(1.0, result.stats.ls.completionsRefuted.sum)
            assertEquals(1L, result.stats.smt.completeSearchStages?.get("jointRepairCutoffClosures"))
        }
    }

    @Test
    fun `a paused root should finish within its admitted LP operation`() {
        val params = TheoryParams(sourceCuts = false, sourceLpOperations = 1, maxFlips = 1)

        JointLinearRepair(joined, joinedSource, integerCost, params, SparseSourceLpPolicy(quantum = 1L)).use { repair ->
            repair.search(adaptive = false).use { search ->
                assertFalse(search.advance(ExecutionControl.Never, 1))
                var done = false
                repeat(64) { if (!done) done = search.advance(ExecutionControl.Never, 1) }

                assertTrue(done)
                val stages = repair.stats.smt.completeSearchStages.orEmpty()
                assertEquals(1L, stages["jointRepairGuidedIntegers"])
                assertTrue((stages["jointRepairRootConsultations"] ?: 0L) > 1L)
                assertEquals(1L, repair.stats.smt.sourceLp.operations)
            }
        }
    }

    @Test
    fun `paused guidance should keep its check allowance through incumbent publication`() {
        for (boundOrdered in listOf(false, true)) {
            val repair = JointLinearRepair(joined, joinedSource, integerCost,
                TheoryParams(maxFlips = 1, maxLeaves = 2, openWorkLimit = 2), SparseSourceLpPolicy(quantum = 1L),
                boundOrdered = boundOrdered)

            val result = repair.use {
                it.search(adaptive = false).use { search ->
                    assertFalse(search.advance(ExecutionControl.Never, 1))
                    assertEquals(0.0, search.stats.ls.completions.sum)
                    var done = false
                    repeat(64) { if (!done) done = search.advance(ExecutionControl.Never, 1) }
                    assertTrue(done)
                    search.minimizeResult(TerminationReason.BudgetExhausted)
                }
            }

            assertEquals(1L, assertNotNull(result.assignment).intValue(0))
            assertEquals(2L, result.stats.openTheory.openTheoryChecks)
            assertTrue((result.stats.smt.completeSearchStages?.get("jointRepairRootPauses") ?: 0) > 0)
        }
    }

    @Test
    fun `joint repair should change coupled integers and complete their real residual after rounding fails`() {
        val model = coupledBinaries(reals = 1)
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val source = model.minimizedSource(objective)
        val repair = JointLinearRepair(model, source, objective, TheoryParams(maxFlips = 2))

        val result = repair.use { it.search(adaptive = false).minimizeToEnd(1_000_000) }

        val sample = assertNotNull(result.assignment)
        assertEquals(listOf(1L, 1L), sample.ints.toList())
        assertEquals(listOf(BigFraction.ONE), sample.exactReals)
        assertEquals(1.0, result.stats.ls.completionsRefuted.sum)
        assertEquals(1L, result.stats.smt.completeSearchStages?.get("jointRepairCheckedIncumbents"))
        source.assertWitness(sample)
    }

    @Test
    fun `exhausted joint neighborhoods should keep an unknown source result`() {
        val model = Problem(0, intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(0), null, null),
            factors = arrayOf(Linear(longArrayOf(1), intArrayOf(0), LinearOp.GE, 1)))
        val source = model.minimizedSource(LinearObjective())
        val repair = JointLinearRepair(model, source, null, TheoryParams(maxFlips = 2))

        val result = repair.use {
            it.search(adaptive = false).use { search ->
                while (!search.advance(ExecutionControl.Never, 1_000_000)) Unit
                search.solveResult(TerminationReason.BudgetExhausted)
            }
        }

        assertIs<SolveResult.Unknown>(result)
        assertTrue(result.stats.ls.completionsRefuted.sum > 0)
    }
}
