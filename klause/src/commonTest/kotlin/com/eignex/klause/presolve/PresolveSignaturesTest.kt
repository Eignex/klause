package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.StreamingKeySink
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.PresolveEffortStats
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveInvocationStats
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolveSizeStats
import com.eignex.klause.stats.PresolveStats
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals
import kotlin.time.Duration.Companion.milliseconds

class PresolveSignaturesTest {
    @Test
    fun `presolved model signature should detect bound factor objective and infeasibility changes`() {
        val base = Problem.of(
            0,
            2,
            arrayOf(IntDomain(0, 10), IntDomain(0, 10)),
            listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 8)),
        )
        val tightened = Problem.of(
            0,
            2,
            arrayOf(IntDomain(0, 7), IntDomain(0, 10)),
            listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 8)),
        )
        val alteredFactor = Problem.of(
            0,
            2,
            arrayOf(IntDomain(0, 10), IntDomain(0, 10)),
            listOf(Linear(intArrayOf(1, 2), intArrayOf(0, 1), LinearOp.LE, 8)),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 0L))
        val altObjective = LinearObjective(intCoefficients = longArrayOf(0L, 1L))

        val baseSig = presolvedModelSignature(base, objective, infeasible = false)
        val repeatSig = presolvedModelSignature(base, objective, infeasible = false)

        assertEquals(baseSig, repeatSig)
        assertNotEquals(baseSig, presolvedModelSignature(tightened, objective, infeasible = false))
        assertNotEquals(baseSig, presolvedModelSignature(alteredFactor, objective, infeasible = false))
        assertNotEquals(baseSig, presolvedModelSignature(base, altObjective, infeasible = false))
        assertNotEquals(baseSig, presolvedModelSignature(base, null, infeasible = false))
        assertNotEquals(baseSig, presolvedModelSignature(base, objective, infeasible = true))
    }

    private val size = PresolveSizeStats(factors = 3, booleans = 0, integers = 2, reals = 0, occurrences = 6)

    private fun call(
        pass: String,
        outcome: PresolveInvocationOutcome,
        elapsedMs: Long,
        work: Long,
        rebuildWork: Long = 0L,
        nativeWork: Long = work,
        narrowed: Int = 0,
    ) = PresolveInvocationStats(
        pass = pass,
        lane = PresolveLane.SOURCE,
        outcome = outcome,
        elapsed = elapsedMs.milliseconds,
        work = work,
        rebuildWork = rebuildWork,
        nativeWork = nativeWork,
        input = size,
        output = size,
        narrowedColumns = narrowed,
        fixedColumns = 0,
    )

    private val bve = call("bve", PresolveInvocationOutcome.COMPLETE_MISS, 1L, 4L)

    private val effort = PresolveEffortStats(
        emphasis = "default",
        abortFraction = 0.2,
        maxRounds = 4,
        probeBudgetPerVar = 100,
        probeTotalBudget = 1000,
        elapsed = 6.milliseconds,
        work = 16L,
        allowance = 100L,
        rounds = 1,
        passCalls = mapOf("strengthen" to 1, "bve" to 1),
        probeCalls = 0L,
        invocations = listOf(
            call("strengthen", PresolveInvocationOutcome.CHANGED, 5L, 12L, 2L, 10L, 1),
            bve,
        ),
    )

    private val stats = PresolveStats(modelSignature = "abc", effort = effort)

    @Test
    fun `component signatures should ignore elapsed duration`() {
        val slow = stats.copy(
            effort = effort.copy(
                elapsed = 900.milliseconds,
                invocations = listOf(
                    call("strengthen", PresolveInvocationOutcome.CHANGED, 400L, 12L, 2L, 10L, 1),
                    call("bve", PresolveInvocationOutcome.COMPLETE_MISS, 500L, 4L),
                ),
            ),
        )

        assertEquals(stats.componentSignatures(), slow.componentSignatures())
    }

    @Test
    fun `component signatures should isolate a changed charge to its pass and the charges`() {
        val alteredCharge = stats.copy(
            effort = effort.copy(
                work = 17L,
                invocations = listOf(
                    call("strengthen", PresolveInvocationOutcome.CHANGED, 5L, 13L, 2L, 10L, 1),
                    bve,
                ),
            ),
        )

        val baseSigs = stats.componentSignatures()
        val chargeSigs = alteredCharge.componentSignatures()

        assertEquals(baseSigs["presolveOutcomes"], chargeSigs["presolveOutcomes"])
        assertNotEquals(baseSigs["presolveCharges"], chargeSigs["presolveCharges"])
        assertNotEquals(baseSigs["presolve.pass.strengthen"], chargeSigs["presolve.pass.strengthen"])
        assertEquals(baseSigs["presolve.pass.bve"], chargeSigs["presolve.pass.bve"])
    }

    @Test
    fun `component signatures should isolate a changed outcome from the charges`() {
        val alteredOutcome = stats.copy(
            effort = effort.copy(
                invocations = listOf(
                    call("strengthen", PresolveInvocationOutcome.COMPLETE_MISS, 5L, 12L, 2L, 10L, 1),
                    bve,
                ),
            ),
        )

        val baseSigs = stats.componentSignatures()
        val outcomeSigs = alteredOutcome.componentSignatures()

        assertNotEquals(baseSigs["presolveOutcomes"], outcomeSigs["presolveOutcomes"])
        assertEquals(baseSigs["presolveCharges"], outcomeSigs["presolveCharges"])
    }

    @Test
    fun `clause streaming structural key should match materialized key across clause shapes`() {
        val clauses = listOf(
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, false))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(1, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(1, true), Lit.make(3, false), Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(1, false), Lit.make(2, true))),
            Clause(
                intArrayOf(
                    Lit.make(5, true), Lit.make(2, false), Lit.make(4, true), Lit.make(0, false), Lit.make(3, true),
                ),
            ),
        )
        for (clause in clauses) {
            val expected = ArrayList<Long>()
            clause.structuralKey().writeTo { expected.add(it) }
            val streamed = ArrayList<Long>()
            clause.writeStructuralKey(StreamingKeySink { streamed.add(it) })
            assertEquals(expected, streamed)
        }
    }
}
