package com.eignex.klause.solver.pipeline

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SOURCE_LP_WORK_QUANTUM
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertNotNull

class LinearCapacityExchangeTest : RuntimeInitializedTest() {
    @Test
    fun `capacity search should release linked openings below a common target`() {
        val integers = List(4) { SourceCoordinate(SourceCoordinate.Kind.Integer, it) }
        val reals = List(5) { SourceCoordinate(SourceCoordinate.Kind.Real, it) }
        val one = BigFraction.ONE
        val negative = BigFraction.MINUS_ONE
        val zero = BigFraction.ZERO
        val rows = buildMap {
            for (id in integers.indices) {
                put("upper/$id", SourcePremise(SourceInequality(mapOf(integers[id] to one), one)))
                put("lower/$id", SourcePremise(SourceInequality(mapOf(integers[id] to negative), zero)))
                put("capacity/$id", SourcePremise(SourceInequality(
                    mapOf(reals[id] to one, integers[id] to negative), zero)))
                put("nonnegative/$id", SourcePremise(SourceInequality(mapOf(reals[id] to negative), zero)))
            }
            put("demand", SourcePremise(SourceInequality(mapOf(reals[4] to negative), negative)))
            for (id in 0..1) {
                put("link/$id", SourcePremise(SourceInequality(
                    mapOf(reals[4] to one, reals[id] to negative, reals[id + 2] to negative), zero)))
            }
        }
        val scope = SourceScope(SourceRevision("capacity", "exact"),
            objective = SourceObjective("cost", ObjectiveSense.MINIMIZE))
        val source = SourceProofContext(scope, (integers + reals).toSet(), rows,
            mapOf(integers[0] to one, integers[1] to one))
        val center = Sample(booleanArrayOf(), longArrayOf(1, 1, 0, 0), doubleArrayOf(1.0, 1.0, 0.0, 0.0, 1.0),
            exactReals = listOf(one, one, zero, zero, one))
        val funding = SourceLpFunding(SOURCE_LP_WORK_QUANTUM, 64L * 1024 * 1024).also {
            it.grant(SOURCE_LP_WORK_QUANTUM)
        }
        val exchange = assertNotNull(LinearCapacityExchange.start(source, center, one,
            SourceLpBudget(funding = funding), { _, _, _ -> true }, ExecutionControl.Never,
            groupSettings = TheoryParams()))

        val point = exchange.use { it.advance(ExecutionControl.Never) }

        assertContentEquals(longArrayOf(0, 0, 1, 1), assertNotNull(point).ints)
    }
}
