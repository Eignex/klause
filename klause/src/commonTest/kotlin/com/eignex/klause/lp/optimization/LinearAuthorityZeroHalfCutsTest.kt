package com.eignex.klause.lp.optimization

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.optimization.AggregateCutTestSource.scope
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LinearAuthorityZeroHalfCutsTest {
    private val cycle = List(5) { SourceCoordinate(SourceCoordinate.Kind.Integer, it) }
    private val objectiveScope = scope.copy(objective = SourceObjective("sum", ObjectiveSense.MINIMIZE))

    @Test
    fun `odd cycle should strengthen the checked bound in a full candidate pool`() {
        val edges = cycle.indices.associate { index ->
            "edge$index" to SourcePremise(SourceInequality(mapOf(cycle[index] to BigFraction.ONE,
                cycle[(index + 1) % cycle.size] to BigFraction.ONE), BigFraction.ONE))
        }
        val box = SourceCondition(lower = cycle.associateWith { BigFraction.ZERO },
            upper = cycle.associateWith { BigFraction.ONE })
        val redundant = SourcePremise(SourceInequality(mapOf(cycle.first() to BigFraction.ofLong(2)),
            BigFraction.ofLong(3)))
        val premises = edges + (0 until 64).associate { "redundant$it" to redundant }
        val source = SourceProofContext(objectiveScope.copy(condition = box), cycle.toSet(), premises,
            cycle.associateWith { BigFraction.MINUS_ONE })

        val result = LinearAuthority(SourceLpBudget(), retainLp = true, aggregateCuts = true).use {
            it.advanceWithPointCuts(source, ExecutionControl.Never)
        }

        val evidence = assertNotNull(result.bound)
        assertEquals(SourceValue.Rational(BigFraction.ofLong(-2)), assertIs<SourceClaim.Bound>(evidence.claim).value)
        assertTrue(CutFamily.SOURCE_ZERO_HALF in result.cutBoundFamilies)
        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(source.withLinearAuthority()).verify(evidence))
    }

    @Test
    fun `zero half cut should require the oriented scoped bound it cites`() {
        val (x, y, z) = cycle
        val pin = cycle[3]
        val source = SourceProofContext(scope, setOf(x, y, z, pin), linkedMapOf(
            "first" to SourcePremise(SourceInequality(mapOf(x to BigFraction.ONE, y to BigFraction.ONE,
                pin to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            "second" to SourcePremise(SourceInequality(mapOf(y to BigFraction.ONE, z to BigFraction.ONE),
                BigFraction.ONE)),
            "third" to SourcePremise(SourceInequality(mapOf(z to BigFraction.ONE, x to BigFraction.ONE),
                BigFraction.ONE)),
        ))
        val upper = BigFraction.ONE + BigFraction.ofLong(2).reciprocal()
        val pinned = source.atScope(scope.copy(condition = SourceCondition(upper = mapOf(pin to upper))))
        val template = assertNotNull(LinearAuthorityTemplate.prepare(pinned, ExecutionControl.Never))
        val pinnedQuery = assertNotNull(LinearAuthorityQuery.prepare(pinned, template, ExecutionControl.Never))
        val freeQuery = assertNotNull(LinearAuthorityQuery.prepare(source, template, ExecutionControl.Never))
        val point = mapOf(x to 0.75, y to 0.75, z to 0.25, pin to 1.5)

        val cut = LinearAuthorityZeroHalfCuts(point, ExecutionControl.Never, LinearAuthorityAggregateLimits(),
            observe = { _, _ -> }).discover(pinnedQuery, source.premiseCount, 1).single()
        val free = LinearAuthorityZeroHalfCuts(point, ExecutionControl.Never, LinearAuthorityAggregateLimits(),
            observe = { _, _ -> }).discover(freeQuery, source.premiseCount, 1)

        val expected = SourceInequality(listOf(x, y, z).associateWith { BigFraction.ONE }, BigFraction.ONE)
        assertEquals(expected, cut.inequality)
        assertEquals(SourceEvidenceCheck.Checked, SourceEvidenceVerifier(pinned).verify(
            SourceEvidence(pinned.scope, SourceClaim.Consequence(expected), cut.derivation)))
        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(source).verify(
            SourceEvidence(scope, SourceClaim.Consequence(expected), cut.derivation)))
        assertTrue(free.isEmpty())
    }

    @Test
    fun `zero half discovery should continue past a row that exceeds its scalar allowance`() {
        val unrelated = SourceCoordinate(SourceCoordinate.Kind.Integer, cycle.size)
        val premises = linkedMapOf("wide" to SourcePremise(SourceInequality(
            mapOf(unrelated to BigFraction.MINUS_ONE), BigFraction.ofLong(-15), strict = true)))
        for (index in cycle.indices) {
            premises["edge$index"] = SourcePremise(SourceInequality(mapOf(cycle[index] to BigFraction.ONE,
                cycle[(index + 1) % cycle.size] to BigFraction.ONE), BigFraction.ONE))
        }
        val source = SourceProofContext(scope, cycle.toSet() + unrelated, premises)
        val template = assertNotNull(LinearAuthorityTemplate.prepare(source, ExecutionControl.Never))
        val query = assertNotNull(LinearAuthorityQuery.prepare(source, template, ExecutionControl.Never))
        val point = cycle.associateWith { 0.5 } + (unrelated to 15.0)

        val limits = LinearAuthorityAggregateLimits(scalarBits = 4)
        val cuts = LinearAuthorityZeroHalfCuts(point, ExecutionControl.Never, limits, observe = { _, _ -> })
            .discover(query, source.premiseCount, 1)

        assertEquals(SourceInequality(cycle.associateWith { BigFraction.ONE }, BigFraction.ofLong(2)),
            cuts.single().inequality)
    }

    @Test
    fun `zero half discovery should discard a combination interrupted during reconstruction`() {
        val source = SourceProofContext(scope, cycle.toSet(), cycle.indices.associate { index ->
            "edge$index" to SourcePremise(SourceInequality(mapOf(cycle[index] to BigFraction.ONE,
                cycle[(index + 1) % cycle.size] to BigFraction.ONE), BigFraction.ONE))
        })
        val template = assertNotNull(LinearAuthorityTemplate.prepare(source, ExecutionControl.Never))
        val query = assertNotNull(LinearAuthorityQuery.prepare(source, template, ExecutionControl.Never))
        var stop = false

        val cuts = LinearAuthorityZeroHalfCuts(cycle.associateWith { 0.5 }, ExecutionControl { stop },
            LinearAuthorityAggregateLimits()) { name, _ ->
            if (name == "ZeroHalfReconstructions") stop = true
        }.discover(query, source.premiseCount, 1)

        assertTrue(stop)
        assertTrue(cuts.isEmpty())
    }
}
