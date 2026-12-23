package com.eignex.klause.solver.pipeline

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.bnb.BnbBranchingMode
import com.eignex.klause.bnb.BnbConfig
import com.eignex.klause.bnb.BnbEngine
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LinearAuthorityTraversalTest : RuntimeInitializedTest() {
    @Test
    fun `exact linear authority traversal should prove optimum through bnb engine`() {
        for (sense in listOf(ObjectiveSense.MINIMIZE, ObjectiveSense.MAXIMIZE)) {
            val x = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
            val y = SourceCoordinate(SourceCoordinate.Kind.Integer, 1)
            val sign = if (sense == ObjectiveSense.MINIMIZE) BigFraction.ONE else BigFraction.MINUS_ONE
            val scope = SourceScope(
                SourceRevision("bnb-exact-traversal", "exact-affine"),
                objective = SourceObjective("sum", sense),
            )
            val source = SourceProofContext(
                scope,
                setOf(x, y),
                linkedMapOf(
                    "sum" to SourcePremise(
                        SourceInequality(
                            mapOf(x to BigFraction.ofLong(-2) * sign, y to BigFraction.ofLong(-2) * sign),
                            BigFraction.ofLong(-3),
                        ),
                    ),
                    "x-lo" to
                        SourcePremise(SourceInequality(mapOf(x to BigFraction.MINUS_ONE * sign), BigFraction.ZERO)),
                    "y-lo" to
                        SourcePremise(SourceInequality(mapOf(y to BigFraction.MINUS_ONE * sign), BigFraction.ZERO)),
                ),
                mapOf(x to BigFraction.ONE, y to BigFraction.ONE),
            )
            var standing: Pair<Sample, BigFraction>? = null
            lateinit var engine: BnbEngine
            LinearAuthorityTraversal(
                source = source,
                budget = SourceLpBudget(),
                cancellation = ExecutionControl.Never,
                onIncumbent = { s ->
                    val v = source.linearValue(s, ExecutionControl.Never)
                    if (v != null &&
                        (standing == null ||
                            if (sense == ObjectiveSense.MINIMIZE) v < standing!!.second else v > standing!!.second)) {
                        standing = s to v
                        val minV = if (sense == ObjectiveSense.MINIMIZE) v else v.negated()
                        engine.acceptIncumbent(minV.toDouble(), minV, s)
                    }
                },
                incumbent = { standing },
                useGuidance = true,
                inheritBounds = true,
                useCuts = false,
            ).use { adapter ->
                engine = BnbEngine(adapter, BnbConfig(branchingMode = BnbBranchingMode.RELIABILITY_PSEUDOCOST))
                val terminal = engine.run(ExecutionControl.Never)

                assertIs<BnbTerminal.Optimal>(terminal)
                val evidence = assertNotNull(adapter.completed())
                assertEquals(
                    SourceValue.Rational(BigFraction.ofLong(2) * sign),
                    assertIs<SourceClaim.Optimal>(evidence.claim).value,
                )
                assertEquals(
                    SourceEvidenceCheck.Checked,
                    SourceEvidenceVerifier(source.withLinearAuthority()).verify(evidence),
                )
                assertTrue(engine.stats.nodesProcessed >= 1L)
            }
        }
    }

    @Test
    fun `checked mixed cuts should be credited when the bnb traversal closes a node`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val real = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
        val scope = SourceScope(
            SourceRevision("mixed-cut-use", "exact-affine"),
            objective = SourceObjective("sum", ObjectiveSense.MINIMIZE),
        )
        val source = SourceProofContext(
            scope,
            setOf(integer, real),
            mapOf(
                "mixed" to SourcePremise(
                    SourceInequality(
                        mapOf(integer to BigFraction.ofLong(-2), real to BigFraction.MINUS_ONE),
                        BigFraction.ofLong(-3),
                    ),
                ),
                "integer" to SourcePremise(SourceInequality(mapOf(integer to BigFraction.MINUS_ONE), BigFraction.ZERO)),
                "real" to SourcePremise(SourceInequality(mapOf(real to BigFraction.MINUS_ONE), BigFraction.ZERO)),
            ),
            mapOf(integer to BigFraction.ONE, real to BigFraction.ONE),
        )
        val point = Sample(booleanArrayOf(), longArrayOf(2), doubleArrayOf(0.0))
        LinearAuthorityTraversal(
            source = source,
            budget = SourceLpBudget(),
            cancellation = ExecutionControl.Never,
            onIncumbent = {},
            incumbent = { point to BigFraction.ofLong(2) },
            useGuidance = true,
        ).use { adapter ->
            val engine = BnbEngine(adapter)
            engine.acceptIncumbent(2.0, BigFraction.ofLong(2), point)
            val terminal = engine.run(ExecutionControl.Never)

            assertIs<BnbTerminal.Optimal>(terminal)
            val observations = adapter.observations()
            val prefix = "numericalCutLifecycleSOURCE_MIXED_ROUNDING_"
            assertTrue((observations[prefix + "CHECKED_BOUND"] ?: 0L) > 0L)
            assertTrue(
                (observations[prefix + "BOUND_PRUNE"] ?: 0L) +
                    (observations[prefix + "ATTAINED_OPTIMUM"] ?: 0L) > 0L,
            )
        }
    }
}
