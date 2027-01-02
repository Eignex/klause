package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.quadraticEngineInvocation
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.pipeline.polynomial.QuadraticWitnessPublication
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertIs
import kotlin.test.assertNotNull

internal fun checkQuadraticPoint(plan: PreparedSourcePlan, point: Sample): SourceEvidenceCheck =
    checkQuadraticSourceWitness(plan, point, ExecutionControl.Never, PolynomialLimits())

internal fun assertPublicationVerifies(
    plan: PreparedSourcePlan,
    point: QuadraticIncumbent,
    objective: QuadraticObjectiveSpec,
    sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    assumptions: Assumptions = Assumptions.None,
) {
    val publication = assertIs<QuadraticWitnessPublication>(point.sample.witnessCertificate?.quadraticPublication)
    val expected = assertNotNull(plan.quadraticEngineInvocation(objective, sense, assumptions))
    assertIs<SourceEvidenceCheck.Checked>(
        publication.verify(expected, point, AlgebraicArithmetic()) { checkQuadraticPoint(plan, it) },
    )
}
