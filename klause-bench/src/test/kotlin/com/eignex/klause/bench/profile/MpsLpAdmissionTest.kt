package com.eignex.klause.bench.profile

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.util.ExecutionControl
import kotlinx.serialization.json.jsonArray
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.EnumSource
import org.junit.jupiter.params.provider.ValueSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class MpsLpAdmissionTest {
    @Test
    fun `root inspection retains an emitted row with appended constructor defaults`() {
        val problem = Problem.of(0, 1, arrayOf(IntDomain(0, 2)),
            listOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)))
        val objective = LinearObjective(intCoefficients = longArrayOf(1))

        val relaxation = MpsLpAdmission.rootRelaxation(problem, objective, ExecutionControl.Never)
        val model = relaxation.javaClass.getMethod("getModel").invoke(relaxation)

        assertEquals(1, model.javaClass.getMethod("getM").invoke(model))
    }

    @ParameterizedTest
    @EnumSource(value = EngineMix::class, names = ["MIXED", "BACKTRACK"])
    fun `recipe inspection accepts the current portfolio fact API`(mix: EngineMix) {
        val problem = Problem.of(0, 1, arrayOf(IntDomain(0, 2)),
            listOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1))).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1))

        val report = MpsLpAdmission.recipes(problem, objective, mix)

        assertTrue(assertNotNull(report["arms"]).jsonArray.isNotEmpty())
    }

    @Test
    fun `prepared source objective should retain its coefficients and minimization direction`() {
        for ((sense, expected) in listOf(ObjectiveSense.MINIMIZE to 7L, ObjectiveSense.MAXIMIZE to -7L)) {
            val source = LinearSourceProblem(
                listOf(LinearSourceVariable("x", true, SemanticRational.ZERO, SemanticRational.ONE)),
                emptyList(),
                LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ofLong(7))), sense = sense),
            )
            val invocation = SourceSetup.prepare(SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK,
                maximize = sense == ObjectiveSense.MAXIMIZE,
            ))
            val plan = assertNotNull(invocation.preparedPlan)

            val objective = assertNotNull(MpsLpAdmission.preparedObjective(plan))

            assertEquals(expected, objective.evaluateLong(Sample(BooleanArray(0), longArrayOf(1))))
        }
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `preparation request should match the source arithmetic for tolerant and exact MPS inputs`(exact: Boolean) {
        val mps = """
            NAME          TINY
            ROWS
             N  OBJ
             G  R1
            COLUMNS
             M1        'MARKER'                 'INTORG'
             X1        OBJ       1.0
             X1        R1        1.0
             M2        'MARKER'                 'INTEND'
            RHS
             RHS1      R1        1.0
            BOUNDS
             UP BND1   X1        2.0
            ENDATA
        """.trimIndent()
        val overrides = if (exact) SemanticOverrides(feasibilityTolerance = SourceTolerance()) else SemanticOverrides()
        var polls = 0
        val stop = ExecutionControl { ++polls > 10_000 }
        val original = assertNotNull(Mps.parse(mps, overrides).toLinearSourceProblem(cancellation = stop))
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(original, ProblemSettings()),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
                cancellation = stop,
            ),
        )
        val plan = assertNotNull(invocation.preparedPlan)
        val canonical = assertNotNull(plan.model)

        val request = MpsLpAdmission.preparationRequest(
            invocation, plan, canonical, MpsLpAdmission.preparedObjective(plan), stop, PresolveBudget(1_000_000L),
        )

        assertEquals(!exact, request.numericalLp)
    }
}
