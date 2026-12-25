package com.eignex.klause.bench.profile

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.util.ExecutionControl
import kotlinx.serialization.json.boolean
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ExactFeasibilityCaptureTest {
    @Test
    fun `open search lookup should begin an open theory engine`() {
        val script = """
            (declare-const b Bool)
            (declare-const x Real)
            (assert (or (and b (>= x 1)) (and (not b) (<= x 0))))
            (check-sat)
        """.trimIndent()
        val document = SmtLib.parse(script)
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(document, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
            ),
        )
        val route = assertIs<SourceProblemRoute.OpenTheory>(invocation.route)
        var polls = 0
        val stop = ExecutionControl { ++polls > 10_000 }

        val started =
            ExactFeasibilityCapture.openSearch(route.request, TheoryParams(cancellation = stop, randomSeed = 3))
        val run = started.javaClass.methods.singleOrNull { it.name == "getRun" }?.invoke(started) as? AutoCloseable
        try {
            assertTrue(started.javaClass.simpleName in setOf("Running", "Decided"))
        } finally {
            run?.close()
        }
    }

    @Test
    fun `continuation inspection should construct a basis and verify a feasible state`() {
        var polls = 0
        val stop = ExecutionControl { ++polls > 10_000 }
        val state = rowBoundedLpState(stop)

        val report = ExactFeasibilityCapture.continuation(state, stop).jsonObject

        assertTrue(report.getValue("hasVerifiedPoint").jsonPrimitive.boolean)
    }
}

// The engine state of a one-variable model whose row requires at least one.
internal fun rowBoundedLpState(stop: ExecutionControl): Any {
    val problem = Problem.of(
        0,
        1,
        arrayOf(IntDomain(0, 2)),
        listOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)),
    )
    val objective = LinearObjective(intCoefficients = longArrayOf(1))
    val relaxation = MpsLpAdmission.rootRelaxation(problem, objective, stop)
    val model = requireNotNull(NumericalResidualProfile.call(relaxation, "getModel"))
    val authority = Class.forName("com.eignex.klause.lp.engine.LpModelAuthorityKt").methods.single {
        it.name == "authoritativeModel" && it.parameterCount == 1
    }.invoke(null, model)
    val trail = Class.forName("com.eignex.klause.lp.engine.LpBoundTrail").constructors.single {
        it.parameterCount == 1 && it.parameterTypes.single().isInstance(authority)
    }.newInstance(authority)
    return requireNotNull(NumericalResidualProfile.call(trail, "getState"))
}
