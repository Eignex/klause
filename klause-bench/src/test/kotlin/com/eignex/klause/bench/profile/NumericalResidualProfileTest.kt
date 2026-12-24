package com.eignex.klause.bench.profile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonPrimitive
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class NumericalResidualProfileTest {
    @ParameterizedTest
    @ValueSource(strings = ["NaN", "Infinity", "-Infinity"])
    fun `nonfinite statistics should serialize as strings`(value: String) {
        val number = value.toDouble()
        val statistics = mapOf("double" to number, "float" to number.toFloat(),
            "array" to doubleArrayOf(number))

        val encoded = NumericalResidualProfile.json(statistics).toString()

        val expected = Json.parseToJsonElement("""{"double":"$value","float":"$value","array":["$value"]}""")
        assertEquals(expected, Json.parseToJsonElement(encoded))
    }

    @Test
    fun `finite statistics should preserve numeric values`() {
        val statistics = doubleArrayOf(-1.5, 0.0, 2.0)

        val encoded = NumericalResidualProfile.json(statistics).toString()

        assertEquals(JsonArray(statistics.map(::JsonPrimitive)), Json.parseToJsonElement(encoded))
    }

    @Test
    fun `probe should construct the wrapped basis solver during backtrack LP optimization`() {
        val problem = Problem.of(
            0,
            2,
            arrayOf(IntDomain(0, 5), IntDomain(0, 5)),
            listOf(
                Linear(intArrayOf(2, 1), intArrayOf(0, 1), LinearOp.GE, 3),
                Linear(intArrayOf(1, 2), intArrayOf(0, 1), LinearOp.GE, 3),
            ),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1))
        val probe = NumericalResidualProfile.Probe()
        val solver = BacktrackSolver(problem.bake())
        NumericalResidualProfile.set(solver, "lpSolveContext", probe.context)
        var polls = 0
        val stop = ExecutionControl { ++polls > 10_000 }

        val result = solver.minimize(
            objective,
            BacktrackParams(lpPlan = LpPlan(bounding = true), randomSeed = 3, cancellation = stop),
        )

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(2.0, optimal.objective)
        assertEquals(1L, optimal.sample.intValue(0))
        assertEquals(1L, optimal.sample.intValue(1))
        assertTrue(probe.solves.isNotEmpty())
        assertTrue(probe.builds.isNotEmpty())
    }
}
