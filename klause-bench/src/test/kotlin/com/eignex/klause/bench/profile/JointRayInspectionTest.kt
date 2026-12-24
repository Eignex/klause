package com.eignex.klause.bench.profile

import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.put
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import org.junit.jupiter.params.provider.ValueSource
import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class JointRayInspectionTest {
    @Test
    fun `decoded ray should preserve finite values and signed zero`() {
        val ray = doubleArrayOf(0.0, -0.0, 1.5, Double.MIN_VALUE, Double.MAX_VALUE)
        val bits = assertNotNull(JointRepairLpCapture.rayBits(ray, ray.size))

        val decoded = JointRayInspection.decodeRay(bits, ray.size)

        assertContentEquals(ray, assertNotNull(decoded))
    }

    @ParameterizedTest
    @ValueSource(strings = ["7ff0000000000000", "fff0000000000000", "7ff8000000000000", "3f90", "zzzzzzzzzzzzzzzz"])
    fun `nonfinite or malformed ray bits should be unavailable`(bits: String) {
        val decoded = JointRayInspection.decodeRay(listOf(bits), 1)

        assertNull(decoded)
    }

    @ParameterizedTest
    @CsvSource("0,0", "2,1", "4097,4097")
    fun `unsupported decoded dimensions should be unavailable`(size: Int, rows: Int) {
        val bits = List(size) { "0000000000000000" }

        val decoded = JointRayInspection.decodeRay(bits, rows)

        assertNull(decoded)
    }

    @Test
    fun `ray inspection should verify a captured exact state with current reconstruction constructors`() {
        val problem = Problem.of(
            0,
            1,
            arrayOf(IntDomain(0, 2)),
            listOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        var polls = 0
        val stop = ExecutionControl { ++polls > 10_000 }
        val relaxation = MpsLpAdmission.rootRelaxation(problem, objective, stop)
        val model = requireNotNull(NumericalResidualProfile.call(relaxation, "getModel"))
        val authority = Class.forName("com.eignex.klause.lp.engine.LpModelAuthorityKt").methods.single {
            it.name == "authoritativeModel" && it.parameterCount == 1
        }.invoke(null, model)
        val trail = Class.forName("com.eignex.klause.lp.engine.LpBoundTrail").constructors.single {
            it.parameterCount == 1 && it.parameterTypes.single().isInstance(authority)
        }.newInstance(authority)
        val state = requireNotNull(NumericalResidualProfile.call(trail, "getState"))
        val exact = requireNotNull(NumericalResidualProfile.call(state, "getModel"))
        val rows = NumericalResidualProfile.call(exact, "getM") as Int
        val columns = NumericalResidualProfile.call(exact, "getN") as Int
        val snapshotBytes = ExactFeasibilityCapture.encode(state)
        val out = Files.createTempDirectory("joint-ray-inspection-test").toFile()
        try {
            out.resolve("conditional-0.klexact").writeBytes(snapshotBytes)
            val rayBits = assertNotNull(JointRepairLpCapture.rayBits(DoubleArray(rows) { 1.0 }, rows))
            out.resolve("conditional-0-ray.json").writeText(buildJsonObject {
                put("conditionId", 0)
                put("snapshotSha256", sha256(snapshotBytes))
                put("scope", "test")
                put("stateIdentity", buildJsonObject {
                    put("rows", rows)
                    put("columns", columns)
                    for (part in listOf("Matrix", "Bound", "Objective", "Pop", "Row")) {
                        val revision = NumericalResidualProfile.call(state, "get${part}Revision") as Long
                        put(part.lowercase() + "Revision", revision)
                    }
                })
                put("rayBits", JsonArray(rayBits.map(::JsonPrimitive)))
            }.toString())

            JointRayInspection.inspect(out, stop)

            val report = Reports.json.parseToJsonElement(out.resolve("ray-inspection.json").readText()).jsonObject
            val rays = report.getValue("rays").jsonArray
            assertEquals(1, rays.size)
            assertEquals(2, rays.single().jsonObject.getValue("candidates").jsonArray.size)
        } finally {
            out.deleteRecursively()
        }
    }
}
