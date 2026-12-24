package com.eignex.klause.bench.profile

import com.eignex.klause.bench.report.Reports
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlinx.serialization.json.double
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class MpsLpQueryTest {
    @Test
    fun `query measurement should run root bound and node pruning across query policies`() {
        val problem = Problem.of(
            0,
            1,
            arrayOf(IntDomain(0, 2)),
            listOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val out = Files.createTempDirectory("mps-lp-query-test").toFile()
        try {
            fun pollLimit(): ExecutionControl {
                var polls = 0
                return ExecutionControl { ++polls > 10_000 }
            }
            MpsLpQuery.measure(
                problem,
                objective,
                out,
                modes = listOf("full-cold", "checkpoint-session"),
                containingStop = ::pollLimit,
                queryStop = ::pollLimit,
            )

            val records = out.resolve("queries.jsonl").readLines()
                .filter { it.isNotBlank() }
                .map { Reports.json.parseToJsonElement(it).jsonObject }
            assertEquals(
                setOf("full-cold", "checkpoint-session"),
                records.map { it.getValue("mode").jsonPrimitive.content }.toSet(),
            )
            assertTrue(records.all { it.getValue("checkedNativeLowerBound").jsonPrimitive.double == 1.0 })
        } finally {
            out.deleteRecursively()
        }
    }
}
