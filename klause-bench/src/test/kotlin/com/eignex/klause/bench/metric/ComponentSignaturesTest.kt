package com.eignex.klause.bench.metric

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.corpus
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.bench.runner.Budget
import com.eignex.klause.bench.runner.ResolvedProblem
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals

class ComponentSignaturesTest {
    @Test
    fun `component signatures should extract presolve digests and ignore timing stats`() {
        val base = mapOf(
            "presolvedModelSignature" to "a".repeat(64),
            "presolveOutcomesSignature" to "b".repeat(64),
            "presolveChargesSignature" to "c".repeat(64),
            "presolvePassSignature_bve" to "d".repeat(64),
            "presolveStageSignature_SOURCE_ENCODER" to "e".repeat(64),
            "nodes" to "42",
            "lpSolves" to "3",
            "solveTime" to "0.01",
            "lpSolveMs" to "1",
        )
        val slower = base + mapOf("solveTime" to "9.99", "lpSolveMs" to "900")
        val moreNodes = base + mapOf("nodes" to "43")

        val baseSigs = ComponentSignatures.fromStats(base)
        val slowerSigs = ComponentSignatures.fromStats(slower)
        val nodeSigs = ComponentSignatures.fromStats(moreNodes)

        assertEquals(baseSigs, slowerSigs)
        assertEquals("a".repeat(64), baseSigs["presolvedModel"])
        assertEquals("b".repeat(64), baseSigs["presolveOutcomes"])
        assertEquals("c".repeat(64), baseSigs["presolveCharges"])
        assertEquals("d".repeat(64), baseSigs["presolve.pass.bve"])
        assertEquals("e".repeat(64), baseSigs["presolve.stage.SOURCE_ENCODER"])
        assertEquals(baseSigs["lp"], nodeSigs["lp"])
        assertNotEquals(baseSigs["search"], nodeSigs["search"])
    }

    @Test
    fun `search signature should ignore latency buckets and keep work counters`() {
        val fast = mapOf(
            "nodes" to "12",
            "nativeInprocessParityVisits" to "40",
            "nativeInprocessParityLatencyUnder1ms" to "1",
        )
        val slow = fast - "nativeInprocessParityLatencyUnder1ms" + ("nativeInprocessParityLatencyUnder10ms" to "1")
        val moreWork = fast + ("nativeInprocessParityVisits" to "41")

        val signature = ComponentSignatures.fromStats(fast)["search"]

        assertEquals(signature, ComponentSignatures.fromStats(slow)["search"])
        assertNotEquals(signature, ComponentSignatures.fromStats(moreWork)["search"])
    }

    @Test
    fun `solve record should retain component signatures across JSON serialization`() {
        val stats = listOf(
            "%%%mzn-stat: presolvedModelSignature=${"1".repeat(64)}",
            "%%%mzn-stat: presolveOutcomesSignature=${"2".repeat(64)}",
            "%%%mzn-stat: presolveChargesSignature=${"3".repeat(64)}",
            "%%%mzn-stat: nodes=10",
        ).joinToString("\n")
        val invocation = SolverInvocation.invoke(
            listOf("sh", "-c", "printf '%s\\n' '$stats'"),
            SolverInvocation.Dialect.MINIZINC,
        )
        val ref = ProblemRef("sig", Format.DIMACS, corpus("dimacs/php4.cnf"), Category.CSP, Expected.Unknown)
        val (record, _) = SolveMetric.solve(
            ResolvedProblem(ref, lazy { error("subprocess input stays lazy") }),
            SolverInvocation.Settings(engine = "fixed"),
            Budget(1000),
            "time",
            "revision",
            installedBuild = { null },
            invoke = { _, _, _, _ -> invocation },
        )

        val restored = Reports.json.decodeFromString<SolveRecord>(Reports.json.encodeToString(record))

        assertEquals("1".repeat(64), restored.componentSignatures["presolvedModel"])
        assertEquals("2".repeat(64), restored.componentSignatures["presolveOutcomes"])
        assertEquals("3".repeat(64), restored.componentSignatures["presolveCharges"])
        assertEquals(64, restored.componentSignatures.getValue("search").length)
    }
}
