package com.eignex.klause.bench.metric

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
}
