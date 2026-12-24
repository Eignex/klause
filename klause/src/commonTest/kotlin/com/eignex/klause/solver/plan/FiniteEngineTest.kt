package com.eignex.klause.solver.plan

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class FiniteEngineTest {
    @Test
    fun `every accepted name should select its engine in any letter case`() {
        val names = mapOf(
            FiniteEngine.FIXED to listOf("fixed"),
            FiniteEngine.BACKTRACK to listOf("backtrack", "bt", "cp", "CP"),
            FiniteEngine.LOCAL_SEARCH to listOf("localsearch", "ls", "local-search", "Local-Search"),
            FiniteEngine.MIXED to listOf("mixed", "portfolio", "pf"),
            FiniteEngine.ALNS to listOf("alns", "lns", "hybrid-lns"),
        )

        for ((engine, accepted) in names) {
            for (name in accepted) assertEquals(engine, FiniteEngine.of(name), name)
        }
    }

    @Test
    fun `an unknown name should select no engine`() {
        for (name in listOf("", "fd", "default", " cp")) assertNull(FiniteEngine.of(name), name)
    }

    @Test
    fun `short ids should keep the labels benchmark records use`() {
        assertEquals(listOf("fixed", "cp", "ls", "mixed", "alns"), FiniteEngine.entries.map { it.shortId })
    }
}
