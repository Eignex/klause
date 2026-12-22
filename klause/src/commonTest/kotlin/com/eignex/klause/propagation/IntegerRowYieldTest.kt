package com.eignex.klause.propagation

import kotlin.test.Test
import kotlin.test.assertEquals

class IntegerRowYieldTest {
    @Test
    fun `rows of a depth without upkeep evidence should be stored`() {
        val yields = IntegerRowYield()
        repeat(200_000) { yields.noteUpkeep(1) }
        repeat(1_000) { yields.noteUseful(1) }

        assertEquals(32, (1..32).count { yields.admits(24) })
    }

    @Test
    fun `deep rows should be stored while they tighten nearly as often as shallow ones`() {
        assertEquals(32, storedDeepRows(usefulDeep = 500))
    }

    @Test
    fun `deep rows should only be sampled once they tighten far less often than shallow ones`() {
        assertEquals(2, storedDeepRows(usefulDeep = 10))
    }

    private fun storedDeepRows(usefulDeep: Int): Int {
        val yields = IntegerRowYield()
        repeat(200_000) {
            yields.noteUpkeep(1)
            yields.noteUpkeep(24)
        }
        repeat(1_000) { yields.noteUseful(1) }
        repeat(usefulDeep) { yields.noteUseful(24) }
        return (1..32).count { yields.admits(24) }
    }
}
