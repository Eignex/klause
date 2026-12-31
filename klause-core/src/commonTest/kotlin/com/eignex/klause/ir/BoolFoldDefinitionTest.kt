package com.eignex.klause.ir

import kotlin.test.Test
import kotlin.test.assertContentEquals

class BoolFoldDefinitionTest {
    @Test
    fun `member literals should stay stable after external writes`() {
        val literals = intArrayOf(0, 3)
        val definition = BoolFoldDefinition(2, literals, isAnd = true)

        literals[0] = 1
        definition.lits[1] = 2

        assertContentEquals(intArrayOf(0, 3), definition.lits)
    }
}
