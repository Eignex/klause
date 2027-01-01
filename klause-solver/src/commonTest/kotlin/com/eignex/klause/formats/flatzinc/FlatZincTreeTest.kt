package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class FlatZincTreeTest {
    @Test
    fun `a required triangle disconnected from the root should fail during root propagation`() {
        val model = triangleWithBridge(false)

        val result = model.problem.propagate()

        assertIs<PropagationResult.Unsat>(result)
    }

    @Test
    fun `the restored bridge should admit each spanning tree of the triangle`() {
        val model = triangleWithBridge(true)

        val solutions = BacktrackSolver(model.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()

        val triangle = listOf("c", "d", "e").map { model.boolVarsByName.getValue(it) }
        assertEquals(
            setOf(listOf(false, true, true), listOf(true, false, true), listOf(true, true, false)),
            solutions.map { sample -> triangle.map { sample.bools[it] } }.toSet(),
        )
    }

    private fun triangleWithBridge(bridge: Boolean): FlatZincProgram = parseFlatZinc(
        """
        var bool: a;
        var bool: c;
        var bool: d;
        var bool: e;
        constraint klause_tree([1,2,3,4,5], [2,3,4,5,3], 1, [true,true,true,true,true], [a,$bridge,c,d,e]);
        solve satisfy;
        """.trimIndent(),
    )
}
