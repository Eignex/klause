package com.eignex.klause.formats.xcsp3

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertIs

class Xcsp3SelectionTest {
    @Test
    fun `empty constant matrix selection should be unsatisfiable`() {
        for (rows in listOf(emptyList(), listOf(intArrayOf(), intArrayOf()))) {
            val builder = Compiler.Builder()
            val row = builder.newInt(0, 1)
            val column = builder.newInt(0, 1)
            val value = builder.newInt(0, 1)
            builder.elementConstantMatrix(rows, row, column, value, rowOffset = 0, columnOffset = 0)

            val result = BacktrackSolver(builder.build().problem.bake()).solve(BacktrackParams(randomSeed = 0L))

            assertIs<SolveResult.Unsat>(result)
        }
    }
}
