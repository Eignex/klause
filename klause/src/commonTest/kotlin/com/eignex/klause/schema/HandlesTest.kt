package com.eignex.klause.schema

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.compile.compile
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.linear.toSample
import com.eignex.klause.solver.pipeline.source
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertIs

class HandlesTest {
    @Test
    fun `shifted float equality should preserve exact bound beyond binary64 precision`() {
        class Direct : VariableSchema() {
            val x by floatVar(-9_007_199_254_740_992.0, -9_007_199_254_740_992.0)
            val rule by constraint { (x + 9_007_199_254_740_992.0) eq -1.0 }
        }

        val result = BacktrackSolver.source(Direct().compile()).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `reified shifted float equality should preserve exact bound beyond binary64 precision`() {
        class Reified : VariableSchema() {
            val x by floatVar(-9_007_199_254_740_992.0, -9_007_199_254_740_992.0)
            val flag by boolVar()
            val rule by constraint { flag iff ((x + 9_007_199_254_740_992.0) eq -1.0) }
        }

        val compiled = Reified().compile()
        val result = assertIs<OpenTheoryResult.Sat>(
            BacktrackSolver.source(compiled).solve(BacktrackParams(randomSeed = 0L)),
        )
        val sample = result.assignment.toSample(compiled.problem)

        assertFalse(sample.boolValue(compiled.boolVarIdByName.getValue("flag")))
    }

    @Test
    fun `combining float terms should retain a nonzero coefficient after cancellation`() {
        val large = 9_007_199_254_740_992.0

        class Cancelled : VariableSchema() {
            val x by floatVar(1.0, 1.0)
            val rule by constraint { (large * x + x - large * x) eq 0.0 }
        }

        val result = BacktrackSolver.source(Cancelled().compile()).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `combining float terms should preserve coefficients beyond binary64 precision`() {
        val large = 9_007_199_254_740_992.0

        class UnroundedCoeff : VariableSchema() {
            val x by floatVar(1.0, 1.0)
            val rule by constraint { (large * x + x) eq large }
        }

        val result = BacktrackSolver.source(UnroundedCoeff().compile()).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Unsat>(result)
    }
}
