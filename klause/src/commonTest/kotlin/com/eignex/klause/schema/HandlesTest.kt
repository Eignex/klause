package com.eignex.klause.schema

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.compile.compile
import com.eignex.klause.result.OpenTheoryResult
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

        val direct = BacktrackSolver.source(Direct().compile()).solve(BacktrackParams(randomSeed = 0L))
        assertIs<OpenTheoryResult.Unsat>(direct)

        class Reified : VariableSchema() {
            val x by floatVar(-9_007_199_254_740_992.0, -9_007_199_254_740_992.0)
            val flag by boolVar()
            val rule by constraint { flag iff ((x + 9_007_199_254_740_992.0) eq -1.0) }
        }

        val compiled = Reified().compile()
        val reified = assertIs<OpenTheoryResult.Sat>(
            BacktrackSolver.source(compiled).solve(BacktrackParams(randomSeed = 0L)),
        )
        assertFalse(reified.assignment.boolValue(compiled.boolVarIdByName.getValue("flag")))
    }

    @Test
    fun `combining float terms should retain nonzero coefficients without binary64 cancellation`() {
        val large = 9_007_199_254_740_992.0

        class Cancelled : VariableSchema() {
            val x by floatVar(1.0, 1.0)
            val rule by constraint { (large * x + x - large * x) eq 0.0 }
        }

        val cancelled = BacktrackSolver.source(Cancelled().compile()).solve(BacktrackParams(randomSeed = 0L))
        assertIs<OpenTheoryResult.Unsat>(cancelled)

        class UnroundedCoeff : VariableSchema() {
            val x by floatVar(1.0, 1.0)
            val rule by constraint { (large * x + x) eq large }
        }

        val unrounded = BacktrackSolver.source(UnroundedCoeff().compile()).solve(BacktrackParams(randomSeed = 0L))
        assertIs<OpenTheoryResult.Unsat>(unrounded)
    }
}
