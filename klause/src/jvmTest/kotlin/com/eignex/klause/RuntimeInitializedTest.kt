package com.eignex.klause

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.compile.compile
import com.eignex.klause.model.FloatSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.FloatHandle
import com.eignex.klause.schema.eq
import com.eignex.klause.schema.times
import com.eignex.klause.solver.pipeline.solveSample
import com.eignex.klause.solver.pipeline.source
import com.eignex.skema.SchemaDef
import org.junit.BeforeClass

/** Initializes the shared runtime through inherited JUnit class setup. */
@Suppress("EXPECT_ACTUAL_CLASSIFIERS_ARE_IN_BETA_WARNING")
actual abstract class RuntimeInitializedTest protected actual constructor() {
    companion object {
        private val warmed = lazy {
            val x = FloatHandle("x", -1.0, 1.0)
            val y = FloatHandle("y", 0.0, 1.0)
            val compiled = SchemaDef<SchemaEntry>(
                mapOf(
                    "x" to FloatSpec(-1.0, 1.0),
                    "y" to FloatSpec(0.0, 1.0),
                    "square" to NamedConstraint((x * x) eq y),
                ),
            ).compile()
            check(BacktrackSolver.source(compiled).solveSample(BacktrackParams(randomSeed = 0L)) is SolveResult.Sat)
        }

        @BeforeClass
        @JvmStatic
        fun initializeSolverRuntime() {
            warmed.value
        }
    }
}
