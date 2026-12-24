package com.eignex.klause.bench.profile

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.util.ExecutionControl
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

class ObjectiveSymmetryCaptureTest {
    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `preparation request should select numerical LP only for tolerant models`(exact: Boolean) {
        val mps = """
            NAME          TINY
            ROWS
             N  OBJ
             G  R1
            COLUMNS
             M1        'MARKER'                 'INTORG'
             X1        OBJ       1.0
             X1        R1        1.0
             M2        'MARKER'                 'INTEND'
            RHS
             RHS1      R1        1.0
            BOUNDS
             UP BND1   X1        2.0
            ENDATA
        """.trimIndent()
        val overrides = if (exact) SemanticOverrides(feasibilityTolerance = SourceTolerance()) else SemanticOverrides()
        val compiled = Mps.parse(mps, overrides).toProblem()
        val objective = assertNotNull(compiled.objective?.toLinearObjective())
        var polls = 0
        val stop = ExecutionControl { ++polls > 10_000 }

        val request = ObjectiveSymmetryCapture.preparationRequest(
            compiled.model, objective, "default", stop, PresolveBudget(1_000_000L),
        )

        assertEquals(!exact, request.numericalLp)
    }
}
