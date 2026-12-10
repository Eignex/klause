package com.eignex.klause.lp.cut

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NumericalMpsCutsTest {
    @Test
    fun `mixed rounding should preserve an accepted point on the source tolerance boundary`() {
        val policy = SemanticOverrides(feasibilityTolerance = SourceTolerance(
            absolute = SemanticRational.of(BIG_ONE, bigIntOf(10L)),
        ))
        val mps = Mps.parse(
            "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 1 R 1\n" +
                " M1 'MARKER' 'INTEND'\n Y R 1\nRHS\n RHS R 0.5\n" +
                "BOUNDS\n BV B X\n LO B Y 0\nENDATA", policy,
        )
        val source = assertNotNull(mps.toLinearSourceProblem())
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val objective = assertNotNull(view.objective).toLinearObjective()
        val relaxation = CpToLpRelaxation(view.model, objective).build(PropagationSession(view.model))
        val integer = relaxation.intColOf.single()
        val real = relaxation.colRealId.indexOf(0)
        val primal = DoubleArray(relaxation.model.n).also { it[integer] = 0.5 }
        val boundary = BigFraction.of(bigIntOf(2L), bigIntOf(5L))
        val witness = assertNotNull(source.checkMpsWitness(listOf(BigFraction.ZERO, boundary)))

        val cut = assertNotNull(NumericalMpsCuts(NumericalMpsCutSource(source, view.columns)).select(
            relaxation, primal, ExecutionControl.Never,
        ) {})
        val activity = cut.columns.indices.fold(BigFraction.ZERO) { sum, index ->
            val coefficient = assertNotNull(BigFraction.ofDouble(cut.coefficients[index]))
            sum + coefficient * if (cut.columns[index] == real) boundary else BigFraction.ZERO
        }

        assertFalse(witness.exact)
        assertTrue(activity <= assertNotNull(BigFraction.ofDouble(cut.rhs)))
    }
}
