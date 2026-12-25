package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.bnb.SpatialBnbGraphBuilder
import com.eignex.klause.bnb.SpatialBnbGraphResult
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.minus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NumericalPolynomialExecutionTest {

    private fun rationalDouble(value: SourceValue): Double =
        assertIs<SourceValue.Rational>(value).value.toDouble()

    @Test
    fun `numerical qp presolve removes redundant linear rows before spatial bnb and preserves checked optimum`() {
        val mps = """
            NAME REDUNDANT_QP
            ROWS
             N OBJ
             E R1
             E R2
             E R3
             L R4
            COLUMNS
             X1 R1 1.0
             X1 R3 1.0
             X1 R4 1.0
             X2 R1 1.0
             X2 R2 1.0
             X2 R3 2.0
             X3 R2 1.0
             X3 R3 1.0
             X3 R4 1.0
            RHS
             B R1 3.0
             B R2 4.0
             B R3 7.0
             B R4 10.0
            BOUNDS
             LO B X1 0.0
             UP B X1 10.0
             LO B X2 0.0
             UP B X2 10.0
             LO B X3 0.0
             UP B X3 10.0
            QUADOBJ
             X1 X1 2.0
             X2 X2 2.0
             X3 X3 2.0
            ENDATA
        """.trimIndent()
        val invocation = prepareSource(
            SourceAttachment(Mps.parse(mps), ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
        )
        val route = assertIs<SourceProblemRoute.Polynomial>(invocation.route)
        val quad = requireNotNull(invocation.linearSource)
        val model = route.request.resolvedModel().source

        val prepared = route.request.prepareSource(
            PresolveConfig.DEFAULT,
            invocation.workingLinearObjective,
            ExecutionControl.Never,
            ExecutionControl.Never,
            null,
        )
        assertFalse(prepared.infeasible)
        assertTrue(prepared.problem.factors.size < model.factors.size)

        val unpresolvedGraph = assertIs<SpatialBnbGraphResult.Ready>(
            SpatialBnbGraphBuilder.build(
                problem = model,
                objective = invocation.workingLinearObjective,
                maximize = invocation.maximizeSourceObjective,
                assumptions = Assumptions.None,
                view = quad.view,
                quadratic = quad.quadratic,
                functionReals = quad.functionReals,
            ),
        ).build.graph
        val presolvedGraph = assertIs<SpatialBnbGraphResult.Ready>(
            SpatialBnbGraphBuilder.build(
                problem = prepared.problem,
                objective = invocation.workingLinearObjective,
                maximize = invocation.maximizeSourceObjective,
                assumptions = Assumptions.None,
                view = quad.view,
                quadratic = quad.quadratic,
                functionReals = quad.functionReals,
                sourceFactorIds = prepared.sourceFactorIds,
            ),
        ).build.graph
        assertTrue(presolvedGraph.linearRows.size < unpresolvedGraph.linearRows.size)

        val withPresolve = SourceSetup.execute(
            SourceExecutionRequest(invocation, presolveConfig = PresolveConfig.DEFAULT),
        )
        val withoutPresolve = SourceSetup.execute(
            SourceExecutionRequest(invocation, presolveConfig = PresolveConfig.NONE),
        )

        val optWith = assertIs<SourceAnswer.Optimal>(withPresolve.answer)
        val optWithout = assertIs<SourceAnswer.Optimal>(withoutPresolve.answer)
        assertTrue(assertNotNull(withPresolve.preparationStats).constraintsRemoved > 0)
        assertNotNull(withPresolve.linearSource?.incumbent)
        assertEquals(rationalDouble(optWithout.value), rationalDouble(optWith.value), 1e-4)
        assertEquals(26.0 / 3.0, rationalDouble(optWith.value), 1e-3)
    }

    @Test
    fun `numerical miqp reconstructs eliminated integer columns before source witness check`() {
        val mps = """
            NAME MIQP_AFFINE
            ROWS
             N OBJ
             E LINK
             L CAP
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                Y1 LINK 1.0
                Y2 LINK -1.0
                Y2 CAP 1.0
                MARK1 'MARKER' 'INTEND'
                X1 OBJ 0.0
                X1 CAP 1.0
            RHS
             B LINK 1.0
             B CAP 5.0
            BOUNDS
             LO B Y1 0.0
             UP B Y1 4.0
             LO B Y2 0.0
             UP B Y2 4.0
             LO B X1 1.0
             UP B X1 5.0
            QUADOBJ
             X1 X1 2.0
            ENDATA
        """.trimIndent()
        val invocation = prepareSource(
            SourceAttachment(Mps.parse(mps), ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
        )
        val route = assertIs<SourceProblemRoute.Polynomial>(invocation.route)
        val prepared = route.request.prepareSource(
            PresolveConfig.DEFAULT,
            invocation.workingLinearObjective,
            ExecutionControl.Never,
            ExecutionControl.Never,
            null,
        )
        assertFalse(prepared.infeasible)
        assertFalse(prepared.rebuild.isEmpty)

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, presolveConfig = PresolveConfig.DEFAULT),
        )

        val opt = assertIs<SourceAnswer.Optimal>(result.answer)
        assertEquals(1.0, rationalDouble(opt.value), 1e-4)
        val incumbent = assertNotNull(result.linearSource?.incumbent)
        assertEquals(BigFraction.ONE, incumbent.values[0] - incumbent.values[1])
    }

    @Test
    fun `numerical miqp with tolerance-feasible large-coefficient integer row is not refuted by presolve`() {
        val mps = """
            NAME TOL_MIQP
            ROWS
             N OBJ
             E HUGE
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                Y HUGE 100000000.0
                MARK1 'MARKER' 'INTEND'
                X OBJ 0.0
            RHS
             B HUGE 100000001.0
            BOUNDS
             LO B Y 0.0
             UP B Y 2.0
             LO B X 2.0
             UP B X 4.0
            QUADOBJ
             X X 2.0
            ENDATA
        """.trimIndent()
        val invocation = prepareSource(
            SourceAttachment(Mps.parse(mps), ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, presolveConfig = PresolveConfig.DEFAULT),
        )

        val opt = assertIs<SourceAnswer.Optimal>(result.answer)
        assertEquals(4.0, rationalDouble(opt.value), 1e-4)
        assertNotNull(result.linearSource?.incumbent)
    }

    @Test
    fun `numerical miqp does not refute tolerance-feasible large-coefficient integer equalities via affine elimination`() {
        val mps = """
            NAME TOL_AFFINE_MIQP
            ROWS
             N OBJ
             E E1
             E E2
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                X1 E1 1.0
                X1 E2 1.0
                Y1 E1 100000000.0
                Y1 E2 100000000.0
                MARK1 'MARKER' 'INTEND'
                Z OBJ 0.0
            RHS
             B E1 100000001.0
             B E2 100000002.0
            BOUNDS
             LO B X1 0.0
             UP B X1 3.0
             LO B Y1 0.0
             UP B Y1 3.0
             LO B Z 2.0
             UP B Z 4.0
            QUADOBJ
             Z Z 2.0
            ENDATA
        """.trimIndent()
        val invocation = prepareSource(
            SourceAttachment(Mps.parse(mps), ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, presolveConfig = PresolveConfig.DEFAULT),
        )

        val opt = assertIs<SourceAnswer.Optimal>(result.answer)
        assertEquals(4.0, rationalDouble(opt.value), 1e-4)
        assertNotNull(result.linearSource?.incumbent)
    }

    @Test
    fun `numerical miqp does not refute tolerance-feasible large-coefficient row via affine aliasing`() {
        val mps = """
            NAME TOL_ALIAS_MIQP
            ROWS
             N OBJ
             E EQ
             E HUGE
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                X1 EQ 1.0
                X1 HUGE 100000000.0
                Y1 EQ -1.0
                Y1 HUGE -100000000.0
                MARK1 'MARKER' 'INTEND'
                Z OBJ 0.0
            RHS
             B EQ 0.0
             B HUGE 1.0
            BOUNDS
             LO B X1 0.0
             UP B X1 3.0
             LO B Y1 0.0
             UP B Y1 3.0
             LO B Z 2.0
             UP B Z 4.0
            QUADOBJ
             Z Z 2.0
            ENDATA
        """.trimIndent()
        val invocation = prepareSource(
            SourceAttachment(Mps.parse(mps), ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
        )

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, presolveConfig = PresolveConfig.DEFAULT),
        )

        val opt = assertIs<SourceAnswer.Optimal>(result.answer)
        assertEquals(4.0, rationalDouble(opt.value), 1e-4)
        assertNotNull(result.linearSource?.incumbent)
    }

    @Test
    fun `numerical qp skips presolve when disabled or when assumptions are present`() {
        val mps = """
            NAME ASSUME_MIQP
            ROWS
             N OBJ
             E LINK
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                Y1 LINK 1.0
                Y2 LINK -1.0
                MARK1 'MARKER' 'INTEND'
                X OBJ 0.0
            RHS
             B LINK 1.0
            BOUNDS
             LO B Y1 0.0
             UP B Y1 3.0
             LO B Y2 0.0
             UP B Y2 3.0
             LO B X 1.0
             UP B X 3.0
            QUADOBJ
             X X 2.0
            ENDATA
        """.trimIndent()
        val invocation = prepareSource(
            SourceAttachment(Mps.parse(mps), ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
        )
        val params = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(
                backtrack = BacktrackParams(assumptions = Assumptions(ints = mapOf(0 to 2L))),
            ),
        )

        val assumed = SourceSetup.execute(
            SourceExecutionRequest(invocation, polynomial = params, presolveConfig = PresolveConfig.DEFAULT),
        )
        val disabled = SourceSetup.execute(
            SourceExecutionRequest(invocation, presolveConfig = PresolveConfig.NONE),
        )

        val incAssumed = assertIs<SourceAnswer.Incumbent>(assumed.answer)
        val optDisabled = assertIs<SourceAnswer.Optimal>(disabled.answer)
        assertEquals(0, assertNotNull(assumed.preparationStats).constraintsRemoved)
        assertEquals(0, assertNotNull(disabled.preparationStats).constraintsRemoved)
        assertEquals(1.0, rationalDouble(incAssumed.value), 1e-4)
        assertEquals(1.0, rationalDouble(optDisabled.value), 1e-4)
    }

    @Test
    fun `numerical quadratic lowering places representable real variable bounds directly on columns`() {
        val mps = """
            NAME MIQP_BOUNDS
            ROWS
             N OBJ
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                Y OBJ 1.0
                MARK1 'MARKER' 'INTEND'
                X OBJ 0.0
            BOUNDS
             LO B Y 0.0
             UP B Y 1.0
             LO B X 2.5
             UP B X 7.5
            QUADOBJ
             X X 2.0
            ENDATA
        """.trimIndent()
        val invocation = prepareSource(
            SourceAttachment(Mps.parse(mps), ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
        )
        val model = assertIs<SourceProblemRoute.Polynomial>(invocation.route).request.resolvedModel().source

        assertTrue(model.numRealVars >= 1)
        assertEquals(2.5, model.realLower[0])
        assertEquals(7.5, model.realUpper[0])
    }
}
