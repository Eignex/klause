package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.solveSample
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.tolerantAcceptance
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class FlatZincIntegerFloatImagesTest {
    @Test
    fun `products of integer images and singletons should admit residuals within the default tolerance`() {
        val cases = listOf(
            "var 0.1..0.1: x; constraint float_times(x, 0.1, 0.01);",
            "var 1..1: i; var float: x; constraint int2float(i, x); constraint float_times(x, 1.0, 1.00000005);",
        )
        for (source in cases) {
            val problem = parseFlatZinc("$source solve satisfy;").problem
            val solver = BacktrackSolver.withLp(problem.bake(), LpSolveContext.finite(numerical = true))

            val result = solver.solve(BacktrackParams(randomSeed = 0L, toleranceCheck = tolerantAcceptance(problem)))

            assertIs<SolveResult.Sat>(result, source)
        }
    }

    // Binary64 `0.01 * 200` exceeds the declared bound `2.0` by `3/72057594037927936`.
    private val roundedBound = """
        var {50, 100, 200}: n;
        var 50.0..200.0: raw;
        var 0.5..2.0: scaled;
        constraint int2float(n, raw);
        constraint float_lin_eq([0.01, -1.0], [raw, scaled], 0.0);
        solve satisfy;
    """.trimIndent()

    @Test
    fun `a rounded bound within the declared slack should keep the original representation`() {
        val program = parseFlatZinc(roundedBound)

        assertEquals(2, program.problem.numRealVars)
    }

    @Test
    fun `rounded derived bounds should preserve exact source intake and a private grid view`() {
        val program = parseFlatZinc(roundedBound,
            semanticOverrides = SemanticOverrides(feasibilityTolerance = SourceTolerance()))

        val exact = parseFlatZinc(roundedBound, exactFloats = true).sourceProgram
        assertTrue(exact.problem.realLower.contentEquals(doubleArrayOf(50.0, 0.5)))
        assertTrue(exact.problem.realUpper.contentEquals(doubleArrayOf(200.0, 2.0)))
        assertTrue(program.problem.realUpper.contentEquals(exact.problem.realUpper))
    }

    @Test
    fun `scaled integer products should retain values through array aliases`() {
        for (exact in listOf(false, true)) {
            val program = parseFlatZinc(
                """
                var 3..3: n;
                var 2..2: m;
                var float: raw_x;
                var float: raw_y;
                var 0.0..1.0: x;
                var 0.0..1.0: y;
                var 0.0..1.0: z :: output_var;
                array[1..1] of var float: values = [x];
                constraint float_times(y, values[1], z);
                constraint float_lin_eq([0.125, -1.0], [raw_x, x], 0.0);
                constraint float_lin_eq([1.0, -0.25], [y, raw_y], 0.0);
                constraint int2float(n, raw_x);
                constraint int2float(m, raw_y);
                solve satisfy;
                """.trimIndent(),
                exactFloats = exact,
            )

            val params = BacktrackParams(randomSeed = 0L)
            val result = BacktrackSolver.source(program.problem).solveSample(params)

            val assignment = assertIs<SolveResult.Sat>(result).assignment
            val output = writeFlatZincSolution(program, assignment).lineSequence().single { it.startsWith("z = ") }
            val z = output.removePrefix("z = ").removeSuffix(";").toDouble()
            assertEquals(0.1875, z, if (exact) 0.0 else 1e-7)
        }
    }

    @Test
    fun `scaled products should not round the integer times the source scale`() {
        val program = parseFlatZinc(
            """
            var 3..3: n;
            var float: raw;
            var float: scaled;
            var 0.0..1.0: y;
            var float: z;
            constraint float_times(scaled, y, z);
            constraint float_lin_eq([0.1, -1.0], [raw, scaled], 0.0);
            constraint int2float(n, raw);
            constraint float_eq(y, 0.5);
            constraint float_eq(z, 0.15);
            solve satisfy;
            """.trimIndent(),
            exactFloats = true,
        )

        val result = BacktrackSolver.source(program.problem).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `integer image float squares should retain repeated source operands`() {
        for (exact in listOf(false, true)) {
            val program = parseFlatZinc(
                """var 1..3: n; var float: x; var float: z;
                    constraint int2float(n, x); constraint float_times(x, x, z);
                    constraint float_eq(z, 4.0); solve satisfy;""",
                exactFloats = exact,
            )
            val source = program.problem.factors.filterIsInstance<Product>().single()
            assertEquals(program.floatVarsByName.getValue("x").varId, source.b)
            if (source.isReal) assertEquals(source.a, source.b)
            else assertEquals(program.intVarsByName.getValue("n"), source.intOperand)
            val invocation = prepareSource(SourceAttachment(program.problem), engine = FiniteEngine.LOCAL_SEARCH)
            val route = assertIs<SourceProblemRoute.Finite>(invocation.route)
            val problem = route.problem
            val product = problem.factors.filterIsInstance<Product>().single { it.isInteger }
            assertEquals(product.a, product.b)
            val scoring = assertNotNull(route.preparedPlan.finiteFactorProjections)
            val state = LocalSearchState(LocalSearchModel.open(problem, scoring), Random(1))
            val session = PropagationSession(PropagationProblem(problem, scoring))
            session.pinInt(product.a, 2)
            session.pinInt(product.result, 4)
            for (id in 0 until problem.numIntVars) state.assignment.setInt(id, state.rootDomains[id].min)
            for (id in 0 until problem.numBoolVars) {
                state.assignment.setBool(id, session.boolValue(id) ?: false)
            }
            state.assignment.setInt(product.a, 2)
            state.assignment.setInt(product.result, 4)
            state.assignment.setReal(source.b, 2.0)
            state.assignment.setReal(source.result, 4.0)
            state.recompute()
            assertEquals(0L, state.cost)

            val move = state.synthesizeChannelingMove(product.a, 3)
            val predicted = state.netDelta(move)
            state.apply(move)
            val committed = state.cost
            state.recompute()
            assertEquals(committed, state.cost)

            assertEquals(3L * 3L - 4L, state.factorDegree[problem.factors.indexOf(product)].toLong())
            assertEquals(committed, predicted)
        }
    }
}
