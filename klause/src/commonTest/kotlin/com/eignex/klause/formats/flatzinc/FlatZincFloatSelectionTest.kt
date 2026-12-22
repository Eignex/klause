package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.table.Element
import com.eignex.klause.formats.json.ProblemJson
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.ExecutionOptions
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.solver.pipeline.SourceExecutionCallbacks
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.execute
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class FlatZincFloatSelectionTest {
    @Test
    fun `tied extrema should enumerate each discrete source assignment once`() {
        val program = parseFlatZinc(
            """
            var 0..1: i;
            var 1.0..1.0: x;
            var 1.0..1.0: r;
            constraint float_max(x, 1.0, r);
            solve satisfy;
            """.trimIndent(),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(program.sourceAttachment(), ExecutionOperation.ENUMERATE, FiniteEngine.FIXED),
        )
        val values = mutableListOf<Long>()

        SourceSetup.execute(
            SourceExecutionRequest(invocation, ExecutionOptions()),
            SourceExecutionCallbacks(finite = FiniteSolveCallbacks({ values.add(it.intValue(0)) }, {})),
        )

        assertEquals(listOf(0L, 1L), values.sorted())
    }

    @Test
    fun `serialized real extrema should preserve their literal operand`() {
        val source = parseFlatZinc(
            "var 0.0..1.0: x; var float: r; constraint float_max(x, 1.5, r); solve satisfy;",
            exactFloats = true,
        ).problem
        val json = ProblemJson.default
        val restored = json.decodeFromString(json.encodeToString(source))

        val result = BacktrackSolver.source(restored).solve(BacktrackParams(randomSeed = 0L))

        assertEquals("3/2", assertIs<OpenTheoryResult.Sat>(result).assignment.realValue(1))
    }

    @Test
    fun `exact float selection should retain an affine integer image`() {
        val program =
            parseFlatZinc(
                """
            var 0..3: n;
            var 2..2: i;
            var float: raw;
            var float: scaled;
            constraint int2float(n, raw);
            constraint float_lin_eq([0.125, -1.0], [raw, scaled], 0.0);
            constraint array_float_element(i, [0.125, 0.375], scaled);
            solve satisfy;
                """.trimIndent(),
                exactFloats = true,
            )

        val result = BacktrackSolver(program.problem.bake()).solve(BacktrackParams(randomSeed = 0))

        assertEquals(3L, assertIs<SolveResult.Sat>(result).assignment.intValue(program.intVarsByName.getValue("n")))
    }

    @Test
    fun `exact float selection should retain its binary64 source entry`() {
        val program =
            parseFlatZinc(
                """
            var 2..2: i;
            var 0.0..1.0: x;
            constraint array_float_element(i, [0.125, 0.375, 0.125], x);
            solve satisfy;
                """.trimIndent(),
                exactFloats = true,
            )

        val result = BacktrackSolver(program.problem.bake()).solve(BacktrackParams(randomSeed = 0))

        val value = program.floatVarsByName.getValue("x")
        assertEquals(0.375, assertIs<SolveResult.Sat>(result).assignment.reals[value.varId])
        assertEquals(1, program.problem.factors.count { it is Element && it.isReal })
    }

    @Test
    fun `float selection should preserve repeated entries over a wide source index`() {
        val model = FlatZincParser(
            FlatZincLexer(
                """
            var 0..4294967297: i;
            var 0.0..1.0: x;
            constraint array_float_element(i, [0.0, 0.5, 0.5, 1.0], x);
            solve satisfy;
                """.trimIndent(),
            ),
        ).parse()
        val program = FlatZincCompiler(model).compile()
        val value = program.floatVarsByName.getValue("x")
        val index = program.intVarsByName.getValue("i")
        val solver = BacktrackSolver(program.problem.bake())

        for ((selected, expected) in listOf(1L to 0.0, 2L to 0.5, 3L to 0.5, 4L to 1.0)) {
            val result = solver.solve(
                BacktrackParams(
                    randomSeed = 0,
                    assumptions = Assumptions(ints = mapOf(index to selected)),
                ),
            )

            val sample = assertIs<SolveResult.Sat>(result).assignment
            assertEquals(expected, sample.approximateRealValue(value.varId))
        }
        assertEquals(1, program.problem.factors.count { it is Element && it.isReal })
    }

    @Test
    fun `float selection should exclude source indexes outside the array`() {
        val model = FlatZincParser(
            FlatZincLexer(
                """
            var 0..3: i;
            var 0.0..1.0: x;
            constraint array_float_element(i, [0.0, 1.0], x);
            solve satisfy;
                """.trimIndent(),
            ),
        ).parse()
        val program = FlatZincCompiler(model).compile()
        val index = program.intVarsByName.getValue("i")
        val solver = BacktrackSolver(program.problem.bake())

        for (selected in listOf(0L, 3L)) {
            val result = solver.solve(
                BacktrackParams(
                    randomSeed = 0,
                    assumptions = Assumptions(ints = mapOf(index to selected)),
                ),
            )

            assertIs<SolveResult.Unsat>(result)
        }
    }

    @Test
    fun `float extrema should retain the result coordinate units`() {
        for ((operation, selected, expected) in listOf(Triple("float_min", 0, -1.0), Triple("float_max", 2, 2.0))) {
            val model = FlatZincParser(
                FlatZincLexer(
                    """
                var 1..1: i;
                var -1.0..1.0: x;
                var 0.0..2.0: y;
                var -1.0..2.0: r;
                constraint array_float_element(i, [-1.0, 1.0], x);
                constraint float_eq(y, $selected.0);
                constraint $operation(x, y, r);
                solve satisfy;
                    """.trimIndent(),
                ),
            ).parse()
            val program = FlatZincCompiler(model).compile()

            val result = BacktrackSolver.source(program.problem).solve(BacktrackParams(randomSeed = 0L))

            val value = program.floatVarsByName.getValue("r")
            val assignment = assertIs<OpenTheoryResult.Sat>(result).assignment
            val sample = assertIs<OpenTheoryAssignment.Sampled>(assignment).sample
            assertEquals(expected, sample.approximateRealValue(value.varId), 1e-6)
        }
    }

    @Test
    fun `exact float extrema should retain rational source operands`() {
        for ((operation, expected) in listOf("float_min" to "1/3", "float_max" to "2/3")) {
            val program =
                parseFlatZinc(
                    """
                var 0.0..1.0: x;
                var 0.0..1.0: y;
                var 0.0..1.0: r;
                constraint float_lin_eq([3.0], [x], 1.0);
                constraint float_lin_eq([3.0], [y], 2.0);
                constraint $operation(x, y, r);
                solve satisfy;
                    """.trimIndent(),
                    exactFloats = true,
                )
            val relation = program.problem.factors.filterIsInstance<ArrayMinMax>().single { it.isReal }

            val result = BacktrackSolver.source(program.problem).solve(BacktrackParams(randomSeed = 0L))

            assertEquals(expected, assertIs<OpenTheoryResult.Sat>(result).assignment.realValue(relation.result))
        }
    }

    @Test
    fun `exact float extrema should preserve nested constants and result aliases`() {
        val program =
            parseFlatZinc(
                """
            var -1.0..2.0: x;
            var 0.0..2.0: r;
            constraint float_min(x, 1.5, r);
            constraint float_max(r, 0.5, r);
            constraint float_eq(x, 1.25);
            solve satisfy;
                """.trimIndent(),
                exactFloats = true,
            )

        val result = BacktrackSolver.source(program.problem).solve(BacktrackParams(randomSeed = 0L))

        val output = program.floatVarsByName.getValue("r")
        assertEquals("5/4", assertIs<OpenTheoryResult.Sat>(result).assignment.realValue(output.varId))
    }

    @Test
    fun `an exact float array maximum should take the value of the operand its fixed result selects`() {
        val program = parseFlatZinc(arrayMaximum, exactFloats = true)

        val result = BacktrackSolver.source(program.problem).solve(BacktrackParams(randomSeed = 0L))

        val v = program.floatVarsByName.getValue("v")
        assertEquals("19/2", assertIs<OpenTheoryResult.Sat>(result).assignment.realValue(v.varId))
    }

    private val arrayMaximum = """
        var 0.0..20.0: v;
        constraint array_float_maximum(9.5, [5.5, 3.5, 8.75, v, 4.5]);
        solve satisfy;
    """.trimIndent()
}
