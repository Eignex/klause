package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.ANNOTATION_LUBY_RESTART_BASE
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.TierVarSelect
import com.eignex.klause.backtrack.TieredValueSelector
import com.eignex.klause.backtrack.TieredVariableSelector
import com.eignex.klause.backtrack.selector.DomWdeg
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.MostConstrained
import com.eignex.klause.backtrack.selector.Occurrence
import com.eignex.klause.backtrack.toBacktrackParams
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.ir.ValueSelection
import com.eignex.klause.ir.VariableSelection
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FlatZincSearchAnnotationTest {

    private fun searchHints(program: FlatZincProgram): SearchHints = assertNotNull(program.searchHints)

    private fun tieredVar(program: FlatZincProgram): TieredVariableSelector =
        toParams(program).variableSelector as TieredVariableSelector

    private fun toParams(program: FlatZincProgram): BacktrackParams {
        val hints = searchHints(program)
        return hints.toBacktrackParams(program.problem.numBoolVars, program.problem.numIntVars)
    }

    @Test
    fun `float arrays should not create integer search groups`() {
        val program = parseFlatZinc(
            """
            var 0.0..1.0: exact;
            var 0.0..1.0: grid;
            array[1..2] of var float: xs = [exact, grid];
            constraint float_le(grid, 0.5);
            solve :: int_search(xs, input_order, indomain_max, complete) satisfy;
            """.trimIndent(),
        )

        assertNull(program.searchHints)
    }

    @Test
    fun `fixed route should retain exact minimum value order across enumerated models`() {
        val src = """
            var 0..2: x;
            var 0..2: y;
            solve :: int_search([x, y], input_order, indomain_min, complete) satisfy;
        """.trimIndent()
        val program = parseFlatZinc(src)
        val invocation = prepareSource(program.sourceAttachment(), ExecutionOperation.ENUMERATE, FiniteEngine.FIXED)
        val models = ArrayList<List<Long>>()

        SourceSetup.execute(
            SourceExecutionRequest(invocation, ExecutionOptions()),
            SourceExecutionCallbacks(finite = FiniteSolveCallbacks({ models += it.ints.toList() }, {})),
        )

        assertEquals(
            (0L..2L).flatMap { first -> (0L..2L).map { second -> listOf(first, second) } },
            models,
        )
    }

    @Test
    fun `annotation params should enable luby restarts and phase saving and solve soundly`() {
        val src = """
            var 1..4: a;
            var 1..4: b;
            var 1..4: c;
            var 1..4: d;
            var 1..30: obj;
            constraint all_different_int([a, b, c, d]);
            constraint int_lin_eq([1, 2, 3, 4, -1], [a, b, c, d, obj], 0);
            solve :: int_search([a, b, c, d], dom_w_deg, indomain_min, complete) minimize obj;
        """.trimIndent()
        val program = parseFlatZinc(src)
        val params = toParams(program)

        assertEquals(ANNOTATION_LUBY_RESTART_BASE, params.lubyRestartBase)
        assertTrue(params.phaseSaving)

        val objective = assertNotNull(program.linearObjective())
        val result = assertIs<MinimizeResult.Optimal>(
            BacktrackSolver(program.problem.bake()).minimize(objective, params.copy(randomSeed = 1L)),
        )
        assertEquals(20L, objective.evaluateLong(result.assignment))
        val vals = listOf("a", "b", "c", "d").map { result.assignment.intValue(program.intVarsByName.getValue(it)) }
        assertEquals(4, vals.toSet().size)
        assertEquals(20L, vals[0] + 2 * vals[1] + 3 * vals[2] + 4 * vals[3])
    }

    @Test
    fun `annotation params should enumerate all distinct models soundly with restarts and phase saving`() {
        val src = """
            var 0..2: x;
            var 0..2: y;
            solve :: int_search([x, y], input_order, indomain_min, complete) satisfy;
        """.trimIndent()
        val program = parseFlatZinc(src)

        val models = BacktrackSolver(program.problem.bake())
            .enumerate(toParams(program).copy(minHammingDistance = 0))
            .map { it.ints.toList() }
            .toList()

        assertEquals(9, models.size)
        assertEquals(
            (0L..2L).flatMap { first -> (0L..2L).map { second -> listOf(first, second) } }.toSet(),
            models.toSet(),
        )
    }

    @Test
    fun `seq_search should keep every block as its own tier in order`() {
        val src = """
            var 0..5: x;
            var bool: y;
            constraint int_lin_le([1], [x], 3);
            solve :: seq_search([
                int_search([x], input_order, indomain_max, complete),
                bool_search([y], first_fail, indomain_min, complete)
            ]) satisfy;
        """.trimIndent()
        val program = parseFlatZinc(src)
        val hints = searchHints(program)
        assertEquals(VariableSelection.InputOrder, hints.tiers[0].varSelector)
        assertEquals(ValueSelection.Maximum, hints.tiers[0].valueSelector)
        assertEquals(VariableSelection.SmallestDomain, hints.tiers[1].varSelector)
        assertEquals(ValueSelection.Minimum, hints.tiers[1].valueSelector)
        val varH = tieredVar(program)
        assertEquals(2, varH.tiers.size)
        assertEquals(TierVarSelect.InputOrder, varH.tiers[0].varSelect)
        assertEquals(IndomainMax, varH.tiers[0].valueSelector)
        assertContentEquals(intArrayOf(assertNotNull(program.intVarsByName["x"])), varH.tiers[0].intVars)
        assertEquals(TierVarSelect.SmallestDomain, varH.tiers[1].varSelect)
        assertEquals(IndomainMin, varH.tiers[1].valueSelector)
        assertContentEquals(intArrayOf(assertNotNull(program.boolVarsByName["y"])), varH.tiers[1].boolVars)
        val valH = toParams(program).valueSelector
        assertTrue(valH is TieredValueSelector)
    }

    @Test
    fun `set_search should tier over the set variable indicator bools`() {
        val src = """
            var set of 1..3: s;
            solve :: set_search([s], input_order, indomain_min, complete) satisfy;
        """.trimIndent()
        val program = parseFlatZinc(src)
        val varH = tieredVar(program)
        val layout = assertNotNull(program.setVarsByName["s"])
        assertContentEquals(layout.indicatorBoolIds, varH.tiers[0].boolVars)
    }

    @Test
    fun `constants in a search array should be skipped`() {
        val src = """
            var bool: a;
            var bool: b;
            constraint bool_clause([a, b], []);
            solve :: bool_search([a, true, b], input_order, indomain_max, complete) satisfy;
        """.trimIndent()
        val program = parseFlatZinc(src)
        val varH = tieredVar(program)
        assertContentEquals(
            intArrayOf(
                assertNotNull(program.boolVarsByName["a"]),
                assertNotNull(program.boolVarsByName["b"]),
            ),
            varH.tiers[0].boolVars,
        )
    }

    @Test
    fun `an unrecognised variable strategy should keep the tier with input order`() {
        val src = """
            var 0..5: x;
            constraint int_lin_le([1], [x], 3);
            solve :: int_search([x], domwdeg_xyz, indomain_min, complete) satisfy;
        """.trimIndent()
        val program = parseFlatZinc(src)
        val hints = searchHints(program)
        assertEquals(VariableSelection.InputOrder, hints.tiers[0].varSelector)
    }

    @Test
    fun `tier variable heuristics should preserve dom wdeg most constrained and occurrence`() {
        val cases = listOf(
            Triple("dom_w_deg", VariableSelection.DomWdeg, TierVarSelect.DomWdeg),
            Triple("most_constrained", VariableSelection.MostConstrained, TierVarSelect.MostConstrained),
            Triple("occurrence", VariableSelection.Occurrence, TierVarSelect.Occurrence),
        )
        for ((name, expectedSelection, expectedTier) in cases) {
            val src = """
                var 0..5: x;
                var 0..5: y;
                constraint int_lin_le([1, 1], [x, y], 4);
                solve :: int_search([x, y], $name, indomain_min, complete) satisfy;
            """.trimIndent()
            val program = parseFlatZinc(src)
            val hints = searchHints(program)
            assertEquals(expectedSelection, hints.tiers[0].varSelector)
            assertEquals(expectedSelection, hints.fallbackVarSelector)
            val selector = tieredVar(program)
            assertEquals(expectedTier, selector.tiers[0].varSelect)
            when (expectedSelection) {
                VariableSelection.DomWdeg -> assertIs<DomWdeg>(selector.fallback)
                VariableSelection.MostConstrained -> assertEquals(MostConstrained, selector.fallback)
                VariableSelection.Occurrence -> assertEquals(Occurrence, selector.fallback)
                else -> error("unexpected selection $expectedSelection")
            }
            val result = assertIs<SolveResult.Sat>(
                BacktrackSolver(program.problem.bake()).solve(toParams(program).copy(randomSeed = 1L)),
            )
            assertTrue(result.assignment.intValue(0) + result.assignment.intValue(1) <= 4L)
        }
    }
}
