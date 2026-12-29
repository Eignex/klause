package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class FlatZincOptionalDisjunctiveTest {
    @Test
    fun `minimum durations exclude a third task before search`() {
        val program = parseFlatZinc(
            """
            var 0..2: a;
            var 0..2: b;
            var 0..2: c;
            var bool: p;
            var 2..3: d;
            constraint klause_disjunctive_opt_var([true,true,p],[a,b,c],[2,d,2]);
            solve satisfy;
            """.trimIndent(),
        )

        val session = PropagationSession(program.sourceProgram.problem)

        assertEquals(false, session.boolValue(program.boolVarsByName.getValue("p")))
    }

    @Test
    fun `only a zero duration may overlap a present task`() {
        val program = parseFlatZinc(
            "var 0..2: d; constraint klause_disjunctive_opt_var([true,true],[0,1],[3,d]); solve satisfy;",
        )

        val sample = BacktrackSolver(program.sourceProgram.problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L)).single()

        assertEquals(0L, sample.ints[program.intVarsByName.getValue("d")])
    }

    @Test
    fun `an absent task retains its nonnegative duration choices`() {
        val program = parseFlatZinc(
            "var -1..2: d; constraint klause_disjunctive_opt_var([true,false],[0,1],[3,d]); solve satisfy;",
        )
        val duration = program.intVarsByName.getValue("d")

        val samples = BacktrackSolver(program.sourceProgram.problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L))

        assertEquals(setOf(0L, 1L, 2L), samples.map { it.ints[duration] }.toSet())
    }

    @Test
    fun `an empty optional schedule is feasible`() {
        assertIs<SolveResult.Sat>(solveFlatZinc("constraint klause_disjunctive_opt_var([],[],[]); solve satisfy;"))
    }
}
