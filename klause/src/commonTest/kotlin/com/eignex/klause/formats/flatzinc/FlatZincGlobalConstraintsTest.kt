package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.source
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class FlatZincGlobalConstraintsTest {
    @Test
    fun `an empty counted array should admit a zero count`() {
        val program = parseFlatZinc("constraint count_eq([],1,0); solve satisfy;", exactFloats = true)

        val samples = BacktrackSolver(program.sourceProgram.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .toList()

        assertEquals(1, samples.size)
    }

    @Test
    fun `an empty cardinality base should fix every variable count to zero`() {
        for (constraint in listOf(
            "global_cardinality([],[7,8],[a,b])",
            "fzn_global_cardinality_closed([],[7,8],[a,b])",
            "distribute([a,b],[7,8],[])",
        )) {
            val program = parseFlatZinc(
                "var -1..1: a; var 0..2: b; constraint $constraint; solve satisfy;",
                exactFloats = true,
            )

            val sample = BacktrackSolver(program.sourceProgram.problem.bake())
                .enumerate(BacktrackParams(randomSeed = 0L)).single()

            assertEquals(0L, sample.ints[program.intVarsByName.getValue("a")])
            assertEquals(0L, sample.ints[program.intVarsByName.getValue("b")])
        }
    }

    @Test
    fun `an empty cardinality base should refute a nonzero open count`() {
        val program = parseFlatZinc(
            "var int: count; constraint global_cardinality([], [7], [count]); " +
                "constraint int_ne(count, 0); solve satisfy;",
            exactFloats = true,
            semanticOverrides = SemanticOverrides(
                undeclaredIntegers = BoundsOverride(BoundOverride.Open, BoundOverride.Open),
            ),
        )

        val result = BacktrackSolver.source(program.problem).solve(BacktrackParams(randomSeed = 0L))

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `an empty cardinality base should accept fixed intervals containing zero`() {
        for (constraint in listOf(
            "global_cardinality([],[7],[0])",
            "global_cardinality_low_up([],[7],[-1],[2])",
            "fzn_global_cardinality_low_up_closed([],[],[],[])",
        )) {
            val program = parseFlatZinc("constraint $constraint; solve satisfy;", exactFloats = true)

            val samples = BacktrackSolver(program.sourceProgram.problem.bake())
                .enumerate(BacktrackParams(randomSeed = 0L)).toList()

            assertEquals(1, samples.size)
        }
    }

    @Test
    fun `an empty cardinality base should reject fixed intervals excluding zero`() {
        for (constraint in listOf(
            "global_cardinality_closed([],[7],[1])",
            "global_cardinality_low_up([],[7],[1],[2])",
            "fzn_global_cardinality_low_up_closed([],[7],[-2],[-1])",
        )) {
            val program = parseFlatZinc("constraint $constraint; solve satisfy;", exactFloats = true)

            val samples = BacktrackSolver(program.sourceProgram.problem.bake())
                .enumerate(BacktrackParams(randomSeed = 0L)).toList()

            assertEquals(0, samples.size)
        }
    }

    @Test
    fun `ordinary disjunctive should allow a zero duration task inside another task`() {
        val program = parseFlatZinc("constraint disjunctive([0,1],[2,0]); solve satisfy;", exactFloats = true)

        val samples = BacktrackSolver(program.sourceProgram.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .toList()

        assertEquals(1, samples.size)
    }

    @Test
    fun `strict disjunctive should allow a zero duration task at a task boundary`() {
        val program = parseFlatZinc("constraint disjunctive_strict([0,2],[2,0]); solve satisfy;", exactFloats = true)

        val samples = BacktrackSolver(program.sourceProgram.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .toList()

        assertEquals(1, samples.size)
    }

    @Test
    fun `a disjunctive should require nonnegative durations`() {
        for (constraint in listOf("disjunctive", "disjunctive_strict")) {
            val program = parseFlatZinc(
                "var -2..1: d; constraint $constraint([0,1],[d,2]); solve satisfy;",
                exactFloats = true,
            )

            val samples = BacktrackSolver(program.sourceProgram.problem.bake())
                .enumerate(BacktrackParams(randomSeed = 0L)).toList()

            val d = program.intVarsByName.getValue("d")
            assertEquals(setOf(0L, 1L), samples.map { it.ints[d] }.toSet(), constraint)
        }
    }

    @Test
    fun `a disjunctive with an unavoidably negative duration should be infeasible`() {
        for (duration in listOf("-1", "d")) {
            val program = parseFlatZinc(
                "var -2..-1: d; constraint disjunctive([0,5],[$duration,2]); solve satisfy;",
                exactFloats = true,
            )

            val samples = BacktrackSolver(program.sourceProgram.problem.bake())
                .enumerate(BacktrackParams(randomSeed = 0L)).toList()

            assertEquals(0, samples.size, "duration $duration")
        }
    }

    @Test
    fun `optional unary exclusion should reach the original choice channel`() {
        val program =
            parseFlatZinc("""
            var 0..2: a; var 0..2: b; var 0..2: c;
            var bool: p; var bool: choice;
            constraint klause_disjunctive_opt([true,true,p],[a,b,c],[2,2,2]);
            constraint bool_clause([p,choice],[]);
            solve satisfy;
            """.trimIndent())

        val session = PropagationSession(program.sourceProgram.problem)

        assertEquals(true, session.boolValue(program.boolVarsByName.getValue("choice")))
    }

    @Test
    fun `shared optional guards should preserve polarity and repeated starts`() {
        for (negative in listOf(false, true)) {
            val guard = if (negative) "q" else "p"
            val program =
                parseFlatZinc("""
                var 0..1: start;
                var bool: p; var bool: q;
                constraint bool_not(p,q);
                constraint klause_disjunctive_opt([$guard,$guard],[start,start],[2,2]);
                solve satisfy;
                """.trimIndent())

            val session = PropagationSession(program.sourceProgram.problem)

            assertEquals(negative, session.boolValue(program.boolVarsByName.getValue("p")))
        }
    }

    @Test
    fun `an absent native task should preserve all values of its start`() {
        val program =
            parseFlatZinc("""
            var -2..2: start;
            array[1..2] of bool: present = [false,true];
            constraint klause_disjunctive_opt(present,[start,0],[2,2]);
            solve satisfy;
            """.trimIndent())

        val samples = BacktrackSolver(program.sourceProgram.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .toList()

        assertEquals((-2L..2L).toSet(), samples.map { it.ints[program.intVarsByName.getValue("start")] }.toSet())
    }

    @Test
    fun `the optional bridge should decline nonpositive durations`() {
        for (duration in listOf(0, -1)) {
            assertFailsWith<UnsupportedFlatZincException> {
                parseFlatZinc("constraint klause_disjunctive_opt([true],[0],[$duration]); solve satisfy;")
            }
        }
    }

    @Test
    fun `the optional bridge should decline mismatched task arrays`() {
        assertFailsWith<UnsupportedFlatZincException> {
            parseFlatZinc("constraint klause_disjunctive_opt([true],[0,1],[2,2]); solve satisfy;")
        }
    }

    @Test
    fun `the optional bridge should decline variable durations`() {
        for (domain in listOf("0..1", "1..2")) {
            assertFailsWith<FlatZincParseException> {
                parseFlatZinc("""
                    var $domain: d;
                    constraint klause_disjunctive_opt([true,true],[0,1],[1,d]);
                    solve satisfy;
                """.trimIndent())
            }
        }
    }
}
