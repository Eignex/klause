package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FlatZincGlobalConstraintsTest {
    @Test
    fun `a strict integer pair accepts consecutive fixed values at either endpoint`() {
        for (lower in listOf(Long.MIN_VALUE, Long.MAX_VALUE - 1)) {
            val upper = lower + 1
            val program = parseFlatZinc(
                "var $lower..$lower: a; var $upper..$upper: b; constraint strictly_increasing_int([a,b]); solve satisfy;",
            )

            val session = PropagationSession(program.problem)

            assertIs<Linear>(program.problem.factors.single())
            assertFalse(session.isUnsatAtRoot)
        }
    }

    @Test
    fun `a strict integer pair rejects wraparound between endpoints`() {
        val high = Long.MAX_VALUE
        val low = Long.MIN_VALUE
        val program = parseFlatZinc(
            "var $high..$high: a; var $low..$low: b; constraint strictly_increasing_int([a,b]); solve satisfy;",
        )

        val session = PropagationSession(program.problem)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `an empty counted array should admit a zero count`() {
        val program = parseFlatZinc("constraint count_eq([],1,0); solve satisfy;", exactFloats = true)

        val samples = BacktrackSolver(program.sourceProgram.problem.bake()).enumerate().toList()

        assertEquals(1, samples.size)
    }

    @Test
    fun `an empty counted array should reject a nonzero count`() {
        val program = parseFlatZinc("constraint count_eq([],1,1); solve satisfy;", exactFloats = true)

        val samples = BacktrackSolver(program.sourceProgram.problem.bake()).enumerate().toList()

        assertEquals(0, samples.size)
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

            val sample = BacktrackSolver(program.sourceProgram.problem.bake()).enumerate().single()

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

        val result = BacktrackSolver.source(program.problem).solve()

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

            val samples = BacktrackSolver(program.sourceProgram.problem.bake()).enumerate().toList()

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

            val samples = BacktrackSolver(program.sourceProgram.problem.bake()).enumerate().toList()

            assertEquals(0, samples.size)
        }
    }

    @Test
    fun `ordinary disjunctive should allow a zero duration task inside another task`() {
        val program = parseFlatZinc("constraint disjunctive([0,1],[2,0]); solve satisfy;", exactFloats = true)

        val samples = BacktrackSolver(program.sourceProgram.problem.bake()).enumerate().toList()

        assertEquals(1, samples.size)
    }

    @Test
    fun `strict disjunctive should allow a zero duration task at a task boundary`() {
        val program = parseFlatZinc("constraint disjunctive_strict([0,2],[2,0]); solve satisfy;", exactFloats = true)

        val samples = BacktrackSolver(program.sourceProgram.problem.bake()).enumerate().toList()

        assertEquals(1, samples.size)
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

        val samples = BacktrackSolver(program.sourceProgram.problem.bake()).enumerate().toList()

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
