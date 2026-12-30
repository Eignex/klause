package com.eignex.klause.formats.flatzinc

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class FlatZincGlobalConstraintsTest {
    @Test
    fun `two dimensional box matrices retain native rectangle separation`() {
        for (variant in listOf("klause_diffn_k", "klause_diffn_nonstrict_k")) {
            val program = parseFlatZinc(
                "var 0..2: x; var 0..2: y; constraint $variant(2,[x,0,y,1],[1,2,2,1]); solve satisfy;",
            )

            val rectangle = assertIs<Diffn>(program.problem.factors.single())

            assertEquals(variant == "klause_diffn_nonstrict_k", rectangle.nonStrict)
            assertEquals(listOf(1L, 2L), rectangle.widths.toList())
            assertEquals(listOf(2L, 1L), rectangle.heights.toList())
        }
    }

    @Test
    fun `one zero length exempts a box only under nonstrict separation`() {
        for (name in listOf("klause_diffn_k", "klause_diffn_nonstrict_k")) {
            val model = "constraint $name(3,[0,0,0,1,1,1],[3,3,3,1,0,1]); solve satisfy;"

            val result = solveFlatZinc(model)

            if (name == "klause_diffn_k") assertIs<SolveResult.Unsat>(result) else assertIs<SolveResult.Sat>(result)
        }
    }

    @Test
    fun `bounded occurrences count aliased positions in one global`() {
        for ((constraint, expected) in listOf(
            "exactly_int(1,[x,x,y],1)" to setOf(0L to 1L),
            "at_least_int(2,[x,x,y],1)" to setOf(1L to 0L, 1L to 1L),
            "at_most_int(1,[x,x,y],1)" to setOf(0L to 0L, 0L to 1L),
        )) {
            val program = parseFlatZinc("var 0..1: x; var 0..1: y; constraint $constraint; solve satisfy;")
            val problem = program.problem

            val pairs = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
                .map { it.ints[program.intVarsByName.getValue("x")] to it.ints[program.intVarsByName.getValue("y")] }
                .toSet()

            assertEquals(expected, pairs, constraint)
            assertTrue(problem.factors.any { it is GlobalCardinality }, constraint)
        }
    }

    @Test
    fun `among counts covered positions without expanding the signed integer range`() {
        val program = parseFlatZinc(
            "var 0..1: x; var 0..2: n; constraint fzn_among(n,[x,x],-2147483648..2147483647); solve satisfy;",
        )

        val counts = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints[program.intVarsByName.getValue("n")] }.toList()

        assertEquals(listOf(2L, 2L), counts)
    }

    @Test
    fun `among counts each occurrence of a partial match across disjoint runs`() {
        val program = parseFlatZinc(
            """
            array [1..1] of set of int: sets = [{-2,-1,1,4294967296}];
            var -2..2: x; var 0..4: n;
            constraint among(n,[x,1,x,0],sets[1]);
            solve satisfy;
            """.trimIndent(),
        )

        val pairs = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints[program.intVarsByName.getValue("x")] to it.ints[program.intVarsByName.getValue("n")] }
            .toSet()

        assertEquals(setOf(-2L to 3L, -1L to 3L, 0L to 1L, 1L to 3L, 2L to 1L), pairs)
    }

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

    @Test
    fun `an empty nvalue array should constrain the count against zero`() {
        val cases = listOf(
            "fzn_nvalue(n, [])" to setOf(0L),
            "atleast_nvalues(n, [])" to setOf(-1L, 0L),
            "atmost_nvalues(n, [])" to setOf(0L, 1L),
        )
        for ((constraint, expected) in cases) {
            val program = parseFlatZinc("var -1..1: n; constraint $constraint; solve satisfy;", exactFloats = true)
            val nVar = program.intVarsByName.getValue("n")

            val actual = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
                .map { it.ints[nVar] }
                .toSet()

            assertEquals(expected, actual, constraint)
        }
    }

    @Test
    fun `regular on the empty word should accept when the start state is accepting`() {
        assertIs<SolveResult.Sat>(
            solveFlatZinc("constraint klause_regular([], 1, 1, [1], 1, {1}); solve satisfy;", exactFloats = true),
        )
    }

    @Test
    fun `regular on the empty word should reject when the start state is not accepting`() {
        for (finalSet in listOf("{2}", "{}")) {
            assertIs<SolveResult.Unsat>(
                solveFlatZinc(
                    "constraint klause_regular([], 2, 1, [1, 2], 1, $finalSet); solve satisfy;",
                    exactFloats = true,
                ),
                finalSet,
            )
        }
    }

    @Test
    fun `regular should resolve named final state sets`() {
        val program = parseFlatZinc(
            "var 1..2: x; set of int: F = {2}; " +
                "constraint klause_regular([x], 2, 2, [1, 2, 1, 2], 1, F); solve satisfy;",
            exactFloats = true,
        )

        val sample = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).single()

        assertEquals(2L, sample.ints[program.intVarsByName.getValue("x")])
    }

    @Test
    fun `an empty allowed table should lower to a contradiction`() {
        val cases = listOf(
            "var 0..1: x; constraint klause_table_int([x], []); solve satisfy;",
            "var bool: b; constraint table_bool([b], []); solve satisfy;",
        )
        for (source in cases) {
            assertIs<SolveResult.Unsat>(solveFlatZinc(source, exactFloats = true), source)
        }
    }

    @Test
    fun `vacuous sort and symmetric all different should be satisfiable`() {
        for (constraint in listOf("klause_sort([], [])", "klause_symmetric_all_different([])")) {
            assertIs<SolveResult.Sat>(solveFlatZinc("constraint $constraint; solve satisfy;", exactFloats = true))
        }
    }

    @Test
    fun `sliding sum should enforce full crossing and partial block windows`() {
        val program = parseFlatZinc(
            "var -2..2: x; var -2..2: y; constraint sliding_sum(2, 2, 3, [1, 0, 1, x, 0, 1, y]); solve satisfy;",
            exactFloats = true,
        )

        val sample = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).single()

        assertEquals(1L, sample.ints[program.intVarsByName.getValue("x")])
        assertEquals(1L, sample.ints[program.intVarsByName.getValue("y")])
    }

    @Test
    fun `sliding sum should reject an infeasible crossing window`() {
        assertIs<SolveResult.Unsat>(
            solveFlatZinc("constraint sliding_sum(2, 2, 3, [1, 0, 1, 0, 0, 1, 1]); solve satisfy;", exactFloats = true),
        )
    }

    @Test
    fun `sliding sum should accept vacuously when the window exceeds the array length`() {
        assertIs<SolveResult.Sat>(
            solveFlatZinc("constraint sliding_sum(5, 5, 4, [0, 0, 0]); solve satisfy;", exactFloats = true),
        )
    }

    @Test
    fun `sliding sum should keep linear term count for wide overlapping windows`() {
        val n = 1000
        val seq = 500
        val source = buildString {
            append("array[1..$n] of var 0..1: xs; ")
            append("constraint sliding_sum(0, $seq, $seq, xs); ")
            append("solve satisfy;")
        }

        val program = parseFlatZinc(source, exactFloats = true)
        val totalTerms = program.problem.factors.sumOf { (it as? Linear)?.size ?: 0 }

        assertTrue(totalTerms < n * 20, "expected linear term count, got $totalTerms")
    }

    @Test
    fun `open global cardinality with an empty cover should succeed`() {
        for (constraint in listOf(
            "global_cardinality([1], [], [])",
            "global_cardinality_low_up([1], [], [], [])",
            "distribute([], [], [1])",
        )) {
            assertIs<SolveResult.Sat>(
                solveFlatZinc("constraint $constraint; solve satisfy;", exactFloats = true),
                constraint,
            )
        }
    }

    @Test
    fun `closed global cardinality with an empty cover should be infeasible`() {
        for (constraint in listOf(
            "global_cardinality_closed([1], [], [])",
            "global_cardinality_low_up_closed([1], [], [], [])",
        )) {
            assertIs<SolveResult.Unsat>(
                solveFlatZinc("constraint $constraint; solve satisfy;", exactFloats = true),
                constraint,
            )
        }
    }

    @Test
    fun `nvalue maximization should reach the true optimum without cutting off solutions`() {
        val program = parseFlatZinc(
            """
            var 2..3: n :: output_var;
            var 4..7: q :: output_var;
            var 3..4: p :: output_var;
            var 4..6: r :: output_var;
            var 0..50: o :: output_var;
            constraint fzn_nvalue(n,[2,n,q,p]);
            constraint int_lin_eq([1,1,2,-1],[q,p,r,o],0);
            solve maximize o;
            """.trimIndent(),
        )
        val objective = assertNotNull(program.linearObjective())
        val optimal = assertIs<MinimizeResult.Optimal>(
            BacktrackSolver(program.problem.bake()).minimize(objective, BacktrackParams(randomSeed = 0L)),
        )
        val n = optimal.assignment.intValue(program.intVarsByName.getValue("n"))
        val q = optimal.assignment.intValue(program.intVarsByName.getValue("q"))
        val p = optimal.assignment.intValue(program.intVarsByName.getValue("p"))
        val r = optimal.assignment.intValue(program.intVarsByName.getValue("r"))
        val o = optimal.assignment.intValue(program.intVarsByName.getValue("o"))

        assertEquals(22L, o)
        assertEquals(o, q + p + 2L * r)
        assertEquals(n.toInt(), setOf(2L, n, q, p).size)
    }

    @Test
    fun `nvalue enumeration should keep solutions above the squeezed window`() {
        val program = parseFlatZinc(
            """
            var 2..3: n :: output_var;
            var 4..7: q :: output_var;
            var 3..4: p :: output_var;
            constraint fzn_nvalue(n,[2,n,q,p]);
            solve satisfy;
            """.trimIndent(),
        )
        val nVar = program.intVarsByName.getValue("n")
        val qVar = program.intVarsByName.getValue("q")
        val pVar = program.intVarsByName.getValue("p")

        val actual = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { Triple(it.ints[nVar], it.ints[qVar], it.ints[pVar]) }
            .toSet()

        assertTrue(Triple(3L, 7L, 3L) in actual)
    }

    @Test
    fun `sort with a shared gapped variable should find its valid solution`() {
        val program = parseFlatZinc(
            """
            predicate fzn_sort(array [int] of var int: x, array [int] of var int: y);
            var {0,2,3}: a :: output_var;
            var 0..1: b :: output_var;
            var 1..2: c :: output_var;
            constraint fzn_sort([b,a],[a,c]);
            solve satisfy;
            """.trimIndent(),
        )

        val sat = assertIs<SolveResult.Sat>(program.solve())
        assertEquals(0L, sat.assignment.intValue(program.intVarsByName.getValue("a")))
        assertEquals(1L, sat.assignment.intValue(program.intVarsByName.getValue("b")))
        assertEquals(1L, sat.assignment.intValue(program.intVarsByName.getValue("c")))
    }

    @Test
    fun `cumulative minimization with variable heights and capacity should reach the true optimum`() {
        val program = parseFlatZinc(
            """
            var 0..13: v0;
            var 0..13: v1;
            var 0..13: v2;
            var 0..6: v3;
            var 0..6: v4;
            var 0..6: v5;
            var 1..6: v6;
            var -200..200: z :: output_var;
            constraint int_lin_le([2, 2, 3],[v4,v5,v6],6);
            constraint int_lin_eq([-3, -2, 1, -3, -1],[v3,v4,v5,v6,z],0);
            constraint fzn_cumulative([v0,v1,v2],[2, 2, 2],[v3,v4,v5],v6);
            solve minimize z;
            """.trimIndent(),
        )
        val objective = assertNotNull(program.linearObjective())
        val invocation = prepareSource(
            program.sourceAttachment(),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.MIXED,
            objective,
        )
        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
        val sample = assertNotNull(completed.bestSample)

        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        assertEquals(-12L, sample.intValue(program.intVarsByName.getValue("z")))
    }

    @Test
    fun `fzn cumulative should reject negative demands and durations`() {
        val cases = listOf(
            "var -2..3: r; var 0..3: s; constraint fzn_cumulative([0,0],[2,2],[r,s],3); solve satisfy;",
            "constraint fzn_cumulative([0,0],[2,2],[-1,1],3); solve satisfy;",
            "var -1..2: d; constraint fzn_cumulative([0,0],[d,2],[1,1],3); solve satisfy;",
            "constraint fzn_cumulative([0,0],[-1,2],[1,1],3); solve satisfy;",
        )
        for (model in cases) {
            assertFailsWith<UnsupportedFlatZincException>(model) { parseFlatZinc(model) }
        }
    }

    @Test
    fun `fzn cumulative with negative capacity should be unsatisfiable without crashing`() {
        val cases = listOf(
            "var -3..-1: b; constraint fzn_cumulative([0,0],[2,2],[1,1],b); solve satisfy;",
            "constraint fzn_cumulative([0,0],[2,2],[1,1],-1); solve satisfy;",
        )
        for (model in cases) {
            assertIs<SolveResult.Unsat>(solveFlatZinc(model), model)
        }
    }

    @Test
    fun `fzn cumulative with a task should require nonnegative capacity`() {
        val program = parseFlatZinc("var -2..1: b; constraint fzn_cumulative([0],[0],[1],b); solve satisfy;")
        val bVar = program.intVarsByName.getValue("b")

        val caps = BacktrackSolver(program.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints[bVar] }
            .toSet()

        assertEquals(setOf(0L, 1L), caps)
    }

    @Test
    fun `fzn cumulative with no tasks should accept a negative capacity`() {
        val result = solveFlatZinc("var -2..-1: b; constraint fzn_cumulative([],[],[],b); solve satisfy;")

        assertIs<SolveResult.Sat>(result)
    }

    @Test
    fun `empty circuit and subcircuit should hold vacuously`() {
        for (name in listOf("circuit", "klause_circuit", "subcircuit", "klause_subcircuit")) {
            val result = solveFlatZinc("constraint $name([]); solve satisfy;")
            assertIs<SolveResult.Sat>(result, name)
        }
    }
}
