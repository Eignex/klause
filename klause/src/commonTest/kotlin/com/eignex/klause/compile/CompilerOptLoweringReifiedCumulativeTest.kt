package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.formats.json.JsonSchema
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.BoolSpec
import com.eignex.klause.model.CumulativeExpr
import com.eignex.klause.model.CumulativeExprOpt
import com.eignex.klause.model.Iff
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.Not
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CompilerOptLoweringReifiedCumulativeTest {
    @Test
    fun `reified cumulative at Long MAX_VALUE should detect overload without horizon wraparound`() {
        val max = Long.MAX_VALUE
        val definition = JsonSchema.parse(
            """{"entries":{
                "s1":{"intDomain":{"lower":$max,"upper":$max}},
                "s2":{"intDomain":{"lower":$max,"upper":$max}},
                "b":{"bool":{}},
                "rel":{"constraint":{"iff":[{"ref":"b"},{"cumulative":{
                    "starts":[{"ref":"s1"},{"ref":"s2"}],"durations":[2,2],"resources":[2,2],"capacity":3
                }}]}}
            }}""",
        )
        val compiled = definition.compile()
        assertTrue(compiled.problem.factors.any { it is Reified && it.body is Cumulative })

        val b = compiled.boolVarIdByName.getValue("b")
        val directBaked = compiled.problem.bake()
        assertFalse(assertIs<SolveResult.Sat>(BacktrackSolver(directBaked)
            .solve(BacktrackParams(randomSeed = 0L))).assignment.boolValue(b))
        assertIs<SolveResult.Unsat>(solveUnder(directBaked, bools = mapOf(b to true)))

        val presolved = PresolvePipeline.run(compiled.problem, null, PresolveConfig.DEFAULT, true)
        assertEquals(0, presolved.problem.factors.filterIsInstance<Reified>().size)
        val expandedSat = assertIs<SolveResult.Sat>(BacktrackSolver(presolved.problem.bake())
            .solve(BacktrackParams(randomSeed = 0L)))
        assertFalse(presolved.reconstruct(expandedSat.assignment).boolValue(b))

        val ls = LocalSearchSolver(directBaked).solve(LocalSearchParams(randomSeed = 0L, maxFlips = 500))
        assertFalse(assertIs<SolveResult.Sat>(ls).assignment.boolValue(b))
    }

    @Test
    fun `reified optional cumulative should agree between native propagation and presolve expansion`() {
        val schema = object : VariableSchema() {
            init {
                add("s1", IntSpec(0, 2))
                add("s2", IntSpec(0, 2))
                add("p1", BoolSpec)
                add("p2", BoolSpec)
                add("b", BoolSpec)
                add(
                    "rel",
                    NamedConstraint(
                        Iff(
                            BoolRef("b"),
                            CumulativeExprOpt(
                                starts = listOf(IntRef("s1"), IntRef("s2")),
                                durations = listOf(2, 2),
                                resources = listOf(2, 2),
                                capacity = 3,
                                presents = listOf(BoolRef("p1"), BoolRef("p2")),
                            ),
                        ),
                    ),
                )
            }
        }
        val compiled = schema.compile()
        val s1 = compiled.intVarIdByName.getValue("s1")
        val s2 = compiled.intVarIdByName.getValue("s2")
        val p1 = compiled.boolVarIdByName.getValue("p1")
        val p2 = compiled.boolVarIdByName.getValue("p2")
        val b = compiled.boolVarIdByName.getValue("b")

        val cases = listOf(
            // Overlapping and both present -> overloaded (false).
            Triple(mapOf(s1 to 0L, s2 to 1L), mapOf(p1 to true, p2 to true), false),
            // Disjoint and both present -> feasible (true).
            Triple(mapOf(s1 to 0L, s2 to 2L), mapOf(p1 to true, p2 to true), true),
            // Overlapping starts with one task absent -> feasible (true).
            Triple(mapOf(s1 to 0L, s2 to 0L), mapOf(p1 to true, p2 to false), true),
        )
        val presolved = PresolvePipeline.run(compiled.problem, null, PresolveConfig.DEFAULT, true)
        for (baked in listOf(compiled.problem.bake(), presolved.problem.bake())) {
            for ((ints, pres, holds) in cases) {
                assertIs<SolveResult.Sat>(solveUnder(baked, ints, pres + (b to holds)))
                assertIs<SolveResult.Unsat>(solveUnder(baked, ints, pres + (b to !holds)))
            }
        }
    }

    @Test
    fun `reified cumulative local search should score both polarities accurately`() {
        val schema = object : VariableSchema() {
            init {
                add("s1", IntSpec(0, 3))
                add("s2", IntSpec(0, 3))
                add("b", BoolSpec)
                add("pinFalse", NamedConstraint(Not(BoolRef("b"))))
                add(
                    "rel",
                    NamedConstraint(
                        Iff(
                            BoolRef("b"),
                            CumulativeExpr(
                                starts = listOf(IntRef("s1"), IntRef("s2")),
                                durations = listOf(2, 2),
                                resources = listOf(2, 2),
                                capacity = 3,
                            ),
                        ),
                    ),
                )
            }
        }
        val compiled = schema.compile()
        val s1 = compiled.intVarIdByName.getValue("s1")
        val s2 = compiled.intVarIdByName.getValue("s2")
        val b = compiled.boolVarIdByName.getValue("b")

        val result = assertIs<SolveResult.Sat>(
            LocalSearchSolver(compiled.problem.bake()).solve(LocalSearchParams(randomSeed = 0L, maxFlips = 500)),
        )
        assertFalse(result.assignment.boolValue(b))
        val a1 = result.assignment.intValue(s1)
        val a2 = result.assignment.intValue(s2)
        assertTrue(a1 < a2 + 2L && a2 < a1 + 2L)
    }

    @Test
    fun `reified cumulative at Long MAX_VALUE capacity should detect overflowed demand sum`() {
        val problem = intProblem(
            arrayOf(IntDomain(0L, 0L), IntDomain(0L, 0L)),
            Reified(
                auxBoolVar = 0,
                body = Cumulative(
                    starts = intArrayOf(0, 1),
                    durations = longArrayOf(1L, 1L),
                    resources = longArrayOf(Long.MAX_VALUE, 1L),
                    capacity = Long.MAX_VALUE,
                ),
            ),
            numBoolVars = 1,
        )

        val directBaked = problem.bake()
        assertFalse(assertIs<SolveResult.Sat>(BacktrackSolver(directBaked)
            .solve(BacktrackParams(randomSeed = 0L))).assignment.boolValue(0))
        assertIs<SolveResult.Unsat>(solveUnder(directBaked, bools = mapOf(0 to true)))

        val ls = LocalSearchSolver(directBaked).solve(LocalSearchParams(randomSeed = 0L, maxFlips = 200))
        assertFalse(assertIs<SolveResult.Sat>(ls).assignment.boolValue(0))

        val presolved = PresolvePipeline.run(problem, null, PresolveConfig.DEFAULT, true)
        val expandedSat = assertIs<SolveResult.Sat>(BacktrackSolver(presolved.problem.bake())
            .solve(BacktrackParams(randomSeed = 0L)))
        assertFalse(presolved.reconstruct(expandedSat.assignment).boolValue(0))

        val pinnedTrue = problem.withFactors(problem.factors + Clause(intArrayOf(Lit.make(0, true))))
        val structuralOnly = PresolvePipeline.run(pinnedTrue, null, PresolveConfig.parse("off,+structural"), true)
        val lsPinned = LocalSearchSolver(structuralOnly.problem.bake()).solve(
            LocalSearchParams(randomSeed = 0L, maxFlips = 200),
        )
        assertFalse(lsPinned is SolveResult.Sat)
    }

    @Test
    fun `tight presolve budget should keep reified global intact rather than dropping equivalence clauses`() {
        val problem = intProblem(
            arrayOf(IntDomain(0L, 2L), IntDomain(0L, 2L), IntDomain(0L, 2L)),
            Reified(
                auxBoolVar = 0,
                body = Cumulative(
                    starts = intArrayOf(0, 1, 2),
                    durations = longArrayOf(2L, 2L, 2L),
                    resources = longArrayOf(2L, 2L, 2L),
                    capacity = 3L,
                ),
            ),
            numBoolVars = 1,
        )
        val overloadedStarts = mapOf(0 to 0L, 1 to 0L, 2 to 0L)

        val interrupted = PresolvePipeline.run(
            problem,
            null,
            PresolveConfig.parse("off,+structural"),
            solutionSetSensitive = true,
            presolveBudget = PresolveBudget(150L),
        )
        assertEquals(1, interrupted.problem.factors.filterIsInstance<Reified>().size)
        assertIs<SolveResult.Unsat>(solveUnder(interrupted.problem.bake(), overloadedStarts, mapOf(0 to true)))
        assertIs<SolveResult.Sat>(solveUnder(interrupted.problem.bake(), overloadedStarts, mapOf(0 to false)))

        val completed = PresolvePipeline.run(
            problem,
            null,
            PresolveConfig.parse("off,+structural"),
            solutionSetSensitive = true,
            presolveBudget = PresolveBudget(50_000L),
        )
        assertEquals(0, completed.problem.factors.filterIsInstance<Reified>().size)
        assertIs<SolveResult.Unsat>(solveUnder(completed.problem.bake(), overloadedStarts, mapOf(0 to true)))
        assertIs<SolveResult.Sat>(solveUnder(completed.problem.bake(), overloadedStarts, mapOf(0 to false)))
    }

    @Test
    fun `pinned true reified cumulative with overflowing integrated overage should preserve overload scoring`() {
        val quarterMax = Long.MAX_VALUE / 4L
        val problem = intProblem(
            arrayOf(IntDomain(0L, 16L), IntDomain(0L, 16L), IntDomain(0L, 16L)),
            Clause(intArrayOf(Lit.make(0, true))),
            Reified(
                auxBoolVar = 0,
                body = Cumulative(
                    starts = intArrayOf(0, 1, 2),
                    durations = longArrayOf(8L, 8L, 8L),
                    resources = longArrayOf(quarterMax, quarterMax, quarterMax),
                    capacity = 2L * quarterMax,
                ),
            ),
            numBoolVars = 1,
        )

        val presolved = PresolvePipeline.run(problem, null, PresolveConfig.parse("off,+structural"), true)
        val state = LocalSearchState(LocalSearchModel.open(presolved.problem), Random(0))
        for (b in 0 until presolved.problem.numBoolVars) state.assignment.setBool(b, true)
        state.assignment.setInt(0, 0L)
        state.assignment.setInt(1, 0L)
        state.assignment.setInt(2, 0L)
        state.recompute()
        assertTrue(state.cost > 0L)
        assertIs<SolveResult.Unsat>(solveUnder(presolved.problem.bake(), mapOf(0 to 0L, 1 to 0L, 2 to 0L)))
    }

    @Test
    fun `native reified cumulative propagation should stop when cancelled mid scan`() {
        val tasks = 64
        val problem = intProblem(
            Array(tasks) { IntDomain(0L, 0L) },
            Reified(
                auxBoolVar = 0,
                body = Cumulative(
                    starts = IntArray(tasks) { it },
                    durations = LongArray(tasks) { 1L },
                    resources = LongArray(tasks) { 1L },
                    capacity = tasks.toLong(),
                ),
            ),
            numBoolVars = 1,
        )
        var polls = 0
        val result = BacktrackSolver(problem.bake()).solve(
            BacktrackParams(randomSeed = 0L, cancellation = ExecutionControl { ++polls > 2 }),
        )
        assertIs<SolveResult.Unknown>(result)
    }

    @Test
    fun `native reified cumulative local search scoring should stop when cancelled mid scan`() {
        val tasks = 64
        val problem = intProblem(
            Array(tasks) { IntDomain(0L, 10_000_000L) },
            Clause(intArrayOf(Lit.make(0, true))),
            Reified(
                auxBoolVar = 0,
                body = Cumulative(
                    starts = IntArray(tasks) { it },
                    durations = LongArray(tasks) { 1L },
                    resources = LongArray(tasks) { 1L },
                    capacity = (tasks - 1).toLong(),
                ),
            ),
            numBoolVars = 1,
        )
        val initial = Sample(bools = booleanArrayOf(true), ints = LongArray(tasks) { 0L })
        var polls = 0
        val result = LocalSearchSolver(problem.bake()).solve(
            LocalSearchParams(
                randomSeed = 0L,
                maxFlips = 50L,
                initialAssignment = initial,
                cancellation = ExecutionControl { ++polls > 5 },
            ),
        )
        assertIs<SolveResult.Unknown>(result)
    }
}
