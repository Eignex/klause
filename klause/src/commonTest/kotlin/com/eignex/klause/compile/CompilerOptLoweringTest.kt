package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.formats.json.JsonSchema
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.model.AllDifferentOpt
import com.eignex.klause.model.And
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
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.linear.toSample
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.solver.presolve.PresolvePipeline
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue
import com.eignex.klause.factor.global.AllDifferent as AllDifferentFactor

class CompilerOptLoweringTest {
    private fun firstFeasible(compiled: CompiledSchema): Sample {
        if (compiled.problem.numRealVars > 0) {
            val result = LocalSearchSolver.source(compiled).solve(LocalSearchParams(maxFlips = 20_000, randomSeed = 7))
            return assertIs<OpenTheoryResult.Sat>(result).assignment.toSample(compiled.problem)
        }
        return requireNotNull(
            LocalSearchSolver(compiled.problem.bake()).samples(LocalSearchParams(maxFlips = 20_000, randomSeed = 7))
                .firstOrNull(),
        )
    }

    @Test
    fun `an absent int should pin to zero when zero is in its domain`() {
        val compiled = object : VariableSchema() {
            val x by optIntVar(min = 0, max = 5)
            init {
                constraint(Not(x.present.toExpr()))
            }
        }.compile()
        assertEquals(0L, firstFeasible(compiled).ints[compiled.intVarIdByName.getValue("x")])
    }

    @Test
    fun `an absent int should clamp zero into its domain`() {
        val compiled = object : VariableSchema() {
            val x by optIntVar(min = 2, max = 7)
            init {
                constraint(Not(x.present.toExpr()))
            }
        }.compile()
        assertEquals(2L, firstFeasible(compiled).ints[compiled.intVarIdByName.getValue("x")])
    }

    @Test
    fun `an absent bool should pin to false`() {
        val compiled = object : VariableSchema() {
            val b by optBoolVar()
            init {
                constraint(Not(b.present.toExpr()))
            }
        }.compile()
        assertEquals(false, firstFeasible(compiled).bools[compiled.boolVarIdByName.getValue("b")])
    }

    @Test
    fun `an absent float should pin to the canonical real default`() {
        val s = object : VariableSchema() {
            val f by optFloatVar(min = -1.0, max = 1.0)
            init {
                constraint(Not(f.present.toExpr()))
            }
        }
        val compiled = s.compile()
        val sample = firstFeasible(compiled)
        assertEquals(0.0, compiled.decode(s.f.value, sample))
        assertEquals(null, compiled.decode(s.f, sample))
    }

    @Test
    fun `an absent float should clamp its default into the domain`() {
        val s = object : VariableSchema() {
            val f by optFloatVar(min = 2.0, max = 7.0)
            init {
                constraint(Not(f.present.toExpr()))
            }
        }
        val compiled = s.compile()
        val sample = firstFeasible(compiled)
        assertEquals(2.0, compiled.decode(s.f.value, sample))
        assertEquals(null, compiled.decode(s.f, sample))
    }

    @Test
    fun `a present float should decode to its real value`() {
        val s = object : VariableSchema() {
            val f by optFloatVar(min = -1.0, max = 1.0)
            init {
                constraint(f eq 0.0)
            }
        }
        val compiled = s.compile()
        assertEquals(0.0, compiled.decode(s.f, firstFeasible(compiled)))
    }

    @Test
    fun `the float pin should accept a non-default real value when disabled`() {
        val schema = object : VariableSchema() {
            val f by optFloatVar(min = -1.0, max = 1.0)
            init {
                constraint(Not(f.present.toExpr()))
            }
        }
        val compiled = schema.compile(semanticOverrides = SemanticOverrides(pinAbsentOptionalValues = false))
        val restricted = compiled.problem.withFactors(
            compiled.problem.factors + Linear(
                intArrayOf(), doubleArrayOf(), intArrayOf(requireNotNull(compiled.sourceRealId(schema.f.value)).index),
                doubleArrayOf(1.0), LinearOp.EQ, 0.5,
            ),
        )
        assertIs<SolveResult.Sat>(BacktrackSolver.withLp(restricted.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `the float pin should reject a non-default real value when enabled`() {
        val schema = object : VariableSchema() {
            val f by optFloatVar(min = -1.0, max = 1.0)
            init {
                constraint(Not(f.present.toExpr()))
            }
        }
        val compiled = schema.compile(semanticOverrides = SemanticOverrides(pinAbsentOptionalValues = true))
        val restricted = compiled.problem.withFactors(
            compiled.problem.factors + Linear(
                intArrayOf(), doubleArrayOf(), intArrayOf(requireNotNull(compiled.sourceRealId(schema.f.value)).index),
                doubleArrayOf(1.0), LinearOp.EQ, 0.5,
            ),
        )
        assertIs<SolveResult.Unsat>(BacktrackSolver.withLp(restricted.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `top level allDifferent and allDifferentOpt should retain wide domains without int span overflow`() {
        val definition = JsonSchema.parse(
            """{"entries":{
                "x":{"intDomain":{"lower":0,"upper":5000000000,"values":[[0,0],[5000000000,5000000000]]}},
                "y":{"intDomain":{"lower":0,"upper":5000000000,"values":[[0,0],[5000000000,5000000000]]}},
                "px":{"bool":{}}, "py":{"bool":{}},
                "pinPx":{"constraint":{"ref":"px"}}, "pinPy":{"constraint":{"ref":"py"}},
                "diff":{"constraint":{"allDifferent":[{"ref":"x"},{"ref":"y"}]}},
                "diffOpt":{"constraint":{"allDifferentOpt":{
                    "terms":[{"ref":"x"},{"ref":"y"}],"presents":[{"ref":"px"},{"ref":"py"}]
                }}}
            }}""",
        )
        val compiled = definition.compile()
        assertEquals(2, compiled.problem.factors.filterIsInstance<AllDifferentFactor>().size)
        val x = compiled.intVarIdByName.getValue("x")
        val y = compiled.intVarIdByName.getValue("y")
        val baked = compiled.problem.bake()
        val sat = assertIs<SolveResult.Sat>(BacktrackSolver(baked).solve(BacktrackParams(randomSeed = 0L))).assignment
        assertTrue(sat.intValue(x) != sat.intValue(y))
        assertIs<SolveResult.Unsat>(solveUnder(baked, mapOf(x to 5_000_000_000L, y to 5_000_000_000L)))
    }

    @Test
    fun `optional allDifferent over a repeated term should accept compound presences`() {
        val x = IntRef("x")
        val a = BoolRef("a")
        val b = BoolRef("b")
        val compiled = object : VariableSchema() {
            init {
                add("x", IntSpec(0, 1))
                add("a", BoolSpec)
                add("b", BoolSpec)
                add("c", NamedConstraint(AllDifferentOpt(listOf(x, x), listOf(And(listOf(a, b)), b))))
            }
        }.compile()
        val baked = compiled.problem.bake()
        fun solve(aValue: Boolean): SolveResult = BacktrackSolver(baked).solve(
            BacktrackParams(
                assumptions = Assumptions(
                    bools = mapOf(
                        compiled.boolVarIdByName.getValue("a") to aValue,
                        compiled.boolVarIdByName.getValue("b") to true,
                    ),
                ),
            ),
        )
        assertIs<SolveResult.Unsat>(solve(aValue = true))
        assertIs<SolveResult.Sat>(solve(aValue = false))
    }

    @Test
    fun `reified cumulative at Long MAX_VALUE should detect overload without horizon wraparound`() {
        val max = Long.MAX_VALUE
        val compiled = JsonSchema.parse(
            """{"entries":{
                "s1":{"intDomain":{"lower":$max,"upper":$max}}, "s2":{"intDomain":{"lower":$max,"upper":$max}},
                "b":{"bool":{}},
                "rel":{"constraint":{"iff":[{"ref":"b"},{"cumulative":{
                    "starts":[{"ref":"s1"},{"ref":"s2"}],"durations":[2,2],"resources":[2,2],"capacity":3
                }}]}}
            }}""",
        ).compile()
        assertTrue(compiled.problem.factors.any { it is Reified && it.body is Cumulative })
        val b = compiled.boolVarIdByName.getValue("b")
        val directBaked = compiled.problem.bake()
        assertFalse(assertIs<SolveResult.Sat>(solveUnder(directBaked)).assignment.boolValue(b))
        assertIs<SolveResult.Unsat>(solveUnder(directBaked, bools = mapOf(b to true)))

        val presolved = PresolvePipeline.run(compiled.problem, null, PresolveConfig.DEFAULT, true)
        assertEquals(0, presolved.problem.factors.filterIsInstance<Reified>().size)
        val expandedSat = assertIs<SolveResult.Sat>(solveUnder(presolved.problem.bake()))
        assertFalse(presolved.reconstruct(expandedSat.assignment).boolValue(b))

        val ls = LocalSearchSolver(directBaked).solve(LocalSearchParams(randomSeed = 0L, maxFlips = 500))
        assertFalse(assertIs<SolveResult.Sat>(ls).assignment.boolValue(b))
    }

    @Test
    fun `reified optional cumulative should agree between native propagation and presolve expansion`() {
        val compiled = object : VariableSchema() {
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
                                listOf(IntRef("s1"), IntRef("s2")), listOf(2, 2), listOf(2, 2), 3,
                                listOf(BoolRef("p1"), BoolRef("p2")),
                            ),
                        ),
                    ),
                )
            }
        }.compile()
        val s1 = compiled.intVarIdByName.getValue("s1")
        val s2 = compiled.intVarIdByName.getValue("s2")
        val p1 = compiled.boolVarIdByName.getValue("p1")
        val p2 = compiled.boolVarIdByName.getValue("p2")
        val b = compiled.boolVarIdByName.getValue("b")
        val cases = listOf(
            Triple(mapOf(s1 to 0L, s2 to 1L), mapOf(p1 to true, p2 to true), false),
            Triple(mapOf(s1 to 0L, s2 to 2L), mapOf(p1 to true, p2 to true), true),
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
        val compiled = object : VariableSchema() {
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
                            CumulativeExpr(listOf(IntRef("s1"), IntRef("s2")), listOf(2, 2), listOf(2, 2), 3),
                        ),
                    ),
                )
            }
        }.compile()
        val s1 = compiled.intVarIdByName.getValue("s1")
        val s2 = compiled.intVarIdByName.getValue("s2")
        val b = compiled.boolVarIdByName.getValue("b")
        val sat = assertIs<SolveResult.Sat>(
            LocalSearchSolver(compiled.problem.bake()).solve(LocalSearchParams(randomSeed = 0L, maxFlips = 500)),
        )
        assertFalse(sat.assignment.boolValue(b))
        val a1 = sat.assignment.intValue(s1)
        val a2 = sat.assignment.intValue(s2)
        assertTrue(a1 < a2 + 2L && a2 < a1 + 2L)
    }

    @Test
    fun `reified cumulative at Long MAX_VALUE capacity should detect overflowed demand sum`() {
        val problem = intProblem(
            arrayOf(IntDomain(0L, 0L), IntDomain(0L, 0L)),
            Reified(
                0,
                Cumulative(intArrayOf(0, 1), longArrayOf(1L, 1L), longArrayOf(Long.MAX_VALUE, 1L), Long.MAX_VALUE),
            ),
            numBoolVars = 1,
        )
        val directBaked = problem.bake()
        assertFalse(assertIs<SolveResult.Sat>(solveUnder(directBaked)).assignment.boolValue(0))
        assertIs<SolveResult.Unsat>(solveUnder(directBaked, bools = mapOf(0 to true)))
        assertFalse(
            assertIs<SolveResult.Sat>(
                LocalSearchSolver(directBaked).solve(LocalSearchParams(randomSeed = 0L, maxFlips = 200)),
            ).assignment.boolValue(0),
        )
        val presolved = PresolvePipeline.run(problem, null, PresolveConfig.DEFAULT, true)
        val expandedSat = assertIs<SolveResult.Sat>(solveUnder(presolved.problem.bake()))
        assertFalse(presolved.reconstruct(expandedSat.assignment).boolValue(0))
        val pinnedTrue = problem.withFactors(problem.factors + Clause(intArrayOf(Lit.make(0, true))))
        val structuralOnly = PresolvePipeline.run(pinnedTrue, null, PresolveConfig.parse("off,+structural"), true)
        assertFalse(
            LocalSearchSolver(structuralOnly.problem.bake()).solve(LocalSearchParams(randomSeed = 0L, maxFlips = 200))
                is SolveResult.Sat,
        )
    }

    @Test
    fun `tight presolve budget should keep reified global intact rather than dropping equivalence clauses`() {
        val problem = intProblem(
            arrayOf(IntDomain(0L, 2L), IntDomain(0L, 2L), IntDomain(0L, 2L)),
            Reified(0, Cumulative(intArrayOf(0, 1, 2), longArrayOf(2L, 2L, 2L), longArrayOf(2L, 2L, 2L), 3L)),
            numBoolVars = 1,
        )
        val overloaded = mapOf(0 to 0L, 1 to 0L, 2 to 0L)
        val res = PresolvePipeline.run(
            problem, null, PresolveConfig.parse("off,+structural"),
            solutionSetSensitive = true, presolveBudget = PresolveBudget(10L),
        )
        assertEquals(1, res.problem.factors.filterIsInstance<Reified>().size)
        assertIs<SolveResult.Unsat>(solveUnder(res.problem.bake(), overloaded, mapOf(0 to true)))
        assertIs<SolveResult.Sat>(solveUnder(res.problem.bake(), overloaded, mapOf(0 to false)))
    }

    @Test
    fun `ample presolve budget should expand reified global while preserving equivalence`() {
        val problem = intProblem(
            arrayOf(IntDomain(0L, 2L), IntDomain(0L, 2L), IntDomain(0L, 2L)),
            Reified(0, Cumulative(intArrayOf(0, 1, 2), longArrayOf(2L, 2L, 2L), longArrayOf(2L, 2L, 2L), 3L)),
            numBoolVars = 1,
        )
        val overloaded = mapOf(0 to 0L, 1 to 0L, 2 to 0L)
        val res = PresolvePipeline.run(
            problem, null, PresolveConfig.parse("off,+structural"),
            solutionSetSensitive = true, presolveBudget = PresolveBudget(50_000L),
        )
        assertEquals(0, res.problem.factors.filterIsInstance<Reified>().size)
        assertIs<SolveResult.Unsat>(solveUnder(res.problem.bake(), overloaded, mapOf(0 to true)))
        assertIs<SolveResult.Sat>(solveUnder(res.problem.bake(), overloaded, mapOf(0 to false)))
    }

    @Test
    fun `pinned true reified cumulative with overflowing integrated overage should preserve overload scoring`() {
        val quarterMax = Long.MAX_VALUE / 4L
        val problem = intProblem(
            arrayOf(IntDomain(0L, 16L), IntDomain(0L, 16L), IntDomain(0L, 16L)),
            Clause(intArrayOf(Lit.make(0, true))),
            Reified(
                0,
                Cumulative(
                    intArrayOf(0, 1, 2), longArrayOf(8L, 8L, 8L),
                    longArrayOf(quarterMax, quarterMax, quarterMax), 2L * quarterMax,
                ),
            ),
            numBoolVars = 1,
        )
        val presolved = PresolvePipeline.run(problem, null, PresolveConfig.parse("off,+structural"), true)
        val state = LocalSearchState(LocalSearchModel.open(presolved.problem), Random(0))
        for (b in 0 until presolved.problem.numBoolVars) state.assignment.setBool(b, true)
        for (i in 0..2) state.assignment.setInt(i, 0L)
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
                0,
                Cumulative(IntArray(tasks) { it }, LongArray(tasks) { 1L }, LongArray(tasks) { 1L }, tasks.toLong()),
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
                0,
                Cumulative(
                    IntArray(tasks) { it },
                    LongArray(tasks) { 1L },
                    LongArray(tasks) { 1L },
                    (tasks - 1).toLong(),
                ),
            ),
            numBoolVars = 1,
        )
        val initial = Sample(bools = booleanArrayOf(true), ints = LongArray(tasks) { 0L })
        var polls = 0
        val result = LocalSearchSolver(problem.bake()).solve(
            LocalSearchParams(
                randomSeed = 0L, maxFlips = 50L, initialAssignment = initial,
                cancellation = ExecutionControl { ++polls > 5 },
            ),
        )
        assertIs<SolveResult.Unknown>(result)
    }
}
