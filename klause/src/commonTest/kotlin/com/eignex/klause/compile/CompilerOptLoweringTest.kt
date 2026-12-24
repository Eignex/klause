package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.formats.json.JsonSchema
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.model.AllDifferent
import com.eignex.klause.model.AllDifferentOpt
import com.eignex.klause.model.And
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.BoolSpec
import com.eignex.klause.model.CircuitExpr
import com.eignex.klause.model.CumulativeExpr
import com.eignex.klause.model.CumulativeExprOpt
import com.eignex.klause.model.Iff
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.IntSum
import com.eignex.klause.model.NValueExprOpt
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.Not
import com.eignex.klause.model.SubcircuitExpr
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.solver.pipeline.toSample
import com.eignex.klause.solver.solveSample
import com.eignex.klause.solver.source
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue
import com.eignex.klause.factor.global.AllDifferent as AllDifferentFactor

class CompilerOptLoweringTest {
    private class AbsentIntZero : VariableSchema() {
        val x by optIntVar(min = 0, max = 5)
        init {
            constraint(Not(x.present.toExpr()))
        } // force absent
    }

    private class AbsentIntClamped : VariableSchema() {
        val x by optIntVar(min = 2, max = 7) // 0 ∉ domain → clamp to min = 2
        init {
            constraint(Not(x.present.toExpr()))
        }
    }

    private class AbsentBool : VariableSchema() {
        val b by optBoolVar()
        init {
            constraint(Not(b.present.toExpr()))
        }
    }

    private class AbsentFloatZero : VariableSchema() {
        val f by optFloatVar(min = -1.0, max = 1.0)
        init {
            constraint(Not(f.present.toExpr()))
        }
    }

    private class AbsentFloatClamped : VariableSchema() {
        val f by optFloatVar(min = 2.0, max = 7.0)
        init {
            constraint(Not(f.present.toExpr()))
        }
    }

    private class PresentFloat : VariableSchema() {
        val f by optFloatVar(min = -1.0, max = 1.0)
        init {
            constraint(f eq 0.0)
        }
    }

    private fun firstFeasible(compiled: CompiledSchema): Sample {
        if (compiled.problem.numRealVars > 0) {
            val result = LocalSearchSolver.source(compiled).solve(LocalSearchParams(maxFlips = 20_000, randomSeed = 7))
            return assertIs<OpenTheoryResult.Sat>(result).assignment.toSample(compiled.problem)
        }
        val solver = LocalSearchSolver(compiled.problem.bake())
        val s = solver.samples(LocalSearchParams(maxFlips = 20_000, randomSeed = 7)).firstOrNull()
        assertTrue(s != null)
        return s
    }

    @Test
    fun `an absent int should pin to zero when zero is in its domain`() {
        val s = AbsentIntZero()
        val compiled = s.compile()
        val sample = firstFeasible(compiled)
        assertEquals(0, sample.ints[compiled.intVarIdByName.getValue("x")])
    }

    @Test
    fun `an absent int should clamp zero into its domain`() {
        val s = AbsentIntClamped()
        val compiled = s.compile()
        val sample = firstFeasible(compiled)
        assertEquals(2, sample.ints[compiled.intVarIdByName.getValue("x")])
    }

    @Test
    fun `an absent bool should pin to false`() {
        val s = AbsentBool()
        val compiled = s.compile()
        val sample = firstFeasible(compiled)
        assertEquals(false, sample.bools[compiled.boolVarIdByName.getValue("b")])
    }

    @Test
    fun `an absent float should pin to the canonical real default`() {
        val s = AbsentFloatZero()
        val compiled = s.compile()
        val sample = firstFeasible(compiled)
        assertEquals(0.0, compiled.decode(s.f.value, sample))
        assertEquals(null, compiled.decode(s.f, sample))
    }

    @Test
    fun `an absent float should clamp its default into the domain`() {
        val s = AbsentFloatClamped()
        val compiled = s.compile()
        val sample = firstFeasible(compiled)
        assertEquals(2.0, compiled.decode(s.f.value, sample))
        assertEquals(null, compiled.decode(s.f, sample))
    }

    @Test
    fun `a present float should decode to its real value`() {
        val s = PresentFloat()
        val compiled = s.compile()
        val sample = firstFeasible(compiled)
        assertEquals(0.0, compiled.decode(s.f, sample))
    }

    @Test
    fun `the float pin should reject a non-default real value only when enabled`() {
        val pinned = AbsentFloatZero().compile(semanticOverrides = SemanticOverrides(pinAbsentOptionalValues = true))
        val unpinned = AbsentFloatZero().compile(semanticOverrides = SemanticOverrides(pinAbsentOptionalValues = false))
        fun restricted(compiled: CompiledSchema) = compiled.problem.withFactors(compiled.problem.factors +
            com.eignex.klause.factor.arithmetic.Linear(intArrayOf(), doubleArrayOf(),
                intArrayOf(compiled.realVarIdByName.getValue("f")), doubleArrayOf(1.0),
                com.eignex.klause.ir.LinearOp.EQ, 0.5))
        assertTrue(BacktrackSolver(restricted(unpinned).bake())
            .solve(BacktrackParams(randomSeed = 0L)) is SolveResult.Sat)
        assertTrue(BacktrackSolver(restricted(pinned).bake())
            .solve(BacktrackParams(randomSeed = 0L)) is SolveResult.Unsat)
    }

    private class ReifiedAllDiff(n: Int) : VariableSchema() {
        init {
            for (i in 0 until n) add("x$i", IntSpec(0, n - 1))
            add("b", BoolSpec)
            add("c", NamedConstraint(Iff(BoolRef("b"), AllDifferent((0 until n).map { IntRef("x$it") }))))
        }
    }

    private class ReifiedAllDiffOpt(n: Int) : VariableSchema() {
        init {
            for (i in 0 until n) add("x$i", IntSpec(0, 1))
            for (i in 0 until n) add("p$i", BoolSpec)
            add("b", BoolSpec)
            add(
                "c",
                NamedConstraint(
                    Iff(
                        BoolRef("b"),
                        AllDifferentOpt(
                            (0 until n).map { IntRef("x$it") },
                            (0 until n).map { BoolRef("p$it") },
                        ),
                    ),
                ),
            )
        }
    }

    private fun satisfiable(
        compiled: CompiledSchema,
        baked: BakedProblem,
        terms: List<Long>,
        presents: List<Boolean>,
        flag: Boolean,
    ): Boolean {
        val ints = terms.indices.associate { compiled.intVarIdByName.getValue("x$it") to terms[it] }
        val bools = presents.indices.associate { compiled.boolVarIdByName.getValue("p$it") to presents[it] } +
            (compiled.boolVarIdByName.getValue("b") to flag)
        val params = BacktrackParams(randomSeed = 0L, assumptions = Assumptions(ints = ints, bools = bools))
        return BacktrackSolver(baked).solve(params) is SolveResult.Sat
    }

    private fun tuples(n: Int, values: Int): List<List<Long>> = (0 until n).fold(listOf(emptyList())) { acc, _ ->
        acc.flatMap { prefix -> (0 until values).map { prefix + it.toLong() } }
    }

    @Test
    fun `reified opt all different should hold exactly when the present terms are distinct`() {
        val n = 3
        val compiled = ReifiedAllDiffOpt(n).compile()
        val baked = compiled.problem.bake()
        for (terms in tuples(n, 2)) {
            for (mask in 0 until (1 shl n)) {
                val presents = (0 until n).map { (mask shr it) and 1 == 1 }
                val shown = terms.indices.filter { presents[it] }.map { terms[it] }
                val distinct = shown.toSet().size == shown.size
                assertTrue(
                    satisfiable(compiled, baked, terms, presents, distinct),
                    "no model with the reified literal $distinct for $terms presents $presents",
                )
                assertTrue(
                    !satisfiable(compiled, baked, terms, presents, !distinct),
                    "a model accepts the reified literal ${!distinct} for $terms presents $presents",
                )
            }
        }
    }

    @Test
    fun `reified all different should preserve truth across lowering arities`() {
        for (n in listOf(3, 4, 8)) {
            val compiled = ReifiedAllDiff(n).compile()
            val baked = compiled.problem.bake()
            val distinct = (0 until n).map(Int::toLong)
            val duplicate = List(n) { 0L }
            assertTrue(
                satisfiable(compiled, baked, distinct, emptyList(), flag = true),
                "distinct terms rejected at n=$n",
            )
            assertTrue(
                !satisfiable(compiled, baked, distinct, emptyList(), flag = false),
                "distinct terms accepted as false at n=$n",
            )
            assertTrue(
                satisfiable(compiled, baked, duplicate, emptyList(), flag = false),
                "duplicate terms rejected at n=$n",
            )
            assertTrue(
                !satisfiable(compiled, baked, duplicate, emptyList(), flag = true),
                "duplicate terms accepted as true at n=$n",
            )
        }
    }

    private class ReifiedCircuit(n: Int, offset: Int, sub: Boolean) : VariableSchema() {
        init {
            for (i in 0 until n) add("x$i", IntSpec(0, n))
            add("b", BoolSpec)
            val succ = (0 until n).map { IntRef("x$it") }
            val circuit = if (sub) SubcircuitExpr(succ, offset) else CircuitExpr(succ, offset)
            add("c", NamedConstraint(Iff(BoolRef("b"), circuit)))
        }
    }

    private fun assertReifiedCircuitTruth(sub: Boolean, offset: Int, cases: Map<List<Long>, Boolean>) {
        for ((n, sized) in cases.entries.groupBy { it.key.size }) {
            val compiled = ReifiedCircuit(n, offset, sub).compile()
            val baked = compiled.problem.bake()
            for ((succ, holds) in sized) {
                for (flag in listOf(false, true)) {
                    assertEquals(
                        flag == holds,
                        satisfiable(compiled, baked, succ, emptyList(), flag),
                        "sub=$sub offset=$offset successors=$succ flag=$flag",
                    )
                }
            }
        }
    }

    @Test
    fun `reified circuit should hold exactly when the successors form one full cycle`() {
        assertReifiedCircuitTruth(
            sub = false,
            offset = 0,
            cases = mapOf(
                listOf(1L, 2L, 0L) to true,
                listOf(1L, 0L, 2L) to false,
                listOf(1L, 2L, 1L) to false,
                listOf(1L, 2L, 3L) to false,
                listOf(1L, 0L, 3L, 2L) to false,
            ),
        )
    }

    @Test
    fun `reified subcircuit should hold exactly when the included nodes form one cycle`() {
        assertReifiedCircuitTruth(
            sub = true,
            offset = 0,
            cases = mapOf(
                listOf(0L, 2L, 1L) to true,
                listOf(0L, 1L, 2L) to true,
                listOf(1L, 1L, 2L) to false,
                listOf(0L, 1L, 3L) to false,
                listOf(1L, 0L, 3L, 2L) to false,
            ),
        )
    }

    @Test
    fun `reified circuits should read successors relative to the value offset`() {
        assertReifiedCircuitTruth(
            sub = false,
            offset = 1,
            cases = mapOf(listOf(2L, 3L, 1L) to true, listOf(1L, 2L, 0L) to false),
        )
        assertReifiedCircuitTruth(
            sub = true,
            offset = 1,
            cases = mapOf(listOf(1L, 3L, 2L) to true, listOf(0L, 2L, 3L) to false),
        )
    }

    @Test
    fun `reified circuits should be false when a successor variable is repeated`() {
        for (sub in listOf(false, true)) {
            val x = IntRef("x")
            val succ = listOf(x, x)
            val schema = object : VariableSchema() {
                init {
                    add("x", IntSpec(0, 1))
                    add("b", BoolSpec)
                    val circuit = if (sub) SubcircuitExpr(succ) else CircuitExpr(succ)
                    add("c", NamedConstraint(Iff(BoolRef("b"), circuit)))
                }
            }
            val compiled = schema.compile()
            val sat = assertIs<SolveResult.Sat>(BacktrackSolver(compiled.problem.bake()).solve())
            assertFalse(sat.assignment.boolValue(compiled.boolVarIdByName.getValue("b")), "sub=$sub")
        }
    }

    @Test
    fun `reified optional nValue should keep full width values without truncating to int`() {
        val wide = 4_294_967_296L
        val definition = JsonSchema.parse(
            """{"entries":{
                "x":{"intDomain":{"lower":$wide,"upper":$wide}},
                "y":{"intDomain":{"lower":0,"upper":0}},
                "n":{"int":[0,2]},
                "px":{"bool":{}},
                "py":{"bool":{}},
                "b":{"bool":{}},
                "pinPx":{"constraint":{"ref":"px"}},
                "pinPy":{"constraint":{"ref":"py"}},
                "pinB":{"constraint":{"ref":"b"}},
                "rel":{"constraint":{"iff":[{"ref":"b"},{"nValueOpt":{
                    "n":{"ref":"n"},"xs":[{"ref":"x"},{"ref":"y"}],"presents":[{"ref":"px"},{"ref":"py"}]
                }}]}}
            }}""",
        )
        val compiled = definition.compile()
        assertTrue(compiled.problem.factors.any { it is Reified && it.body is NValue })

        val nVar = compiled.intVarIdByName.getValue("n")
        val directBaked = compiled.problem.bake()
        val directSat = assertIs<SolveResult.Sat>(BacktrackSolver(directBaked).solve(BacktrackParams(randomSeed = 0L)))
        assertEquals(2L, directSat.assignment.intValue(nVar))
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(directBaked).solve(BacktrackParams(
                randomSeed = 0L,
                assumptions = Assumptions(ints = mapOf(nVar to 1L)),
            )),
        )

        val presolved = PresolvePipeline.run(compiled.problem, null, PresolveConfig.DEFAULT, true)
        assertEquals(0, presolved.problem.factors.filterIsInstance<Reified>().size)
        val expandedBaked = presolved.problem.bake()
        val expandedSat = assertIs<SolveResult.Sat>(BacktrackSolver(expandedBaked)
            .solve(BacktrackParams(randomSeed = 0L)))
        assertEquals(2L, presolved.reconstruct(expandedSat.assignment).intValue(nVar))
    }

    @Test
    fun `reified optional nValue over a wide domain should compile compactly and solve both polarities`() {
        val definition = JsonSchema.parse(
            """{"entries":{
                "x":{"intDomain":{"lower":0,"upper":10000000000,"values":[[0,0],[10000000000,10000000000]]}},
                "y":{"intDomain":{"lower":0,"upper":10000000000,"values":[[0,0],[10000000000,10000000000]]}},
                "n":{"int":[1,2]},
                "px":{"bool":{}},
                "py":{"bool":{}},
                "b":{"bool":{}},
                "pinPx":{"constraint":{"ref":"px"}},
                "pinPy":{"constraint":{"ref":"py"}},
                "rel":{"constraint":{"iff":[{"ref":"b"},{"nValueOpt":{
                    "n":{"ref":"n"},"xs":[{"ref":"x"},{"ref":"y"}],"presents":[{"ref":"px"},{"ref":"py"}]
                }}]}}
            }}""",
        )
        val compiled = definition.compile()
        val x = compiled.intVarIdByName.getValue("x")
        val y = compiled.intVarIdByName.getValue("y")
        val n = compiled.intVarIdByName.getValue("n")
        val b = compiled.boolVarIdByName.getValue("b")

        val cases = listOf(
            Triple(0L, 10_000_000_000L, true),
            Triple(0L, 0L, false),
        )
        val presolved = PresolvePipeline.run(compiled.problem, null, PresolveConfig.DEFAULT, true)
        for (baked in listOf(compiled.problem.bake(), presolved.problem.bake())) {
            for ((xv, yv, holds) in cases) {
                val ints = mapOf(x to xv, y to yv, n to 2L)
                assertIs<SolveResult.Sat>(
                    BacktrackSolver(baked).solve(
                        BacktrackParams(
                            randomSeed = 0L,
                            assumptions = Assumptions(ints = ints, bools = mapOf(b to holds)),
                        ),
                    ),
                )
                assertIs<SolveResult.Unsat>(
                    BacktrackSolver(baked).solve(
                        BacktrackParams(
                            randomSeed = 0L,
                            assumptions = Assumptions(ints = ints, bools = mapOf(b to !holds)),
                        ),
                    ),
                )
            }
        }
    }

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
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(directBaked).solve(BacktrackParams(
                randomSeed = 0L,
                assumptions = Assumptions(bools = mapOf(b to true)),
            )),
        )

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
                assertIs<SolveResult.Sat>(
                    BacktrackSolver(baked).solve(
                        BacktrackParams(
                            randomSeed = 0L,
                            assumptions = Assumptions(ints = ints, bools = pres + (b to holds)),
                        ),
                    ),
                )
                assertIs<SolveResult.Unsat>(
                    BacktrackSolver(baked).solve(
                        BacktrackParams(
                            randomSeed = 0L,
                            assumptions = Assumptions(ints = ints, bools = pres + (b to !holds)),
                        ),
                    ),
                )
            }
        }
    }

    @Test
    fun `top level allDifferent and allDifferentOpt should retain wide domains without int span overflow`() {
        val definition = JsonSchema.parse(
            """{"entries":{
                "x":{"intDomain":{"lower":0,"upper":5000000000,"values":[[0,0],[5000000000,5000000000]]}},
                "y":{"intDomain":{"lower":0,"upper":5000000000,"values":[[0,0],[5000000000,5000000000]]}},
                "px":{"bool":{}},
                "py":{"bool":{}},
                "pinPx":{"constraint":{"ref":"px"}},
                "pinPy":{"constraint":{"ref":"py"}},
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
        val equal = Assumptions(ints = mapOf(x to 5_000_000_000L, y to 5_000_000_000L))
        assertIs<SolveResult.Unsat>(BacktrackSolver(baked).solve(BacktrackParams(randomSeed = 0L, assumptions = equal)))
    }

    @Test
    fun `optional allDifferent over a repeated term should accept compound presences`() {
        val x = IntRef("x")
        val a = BoolRef("a")
        val b = BoolRef("b")
        val schema = object : VariableSchema() {
            init {
                add("x", IntSpec(0, 1))
                add("a", BoolSpec)
                add("b", BoolSpec)
                add("c", NamedConstraint(AllDifferentOpt(listOf(x, x), listOf(And(listOf(a, b)), b))))
            }
        }
        val compiled = schema.compile()
        val baked = compiled.problem.bake()
        fun solve(aValue: Boolean): SolveResult {
            val bools = mapOf(
                compiled.boolVarIdByName.getValue("a") to aValue,
                compiled.boolVarIdByName.getValue("b") to true,
            )
            return BacktrackSolver(baked).solve(BacktrackParams(assumptions = Assumptions(bools = bools)))
        }
        assertIs<SolveResult.Unsat>(solve(aValue = true))
        assertIs<SolveResult.Sat>(solve(aValue = false))
    }

    @Test
    fun `reified optional allDifferent should compile terms whose window exceeds a signed 32 bit integer`() {
        val n = 4
        val schema = object : VariableSchema() {
            init {
                for (i in 0 until n) add("x$i", IntSpec(0, Int.MAX_VALUE))
                for (i in 0 until n) add("p$i", BoolSpec)
                add("b", BoolSpec)
                val terms = (0 until n).map { IntSum(listOf(IntRef("x$it"), IntLit(1))) }
                val presents = (0 until n).map { BoolRef("p$it") }
                add("c", NamedConstraint(Iff(BoolRef("b"), AllDifferentOpt(terms, presents))))
            }
        }
        val compiled = schema.compile()
        val baked = compiled.problem.bake()
        val presents = List(n) { true }
        val top = Int.MAX_VALUE.toLong()
        assertTrue(satisfiable(compiled, baked, listOf(0L, 1L, 2L, top), presents, flag = true))
        assertTrue(!satisfiable(compiled, baked, listOf(0L, top, 2L, top), presents, flag = true))
    }

    @Test
    fun `cancelling budgeted reified global expansion should leave source immutable and reusable`() {
        val schema = object : VariableSchema() {
            init {
                for (i in 0 until 10) {
                    add("x$i", IntSpec(0, 5))
                    add("p$i", BoolSpec)
                }
                add("n", IntSpec(0, 10))
                add("b", BoolSpec)
                add(
                    "rel",
                    NamedConstraint(
                        Iff(
                            BoolRef("b"),
                            NValueExprOpt(
                                n = IntRef("n"),
                                xs = (0 until 10).map { IntRef("x$it") },
                                presents = (0 until 10).map { BoolRef("p$it") },
                            ),
                        ),
                    ),
                )
            }
        }
        val compiled = schema.compile()
        val initialCount = compiled.problem.factors.filterIsInstance<Reified>().size
        assertTrue(initialCount > 0)

        var polls = 0
        val cancelled = PresolvePipeline.run(
            compiled.problem,
            null,
            PresolveConfig.DEFAULT,
            solutionSetSensitive = false,
            cancellation = ExecutionControl { ++polls > 3 },
        )
        assertEquals(initialCount, compiled.problem.factors.filterIsInstance<Reified>().size)
        assertEquals(initialCount, cancelled.problem.factors.filterIsInstance<Reified>().size)

        val completed = PresolvePipeline.run(
            compiled.problem,
            null,
            PresolveConfig.DEFAULT,
            solutionSetSensitive = false,
        )
        assertEquals(0, completed.problem.factors.filterIsInstance<Reified>().size)
        assertIs<SolveResult.Sat>(
            BacktrackSolver.source(compiled.problem).solveSample(BacktrackParams(randomSeed = 0L)),
        )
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
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0L, 0L), IntDomain(0L, 0L)),
            factors = arrayOf(
                Reified(
                    auxBoolVar = 0,
                    body = Cumulative(
                        starts = intArrayOf(0, 1),
                        durations = longArrayOf(1L, 1L),
                        resources = longArrayOf(Long.MAX_VALUE, 1L),
                        capacity = Long.MAX_VALUE,
                    ),
                ),
            ),
        )

        val directBaked = problem.bake()
        assertFalse(assertIs<SolveResult.Sat>(BacktrackSolver(directBaked)
            .solve(BacktrackParams(randomSeed = 0L))).assignment.boolValue(0))
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(directBaked).solve(BacktrackParams(
                randomSeed = 0L,
                assumptions = Assumptions(bools = mapOf(0 to true)),
            )),
        )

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
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0L, 2L), IntDomain(0L, 2L), IntDomain(0L, 2L)),
            factors = arrayOf(
                Reified(
                    auxBoolVar = 0,
                    body = Cumulative(
                        starts = intArrayOf(0, 1, 2),
                        durations = longArrayOf(2L, 2L, 2L),
                        resources = longArrayOf(2L, 2L, 2L),
                        capacity = 3L,
                    ),
                ),
            ),
        )
        val overloadedStarts = mapOf(0 to 0L, 1 to 0L, 2 to 0L)
        val invalid = BacktrackParams(
            randomSeed = 0L,
            assumptions = Assumptions(ints = overloadedStarts, bools = mapOf(0 to true)),
        )
        val valid = BacktrackParams(
            randomSeed = 0L,
            assumptions = Assumptions(ints = overloadedStarts, bools = mapOf(0 to false)),
        )

        val interrupted = PresolvePipeline.run(
            problem,
            null,
            PresolveConfig.parse("off,+structural"),
            solutionSetSensitive = true,
            presolveBudget = PresolveBudget(150L),
        )
        assertEquals(1, interrupted.problem.factors.filterIsInstance<Reified>().size)
        assertIs<SolveResult.Unsat>(BacktrackSolver(interrupted.problem.bake()).solve(invalid))
        assertIs<SolveResult.Sat>(BacktrackSolver(interrupted.problem.bake()).solve(valid))

        val completed = PresolvePipeline.run(
            problem,
            null,
            PresolveConfig.parse("off,+structural"),
            solutionSetSensitive = true,
            presolveBudget = PresolveBudget(50_000L),
        )
        assertEquals(0, completed.problem.factors.filterIsInstance<Reified>().size)
        assertIs<SolveResult.Unsat>(BacktrackSolver(completed.problem.bake()).solve(invalid))
        assertIs<SolveResult.Sat>(BacktrackSolver(completed.problem.bake()).solve(valid))
    }

    @Test
    fun `pinned true reified cumulative with overflowing integrated overage should preserve overload scoring`() {
        val quarterMax = Long.MAX_VALUE / 4L
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0L, 16L), IntDomain(0L, 16L), IntDomain(0L, 16L)),
            factors = arrayOf(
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
            ),
        )

        val presolved = PresolvePipeline.run(problem, null, PresolveConfig.parse("off,+structural"), true)
        val state = LocalSearchState(LocalSearchModel.open(presolved.problem), Random(0))
        for (b in 0 until presolved.problem.numBoolVars) state.assignment.setBool(b, true)
        state.assignment.setInt(0, 0L)
        state.assignment.setInt(1, 0L)
        state.assignment.setInt(2, 0L)
        state.recompute()
        assertTrue(state.cost > 0L)
        val baked = presolved.problem.bake()
        val overlapped = BacktrackParams(
            randomSeed = 0L,
            assumptions = Assumptions(ints = mapOf(0 to 0L, 1 to 0L, 2 to 0L)),
        )
        assertIs<SolveResult.Unsat>(BacktrackSolver(baked).solve(overlapped))
    }

    @Test
    fun `native reified cumulative propagation should stop when cancelled mid scan`() {
        val tasks = 64
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = tasks,
            intDomains = Array(tasks) { IntDomain(0L, 0L) },
            factors = arrayOf(
                Reified(
                    auxBoolVar = 0,
                    body = Cumulative(
                        starts = IntArray(tasks) { it },
                        durations = LongArray(tasks) { 1L },
                        resources = LongArray(tasks) { 1L },
                        capacity = tasks.toLong(),
                    ),
                ),
            ),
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
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = tasks,
            intDomains = Array(tasks) { IntDomain(0L, 10_000_000L) },
            factors = arrayOf(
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
            ),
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

    @Test
    fun `pinned true reified nValue with Long MIN_VALUE target should preserve positive violation score`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(Long.MIN_VALUE, Long.MIN_VALUE), IntDomain(0L, 0L)),
            factors = arrayOf(
                Clause(intArrayOf(Lit.make(0, true))),
                Reified(auxBoolVar = 0, body = NValue(n = 0, xs = intArrayOf(1))),
            ),
        )
        val presolved = PresolvePipeline.run(problem, null, PresolveConfig.parse("off,+structural"), true)
        val state = LocalSearchState(LocalSearchModel.open(presolved.problem), Random(0))
        for (b in 0 until presolved.problem.numBoolVars) state.assignment.setBool(b, true)
        state.assignment.setInt(0, Long.MIN_VALUE)
        state.assignment.setInt(1, 0L)
        state.recompute()
        assertTrue(state.cost > 0L)
    }

    @Test
    fun `generic reified wrapper should support arbitrary discrete body factors in search and local search`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0L, 1L), IntDomain(0L, 1L)),
            factors = arrayOf(Reified(auxBoolVar = 0, body = AllDifferentFactor(intArrayOf(0, 1)))),
        )
        val baked = problem.bake()
        assertIs<SolveResult.Sat>(
            BacktrackSolver(baked).solve(
                BacktrackParams(
                    randomSeed = 0L,
                    assumptions = Assumptions(ints = mapOf(0 to 0L, 1 to 1L), bools = mapOf(0 to true)),
                ),
            ),
        )
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(baked).solve(
                BacktrackParams(
                    randomSeed = 0L,
                    assumptions = Assumptions(ints = mapOf(0 to 0L, 1 to 0L), bools = mapOf(0 to true)),
                ),
            ),
        )
        assertIs<SolveResult.Sat>(
            BacktrackSolver(baked).solve(
                BacktrackParams(
                    randomSeed = 0L,
                    assumptions = Assumptions(ints = mapOf(0 to 0L, 1 to 0L), bools = mapOf(0 to false)),
                ),
            ),
        )
        val ls = assertIs<SolveResult.Sat>(
            LocalSearchSolver(baked).solve(
                LocalSearchParams(
                    randomSeed = 0L,
                    maxFlips = 200L,
                    assumptions = Assumptions(bools = mapOf(0 to false)),
                ),
            ),
        )
        assertEquals(ls.assignment.intValue(0), ls.assignment.intValue(1))
    }

    @Test
    fun `reified small clause should score and solve in local search without casting wrapper`() {
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(
                Reified(auxBoolVar = 0, body = Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true)))),
            ),
        )
        val baked = problem.bake()
        val lsFalse = assertIs<SolveResult.Sat>(
            LocalSearchSolver(baked).solve(
                LocalSearchParams(
                    randomSeed = 0L,
                    maxFlips = 100L,
                    assumptions = Assumptions(bools = mapOf(0 to false)),
                ),
            ),
        )
        assertFalse(lsFalse.assignment.boolValue(1))
        assertFalse(lsFalse.assignment.boolValue(2))

        val lsTrue = assertIs<SolveResult.Sat>(
            LocalSearchSolver(baked).solve(
                LocalSearchParams(
                    randomSeed = 0L,
                    maxFlips = 100L,
                    assumptions = Assumptions(bools = mapOf(0 to true)),
                ),
            ),
        )
        assertTrue(lsTrue.assignment.boolValue(1) || lsTrue.assignment.boolValue(2))
    }

    @Test
    fun `reified wrapper should reject inert non enforcing body factors`() {
        val gaussian = GaussianXor(listOf(Xor(intArrayOf(Lit.make(0, true)), 1)))
        assertFailsWith<IllegalArgumentException> {
            Reified(auxBoolVar = 1, body = gaussian)
        }
    }
}
