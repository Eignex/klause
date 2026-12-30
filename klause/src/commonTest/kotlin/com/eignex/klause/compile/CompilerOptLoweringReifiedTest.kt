package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.formats.json.JsonSchema
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.model.AllDifferent
import com.eignex.klause.model.AllDifferentOpt
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.BoolSpec
import com.eignex.klause.model.CircuitExpr
import com.eignex.klause.model.Iff
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.IntSum
import com.eignex.klause.model.NValueExprOpt
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.SubcircuitExpr
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.pipeline.solveSample
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue
import com.eignex.klause.factor.global.AllDifferent as AllDifferentFactor

class CompilerOptLoweringReifiedTest {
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
        return solveUnder(baked, ints, bools) is SolveResult.Sat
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
        assertIs<SolveResult.Unsat>(solveUnder(directBaked, ints = mapOf(nVar to 1L)))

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
                assertIs<SolveResult.Sat>(solveUnder(baked, ints, mapOf(b to holds)))
                assertIs<SolveResult.Unsat>(solveUnder(baked, ints, mapOf(b to !holds)))
            }
        }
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
    fun `pinned true reified nValue with Long MIN_VALUE target should preserve positive violation score`() {
        val problem = intProblem(
            arrayOf(IntDomain(Long.MIN_VALUE, Long.MIN_VALUE), IntDomain(0L, 0L)),
            Clause(intArrayOf(Lit.make(0, true))),
            Reified(auxBoolVar = 0, body = NValue(n = 0, xs = intArrayOf(1))),
            numBoolVars = 1,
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
        val problem = intProblem(
            arrayOf(IntDomain(0L, 1L), IntDomain(0L, 1L)),
            Reified(auxBoolVar = 0, body = AllDifferentFactor(intArrayOf(0, 1))),
            numBoolVars = 1,
        )
        val baked = problem.bake()
        assertIs<SolveResult.Sat>(solveUnder(baked, mapOf(0 to 0L, 1 to 1L), mapOf(0 to true)))
        assertIs<SolveResult.Unsat>(solveUnder(baked, mapOf(0 to 0L, 1 to 0L), mapOf(0 to true)))
        assertIs<SolveResult.Sat>(solveUnder(baked, mapOf(0 to 0L, 1 to 0L), mapOf(0 to false)))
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
        val problem = boolProblem(
            3,
            Reified(auxBoolVar = 0, body = Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true)))),
        )
        val baked = problem.bake()
        fun solved(output: Boolean): Sample {
            val pinned = Assumptions(bools = mapOf(0 to output))
            val params = LocalSearchParams(randomSeed = 0L, maxFlips = 100L, assumptions = pinned)
            return assertIs<SolveResult.Sat>(LocalSearchSolver(baked).solve(params)).assignment
        }
        val lsFalse = solved(output = false)
        assertFalse(lsFalse.boolValue(1))
        assertFalse(lsFalse.boolValue(2))

        val lsTrue = solved(output = true)
        assertTrue(lsTrue.boolValue(1) || lsTrue.boolValue(2))
    }

    @Test
    fun `reified wrapper should reject inert non enforcing body factors`() {
        val gaussian = GaussianXor(listOf(Xor(intArrayOf(Lit.make(0, true)), 1)))
        assertFailsWith<IllegalArgumentException> {
            Reified(auxBoolVar = 1, body = gaussian)
        }
    }

    @Test
    fun `reified all different over four variables should preserve exact counts without duplicate solutions`() {
        val compiled = ReifiedAllDiff(4).compile()
        val xs = (0 until 4).map { compiled.intVarIdByName.getValue("x$it") }
        val b = compiled.boolVarIdByName.getValue("b")
        val solver = BacktrackSolver(compiled.problem.bake())

        val solutions = solver.enumerate(BacktrackParams(randomSeed = 0L)).toList()
        val projected = solutions.map { sample -> xs.map(sample::intValue) to sample.boolValue(b) }
        val count = solver.exactCount().last()

        assertEquals(256, solutions.size)
        assertEquals(256, projected.toSet().size)
        assertTrue(count.exact)
        assertEquals(256L, count.estimate)
    }

    @Test
    fun `reified optional all different over four variables should preserve exact counts`() {
        val schema = object : VariableSchema() {
            init {
                add("x0", IntSpec(0, 1))
                for (i in 1 until 4) add("x$i", IntSpec(0, 0))
                for (i in 0 until 4) add("p$i", BoolSpec)
                add("b", BoolSpec)
                add(
                    "c",
                    NamedConstraint(
                        Iff(
                            BoolRef("b"),
                            AllDifferentOpt(
                                (0 until 4).map { IntRef("x$it") },
                                (0 until 4).map { BoolRef("p$it") },
                            ),
                        ),
                    ),
                )
            }
        }
        val compiled = schema.compile()
        val xs = (0 until 4).map { compiled.intVarIdByName.getValue("x$it") }
        val ps = (0 until 4).map { compiled.boolVarIdByName.getValue("p$it") }
        val b = compiled.boolVarIdByName.getValue("b")
        val solver = BacktrackSolver(compiled.problem.bake())

        val solutions = solver.enumerate(BacktrackParams(randomSeed = 0L)).toList()
        val projected = solutions.map { sample ->
            Triple(xs.map(sample::intValue), ps.map(sample::boolValue), sample.boolValue(b))
        }
        val count = solver.exactCount().last()

        assertEquals(32, solutions.size)
        assertEquals(32, projected.toSet().size)
        assertTrue(count.exact)
        assertEquals(32L, count.estimate)
    }
}
