package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.formats.json.JsonSchema
import com.eignex.klause.localsearch.FixedCadenceRestart
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.BoolSpec
import com.eignex.klause.model.CardinalityExpr
import com.eignex.klause.model.CostMddExpr
import com.eignex.klause.model.CostRegularExpr
import com.eignex.klause.model.FloatLinearConstraint
import com.eignex.klause.model.FloatSpec
import com.eignex.klause.model.Iff
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntScale
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.IntSum
import com.eignex.klause.model.MddExpr
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.Not
import com.eignex.klause.model.RegularExpr
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.model.TableConstraint
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.BoolHandle
import com.eignex.klause.schema.CampaignSchema
import com.eignex.klause.schema.NominalHandle
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.abs
import com.eignex.klause.schema.allDifferentExcept
import com.eignex.klause.schema.atLeast
import com.eignex.klause.schema.atMost
import com.eignex.klause.schema.eq
import com.eignex.klause.schema.ge
import com.eignex.klause.schema.iff
import com.eignex.klause.schema.le
import com.eignex.klause.schema.lexLeq
import com.eignex.klause.schema.minus
import com.eignex.klause.schema.nValueOpt
import com.eignex.klause.schema.plus
import com.eignex.klause.schema.times
import com.eignex.klause.schema.valuePrecede
import com.eignex.klause.solution.Assumptions
import com.eignex.skema.SchemaDef
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CompilerTest {
    @Test
    fun `an independent strict component should preserve exact rational equalities`() {
        val compiled = SchemaDef<SchemaEntry>(
            mapOf(
                "exact" to FloatSpec(0.0, 1.0),
                "grid" to FloatSpec(0.0, 1.0),
                "b" to BoolSpec,
                "boolean" to NamedConstraint(Not(BoolRef("b"))),
                "exactRow" to NamedConstraint(
                    FloatLinearConstraint(doubleArrayOf(3.0), listOf("exact"), IntCmpOp.EQ, 1.0),
                ),
                "gridRow" to NamedConstraint(
                    FloatLinearConstraint(doubleArrayOf(1.0), listOf("grid"), IntCmpOp.GT, 0.25),
                ),
            ),
        ).compile()

        val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0))
        val sample = assertIs<SolveResult.Sat>(result).assignment

        val exactId = compiled.realVarIdByName.getValue("exact")
        val rational = requireNotNull(sample.exactReals)[exactId]
        assertEquals(BigFraction.ONE, rational * BigFraction.ofLong(3))
        val grid = sample.approximateRealValue(compiled.realVarIdByName.getValue("grid"))
        assertTrue(grid > 0.25 && grid <= 1.0)
    }

    @Test
    fun `interleaved compilation should keep resource settings through solving`() {
        val definition = SchemaDef<SchemaEntry>(
            mapOf(
                "budget" to IntSpec(0, 4),
                "floor" to NamedConstraint(IntCompare(IntRef("budget"), IntCmpOp.GE, IntLit(1))),
            ),
        )
        val small = KlauseConfig.DEFAULT.copy(bitsetThreshold = 8, lpMaxTableauCells = 1)
        val large = KlauseConfig.DEFAULT.copy(bitsetThreshold = 4096)
        val saved = KlauseConfig.current
        try {
            val first = definition.compile(small)
            KlauseConfig.current = small
            val second = definition.compile(large)
            KlauseConfig.current = large.copy(bitsetThreshold = 1, lpMaxTableauCells = 1)
            val firstBaked = first.problem.bake()
            val secondBaked = second.problem.bake()
            val pins = Assumptions(ints = mapOf(first.intVarIdByName.getValue("budget") to 2L))

            assertEquals(small.problemSettings(), firstBaked.settings)
            assertEquals(large.problemSettings(), secondBaked.settings)
            assertTrue(LpAutoConfig.recommend(firstBaked).bounding)
            assertTrue(LpAutoConfig.recommend(secondBaked).bounding)
            for (compiled in listOf(first, second)) {
                val result = assertIs<SolveResult.Sat>(
                    BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(
                        randomSeed = 0L,
                        assumptions = pins,
                    )),
                )
                assertEquals(2L, result.assignment.ints[0])
            }
        } finally {
            KlauseConfig.current = saved
        }
    }

    @Test
    fun `presolve should use the span policy captured at compilation`() {
        val definition = SchemaDef<SchemaEntry>(
            mapOf(
                "budget" to IntSpec(0, 4),
                "peer" to IntSpec(0, 4),
                "floor" to NamedConstraint(IntCompare(IntRef("budget"), IntCmpOp.GE, IntRef("peer"))),
            ),
        )
        val low = definition.compile(KlauseConfig.DEFAULT.copy(largeSpanThreshold = 0))
        val high = definition.compile(KlauseConfig.DEFAULT.copy(largeSpanThreshold = Long.MAX_VALUE))
        val saved = KlauseConfig.current
        try {
            KlauseConfig.current = KlauseConfig.DEFAULT.copy(largeSpanThreshold = Long.MAX_VALUE)
            val lowOutcome = PresolvePipeline.run(low.problem, null, PresolveConfig.NONE, false)
            KlauseConfig.current = KlauseConfig.DEFAULT.copy(largeSpanThreshold = 0)
            val highOutcome = PresolvePipeline.run(high.problem, null, PresolveConfig.NONE, false)

            assertTrue(lowOutcome.stats.lpStats.rootWorkOps.sum > 0L)
            assertEquals(0.0, highOutcome.stats.lpStats.rootWorkOps.sum)
        } finally {
            KlauseConfig.current = saved
        }
    }

    @Test
    fun `an end to end solve should decode valid assignments`() {
        val schema = CampaignSchema()
        val compiled = schema.compile()
        val solver = LocalSearchSolver(
            compiled.problem.bake(),
            restartPolicy = FixedCadenceRestart(maxFlipsBeforeRestart = 200),
        )
        val samples = solver.samples(LocalSearchParams(maxFlips = 5_000, randomSeed = 11)).take(40).toList()
        assertEquals(5, samples.toSet().size)
        for (s in samples) {
            val type = compiled.decode(schema.type, s)
            val premium = compiled.decode(schema.premium, s)
            assertTrue(
                !(type == "a" && premium),
                "Constraint violated: type=$type premium=$premium",
            )
        }
    }

    @Test
    fun `a float var should lower to an LP-only column and decode`() {
        class FloatTune : VariableSchema() {
            val rate by floatVar(min = 0.0, max = 1.0)
            val highRate by constraint { rate ge 0.5 }
        }
        val schema = FloatTune()
        val compiled = schema.compile()
        assertEquals(1, compiled.problem.numRealVars)
        val sat = assertIs<SolveResult.Sat>(
            BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 99)),
        )
        val rate = compiled.decode(schema.rate, sat.assignment)
        assertTrue(rate >= 0.5 - 1e-9, "rate=$rate violated ge 0.5")
        assertTrue(rate in -1e-9..(1.0 + 1e-9), "rate=$rate out of [0,1]")
    }

    @Test
    fun `constant false comparisons should compile to unsat`() {
        class FalseEq : VariableSchema() {
            val x by intVar(min = 0, max = 5)
            val cap by constraint { (x - x) eq 5 }
        }
        class FalseLe : VariableSchema() {
            val x by intVar(min = 0, max = 5)
            val cap by constraint { (x - x + 5) le 1 }
        }
        for (schema in listOf(FalseEq(), FalseLe())) {
            val compiled = schema.compile()

            val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0))

            assertIs<SolveResult.Unsat>(result)
        }
    }

    @Test
    fun `empty relation table and automaton constraints should compile to unsat`() {
        val x = listOf(IntRef("x"))
        val c = IntRef("c")
        val constraints = listOf(
            "falseTable" to TableConstraint(listOf(IntLit(0)), listOf(listOf(1)), negative = false),
            "emptyRegular" to RegularExpr(x, 1, 2, listOf(0, 0), q0 = 1, accepting = emptyList()),
            "emptyMddTransitions" to MddExpr(x, listOf(1, 1), listOf(0, 0), emptyList(), 0, listOf(0)),
            "emptyMddAccepting" to MddExpr(x, listOf(1, 1), listOf(0, 3), listOf(0, 1, 0), 0, emptyList()),
            "emptyCostRegularTransitions" to
                CostRegularExpr(x, 1, 2, listOf(0, 0), listOf(0, 0), 1, listOf(1), c),
            "emptyCostRegularAccepting" to
                CostRegularExpr(x, 1, 2, listOf(1, 1), listOf(1, 1), 1, emptyList(), c),
            "emptyCostMddTransitions" to
                CostMddExpr(x, listOf(1, 1), listOf(0, 0), emptyList(), 0, listOf(0), c),
            "emptyCostMddAccepting" to
                CostMddExpr(x, listOf(1, 1), listOf(0, 4), listOf(0, 1, 0, 1), 0, emptyList(), c),
        )
        for ((label, expr) in constraints) {
            val compiled = SchemaDef<SchemaEntry>(
                mapOf(
                    "x" to IntSpec(1, 2),
                    "c" to IntSpec(0, 5),
                    "constraint" to NamedConstraint(expr),
                ),
            ).compile()

            val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0))

            assertIs<SolveResult.Unsat>(result, label)
        }
    }

    @Test
    fun `coefficients and constants beyond 32 bits should keep their exact value`() {
        class ScaledOperand : VariableSchema() {
            val x by intVar(min = 0, max = 100_000)
            val c by constraint { (1_000_000 * x).abs() le 5 }
        }

        class NestedScale : VariableSchema() {
            val x by intVar(min = 0, max = 10)
            val c by constraint { (100_000 * (100_000 * x + 1)) le 100_000 }
        }

        for (compiled in listOf(ScaledOperand().compile(), NestedScale().compile())) {
            val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0))

            val assignment = assertIs<SolveResult.Sat>(result).assignment
            assertEquals(0L, assignment.intValue(compiled.intVarIdByName.getValue("x")))
        }
    }

    @Test
    fun `a constant sum beyond 32 bits should refute the comparison it breaks`() {
        class S : VariableSchema() {
            val x by intVar(min = 0, max = 10)
            val c by constraint { (x + 2_000_000_000 + 2_000_000_000) le 0 }
        }

        val result = BacktrackSolver(S().compile().problem.bake()).solve(BacktrackParams(randomSeed = 0))

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `implied and symmetry breaking constraints should mark their factors`() {
        class S : VariableSchema() {
            val x by intVar(0, 3)
            val y by intVar(0, 3)
            val required by constraint { valuePrecede(1, 2, listOf(x, y)) }
            val implied by impliedConstraint { allDifferentExcept(listOf(x, y), setOf(0L)) }
            val symmetry by symmetryBreakingConstraint { lexLeq(listOf(x), listOf(y)) }
        }

        val problem = S().compile().problem

        assertEquals(listOf(false, true, true), problem.impliedFactorMask?.toList())
        assertTrue(problem.hasSymmetryBreaking)
    }

    @Test
    fun `top level comparisons should admit valid assignments beyond signed int bounds`() {
        val comparisons = listOf(
            "unit" to IntCompare(IntSum(listOf(IntRef("x"), IntLit(Int.MIN_VALUE))), IntCmpOp.LE, IntLit(0)),
            "multi" to IntCompare(
                IntSum(listOf(IntRef("x"), IntRef("y"), IntLit(Int.MIN_VALUE))),
                IntCmpOp.LE,
                IntLit(0),
            ),
            "constant" to IntCompare(IntLit(Int.MIN_VALUE), IntCmpOp.LE, IntLit(0)),
        )
        for ((label, comparison) in comparisons) {
            val compiled = SchemaDef<SchemaEntry>(
                mapOf("x" to IntSpec(0, 0), "y" to IntSpec(0, 0), "c" to NamedConstraint(comparison)),
            ).compile()

            val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0))

            assertIs<SolveResult.Sat>(result, label)
        }
    }

    @Test
    fun `top level negated comparison should reject invalid assignments beyond signed int bounds`() {
        val comparison = IntCompare(
            IntSum(listOf(IntScale(-1, IntRef("x")), IntLit(Int.MAX_VALUE))),
            IntCmpOp.LT,
            IntLit(0),
        )
        val compiled = SchemaDef<SchemaEntry>(
            mapOf("x" to IntSpec(0, 0), "c" to NamedConstraint(comparison)),
        ).compile()

        val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0))

        assertIs<SolveResult.Unsat>(result)
    }

    @Test
    fun `reified comparisons should preserve truth values beyond signed int bounds`() {
        val cases = listOf(
            Triple(
                "unit",
                IntCompare(IntSum(listOf(IntRef("x"), IntLit(Int.MIN_VALUE))), IntCmpOp.LE, IntLit(0)),
                true,
            ),
            Triple(
                "multi",
                IntCompare(
                    IntSum(listOf(IntRef("x"), IntRef("y"), IntLit(Int.MIN_VALUE))),
                    IntCmpOp.LE,
                    IntLit(0),
                ),
                true,
            ),
            Triple(
                "constant",
                IntCompare(IntLit(Int.MIN_VALUE), IntCmpOp.LE, IntLit(0)),
                true,
            ),
            Triple(
                "negated",
                IntCompare(
                    IntSum(listOf(IntScale(-1, IntRef("x")), IntLit(Int.MAX_VALUE))),
                    IntCmpOp.LT,
                    IntLit(0),
                ),
                false,
            ),
        )
        for ((label, comparison, expected) in cases) {
            val compiled = SchemaDef<SchemaEntry>(
                mapOf(
                    "x" to IntSpec(0, 0),
                    "y" to IntSpec(0, 0),
                    "flag" to BoolSpec,
                    "c" to NamedConstraint(Iff(BoolRef("flag"), comparison)),
                ),
            ).compile()

            val sample = assertIs<SolveResult.Sat>(
                BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0)),
                label,
            ).assignment

            assertEquals(expected, sample.boolValue(compiled.boolVarIdByName.getValue("flag")), label)
        }
    }

    @Test
    fun `boolean cardinality should accept vacuous bounds`() {
        val cases = listOf(
            "atMost above arity" to { b: BoolHandle -> atMost(2, b) },
            "atLeast below zero" to { b: BoolHandle -> atLeast(-1, b) },
        )
        for ((label, build) in cases) {
            val schema = object : VariableSchema() {
                val b by boolVar()
                val c by constraint { build(b) }
            }

            val result = BacktrackSolver(schema.compile().problem.bake()).solve(BacktrackParams(randomSeed = 0L))

            assertIs<SolveResult.Sat>(result, label)
        }
    }

    @Test
    fun `boolean cardinality should reject impossible bounds`() {
        val cases = listOf(
            "atLeast above arity" to { b: BoolHandle -> atLeast(2, b) },
            "atMost below zero" to { b: BoolHandle -> atMost(-1, b) },
            "inverted range" to { b: BoolHandle ->
                CardinalityExpr(listOf(b.toExpr()), min = 2, max = 1)
            },
        )
        for ((label, build) in cases) {
            val schema = object : VariableSchema() {
                val b by boolVar()
                val c by constraint { build(b) }
            }

            val result = BacktrackSolver(schema.compile().problem.bake()).solve(BacktrackParams(randomSeed = 0L))

            assertIs<SolveResult.Unsat>(result, label)
        }
    }

    @Test
    fun `reified boolean cardinality should fold vacuous and impossible bounds`() {
        val cases = listOf(
            Triple("vacuous atMost", { b: BoolHandle -> atMost(2, b) }, true),
            Triple("impossible atLeast", { b: BoolHandle -> atLeast(2, b) }, false),
        )
        for ((label, build, expected) in cases) {
            val schema = object : VariableSchema() {
                val b by boolVar()
                val flag by boolVar()
                val c by constraint { flag iff build(b) }
            }

            val compiled = schema.compile()
            val assignment = assertIs<SolveResult.Sat>(
                BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
                label,
            ).assignment

            assertEquals(expected, assignment.boolValue(compiled.boolVarIdByName.getValue("flag")), label)
        }
    }

    @Test
    fun `direct optional nValue should materialize a literal count`() {
        class Direct : VariableSchema() {
            val x by intVar(1, 1)
            val b by boolVar()
            val c by constraint { nValueOpt(IntLit(1), listOf(x), listOf(b)) }
        }

        val compiled = Direct().compile()
        val assignment = assertIs<SolveResult.Sat>(
            BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        ).assignment

        assertTrue(assignment.boolValue(compiled.boolVarIdByName.getValue("b")))
    }

    @Test
    fun `duplicate nominal labels should allocate one indicator per distinct label`() {
        val compiled = JsonSchema.parse("""{"entries":{"x":{"nominal":["a","a","b"]}}}""").compile()
        val solver = BacktrackSolver(compiled.problem.bake())
        val handle = NominalHandle("x", listOf("a", "b"))

        val count = solver.exactCount().last()
        val labels = solver.enumerate(BacktrackParams(randomSeed = 0L)).map { compiled.decode(handle, it) }.toList()

        assertEquals(2L, count.estimate)
        assertEquals(2, labels.size)
        assertEquals(setOf("a", "b"), labels.toSet())
    }

    @Test
    fun `equality against Int min value should compile and solve in both operand orders`() {
        val min = Int.MIN_VALUE
        val schemas = listOf(
            """{"entries":{"x":{"int":[$min,$min]},"r":{"constraint":{"eq":[{"ref":"x"},$min]}}}}""",
            """{"entries":{"x":{"int":[$min,$min]},"r":{"constraint":{"eq":[$min,{"ref":"x"}]}}}}""",
        )

        for (json in schemas) {
            val compiled = JsonSchema.parse(json).compile()
            val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0L))

            val sample = assertIs<SolveResult.Sat>(result).assignment
            assertEquals(min.toLong(), sample.intValue(compiled.intVarIdByName.getValue("x")))
        }
    }

    @Test
    fun `reified equality against Int min value should compile in both operand orders`() {
        val min = Int.MIN_VALUE
        val comparisons = listOf(
            IntCompare(IntRef("x"), IntCmpOp.EQ, IntLit(min)),
            IntCompare(IntLit(min), IntCmpOp.EQ, IntRef("x")),
        )

        for (comparison in comparisons) {
            val compiled = SchemaDef<SchemaEntry>(
                mapOf(
                    "x" to IntSpec(min, min),
                    "flag" to BoolSpec,
                    "c" to NamedConstraint(Iff(BoolRef("flag"), comparison)),
                ),
            ).compile()

            val sample = assertIs<SolveResult.Sat>(
                BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
            ).assignment
            assertTrue(sample.boolValue(compiled.boolVarIdByName.getValue("flag")))
        }
    }
}
