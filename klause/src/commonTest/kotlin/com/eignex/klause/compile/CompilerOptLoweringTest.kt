package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.formats.json.JsonSchema
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.model.AllDifferentOpt
import com.eignex.klause.model.And
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.BoolSpec
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.Not
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.linear.toSample
import com.eignex.klause.solver.pipeline.source
import kotlin.test.Test
import kotlin.test.assertEquals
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
        assertTrue(BacktrackSolver.withLp(restricted(unpinned).bake())
            .solve(BacktrackParams(randomSeed = 0L)) is SolveResult.Sat)
        assertTrue(BacktrackSolver.withLp(restricted(pinned).bake())
            .solve(BacktrackParams(randomSeed = 0L)) is SolveResult.Unsat)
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
        assertIs<SolveResult.Unsat>(solveUnder(baked, mapOf(x to 5_000_000_000L, y to 5_000_000_000L)))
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
}
