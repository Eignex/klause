package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.localsearch.FixedCadenceRestart
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.BoolSpec
import com.eignex.klause.model.FloatLinearConstraint
import com.eignex.klause.model.FloatSpec
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.Not
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.abs
import com.eignex.klause.schema.allDifferentExcept
import com.eignex.klause.schema.eq
import com.eignex.klause.schema.ge
import com.eignex.klause.schema.iff
import com.eignex.klause.schema.implies
import com.eignex.klause.schema.le
import com.eignex.klause.schema.lexLeq
import com.eignex.klause.schema.lt
import com.eignex.klause.schema.minus
import com.eignex.klause.schema.not
import com.eignex.klause.schema.plus
import com.eignex.klause.schema.times
import com.eignex.klause.schema.valuePrecede
import com.eignex.klause.solver.SolveResult
import com.eignex.skema.SchemaDef
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFails
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

private class TinyCampaign : VariableSchema() {
    val premium by boolVar()
    val type by nominal("a", "b", "c")
    val noPremiumForA by constraint { (type eq "a") implies !premium }
}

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
                    BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(assumptions = pins)),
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
        val schema = TinyCampaign()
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
    fun `a constant false equality should fail at compile time`() {
        class S : VariableSchema() {
            val x by intVar(min = 0, max = 5)
            val cap by constraint { (x - x) eq 5 }
        }
        assertFails { S().compile() }
    }

    @Test
    fun `a constant false inequality should fail at compile time`() {
        class S : VariableSchema() {
            val x by intVar(min = 0, max = 5)
            val cap by constraint { (x - x + 5) le 1 }
        }
        assertFails { S().compile() }
    }

    @Test
    fun `large-coefficient scale domain overflow should be a clean error`() {
        // 1_000_000 * [0, 100_000] = [0, 1e11] is past Int; abs() forces the domain computation.
        class S : VariableSchema() {
            val x by intVar(min = 0, max = 100_000)
            val c by constraint { (1_000_000 * x).abs() le 5 }
        }
        assertFailsWith<IllegalArgumentException> { S().compile() }
    }

    @Test
    fun `large-literal affine sum overflow should be a clean error`() {
        // The running constant 2e9 + 2e9 = 4e9 overflows a 32-bit accumulator.
        class S : VariableSchema() {
            val x by intVar(min = 0, max = 10)
            val c by constraint { (x + 2_000_000_000 + 2_000_000_000) le 0 }
        }
        assertFailsWith<IllegalArgumentException> { S().compile() }
    }

    @Test
    fun `nested scale coefficient fold overflow should be a clean error`() {
        // 100_000 * 100_000 = 1e10 overflows Int.
        class S : VariableSchema() {
            val x by intVar(min = 0, max = 10)
            val c by constraint { (100_000 * (100_000 * x)) le 0 }
        }
        assertFailsWith<IllegalArgumentException> { S().compile() }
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
    fun `top level comparisons should preserve wide adjusted bounds without wrapping`() {
        class Valid : VariableSchema() {
            val x by intVar(0, 0)
            val y by intVar(0, 0)
            val unit by constraint { (x + Int.MIN_VALUE) le 0 }
            val multi by constraint { (x + y + Int.MIN_VALUE) le 0 }
            val constant by constraint { (x - x + Int.MIN_VALUE) le 0 }
        }

        class Negated : VariableSchema() {
            val x by intVar(0, 0)
            val strict by constraint { ((-1 * x) + Int.MAX_VALUE) lt 0 }
        }

        val validResult = BacktrackSolver(Valid().compile().problem.bake()).solve(BacktrackParams(randomSeed = 0))
        val negatedResult = BacktrackSolver(Negated().compile().problem.bake()).solve(BacktrackParams(randomSeed = 0))

        assertIs<SolveResult.Sat>(validResult)
        assertIs<SolveResult.Unsat>(negatedResult)
    }

    @Test
    fun `reified comparisons should preserve wide adjusted bounds without wrapping`() {
        class Reified : VariableSchema() {
            val x by intVar(0, 0)
            val y by intVar(0, 0)
            val unit by boolVar()
            val multi by boolVar()
            val constant by boolVar()
            val negated by boolVar()
            val c1 by constraint { unit iff ((x + Int.MIN_VALUE) le 0) }
            val c2 by constraint { multi iff ((x + y + Int.MIN_VALUE) le 0) }
            val c3 by constraint { constant iff ((x - x + Int.MIN_VALUE) le 0) }
            val c4 by constraint { negated iff (((-1 * x) + Int.MAX_VALUE) lt 0) }
        }

        val compiled = Reified().compile()
        val sample = assertIs<SolveResult.Sat>(
            BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0)),
        ).assignment

        assertTrue(sample.boolValue(compiled.boolVarIdByName.getValue("unit")))
        assertTrue(sample.boolValue(compiled.boolVarIdByName.getValue("multi")))
        assertTrue(sample.boolValue(compiled.boolVarIdByName.getValue("constant")))
        assertFalse(sample.boolValue(compiled.boolVarIdByName.getValue("negated")))
    }
}
