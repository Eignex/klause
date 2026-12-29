package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.card
import com.eignex.klause.schema.eq
import com.eignex.klause.schema.gt
import com.eignex.klause.schema.iff
import com.eignex.klause.schema.inSet
import com.eignex.klause.schema.intersect
import com.eignex.klause.schema.lt
import com.eignex.klause.schema.ne
import com.eignex.klause.schema.plus
import com.eignex.klause.schema.setOfInts
import com.eignex.klause.schema.union
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CompilerSetLoweringExpressionsTest {
    @Test
    fun `disjoint unions count the declared indicators without prefix definitions`() {
        class S : VariableSchema() {
            val a by setVar(1..1)
            val b by setVar(2..2)
            val c by setVar(3..3)
            val d by setVar(4..4)
            val pair by constraint { card(a union b union c union d) eq 2 }
        }

        val problem = S().compile().problem

        assertEquals(4, problem.numBoolVars)
        assertEquals(6, BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).count())
    }

    @Test
    fun `nominal intersection defines only labels common to all operands`() {
        class S : VariableSchema() {
            val a by multiple("red", "blue")
            val b by multiple("blue", "red")
            val c by multiple("green", "blue")
            val common by constraint { "blue" inSet (a intersect b intersect c) }
        }
        val schema = S()
        val compiled = schema.compile()

        val samples = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()

        assertEquals(7, compiled.problem.numBoolVars)
        assertEquals(8, samples.size)
        for (sample in samples) {
            for (set in listOf(schema.a, schema.b, schema.c)) assertTrue("blue" in compiled.decode(set, sample))
        }
    }

    @Test
    fun `shared union defines each overlapping label once across uses`() {
        class S : VariableSchema() {
            val a by multiple("red", "blue")
            val b by multiple("blue", "green")
            val both = a union b
            val blue by constraint { "blue" inSet (both union both) }
            val two by constraint { card(both) eq 2 }
        }

        val problem = S().compile().problem

        assertEquals(5, problem.numBoolVars)
        assertEquals(6, BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).count())
    }

    @Test
    fun `constant count uses one cardinality over the membership literals`() {
        class S : VariableSchema() {
            val s by setVar(1..8)
            val four by constraint { card(s) eq 4 }
        }

        val problem = S().compile().problem

        val count = assertIs<Cardinality>(problem.factors.single())
        assertEquals(4 to 4, count.min to count.max)
        assertEquals(8, count.literals.size)
        assertEquals(0, problem.numIntVars)
    }

    @Test
    fun `reified count disequality complements equality in both directions`() {
        class S : VariableSchema() {
            val s by setVar(1..2)
            val b by boolVar()
            val different by constraint { b iff (1 ne card(s)) }
        }
        val schema = S()
        val compiled = schema.compile()

        val samples = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()

        assertTrue(compiled.problem.factors.any { it is ReifiedCardinality })
        assertEquals(4, samples.size)
        for (sample in samples) {
            val different = compiled.decode(schema.s, sample).size != 1
            assertEquals(different, sample.boolValue(compiled.boolVarIdByName.getValue("b")))
        }
    }

    @Test
    fun `a variable count needs only the declared integer and a mixed row`() {
        class S : VariableSchema() {
            val s by setVar(1..2)
            val x by intVar(0, 2)
            val count by constraint { card(s) eq x }
        }
        val schema = S()
        val compiled = schema.compile()

        val samples = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()

        assertIs<Linear>(compiled.problem.factors.single())
        assertEquals(1, compiled.problem.numIntVars)
        assertEquals(4, samples.size)
        for (sample in samples) {
            assertEquals(compiled.decode(schema.s, sample).size.toLong(), sample.intValue(0))
        }
    }

    @Test
    fun `reversed strict affine count preserves both truth values without channels`() {
        class S : VariableSchema() {
            val s by setVar(1..2)
            val x by intVar(0, 1)
            val b by boolVar()
            val smaller by constraint { b iff (x + 1 lt card(s)) }
        }
        val schema = S()
        val compiled = schema.compile()

        val samples = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()

        assertEquals(1, compiled.problem.numIntVars)
        assertEquals(8, samples.size)
        for (sample in samples) {
            val smaller = sample.intValue(0) + 1 < compiled.decode(schema.s, sample).size
            assertEquals(smaller, sample.boolValue(compiled.boolVarIdByName.getValue("b")))
        }
    }

    @Test
    fun `cardinalities on both sides cancel shared membership`() {
        class S : VariableSchema() {
            val a by setVar(1..1)
            val b by setVar(2..2)
            val more by constraint { card(a union b) ne card(a) }
        }

        val problem = S().compile().problem

        assertEquals(0, problem.numIntVars)
        assertEquals(2, BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).count())
    }

    @Test
    fun `an empty count cannot differ from zero`() {
        class S : VariableSchema() {
            val impossible by constraint { card(setOfInts()) ne 0 }
        }

        val problem = S().compile().problem

        assertEquals(0, problem.numIntVars)
        assertIs<SolveResult.Unsat>(BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `strict count bounds beyond integer endpoints are impossible`() {
        class S(high: Boolean) : VariableSchema() {
            val s by setVar(1..1)
            val impossible by constraint { if (high) card(s) gt Int.MAX_VALUE else card(s) lt Int.MIN_VALUE }
        }

        for (high in listOf(false, true)) {
            val problem = S(high).compile().problem

            assertEquals(0, problem.numIntVars)
            assertIs<SolveResult.Unsat>(BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L)))
        }
    }
}
