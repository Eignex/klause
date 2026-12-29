package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.BoolSpec
import com.eignex.klause.model.ConstraintRole
import com.eignex.klause.model.ContinuousRealEquality
import com.eignex.klause.model.ContinuousRealExpr
import com.eignex.klause.model.FloatSpec
import com.eignex.klause.model.Iff
import com.eignex.klause.model.IntAbs
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.propagation.bake
import com.eignex.klause.schema.eq
import com.eignex.klause.schema.plus
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.source
import com.eignex.skema.SchemaDef
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CompilerSharingTest {
    @Test
    fun `each shared equivalence should need only one gate`() {
        var term: BoolExpr = BoolRef("b")
        val depth = 8
        repeat(depth) { term = Iff(term, term) }
        val source = SchemaDef<SchemaEntry>(
            mapOf("b" to BoolSpec, "out" to BoolSpec, "rule" to NamedConstraint(Iff(BoolRef("out"), term))),
        ).compile().problem

        assertTrue(source.numBoolVars <= 2 + depth)
        val samples = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
        assertEquals(setOf(false to true, true to true), samples.map { it.boolValue(0) to it.boolValue(1) }.toSet())
    }

    @Test
    fun `a required use should share the implied definition and retain its multiplicity`() {
        val magnitude = IntAbs(IntRef("x"))
        val source = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(-2, 2),
                "hint" to NamedConstraint(magnitude eq 1, ConstraintRole.IMPLIED),
                "rule" to NamedConstraint((magnitude + magnitude) eq 2),
            ),
        ).compile().problem

        val definition = source.factors.indices.single { source.factors[it] is Abs }
        assertTrue(source.impliedFactorMask?.get(definition) != true)
        val samples = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
        assertEquals(setOf(-1L, 1L), samples.map { it.intValue(0) }.toSet())
    }

    @Test
    fun `continuous products should share common operands across constraints`() {
        val x = ContinuousRealExpr.Affine(mapOf("x" to 1.0))
        val square = ContinuousRealExpr.Multiply(x, x)
        fun compileWith(second: ContinuousRealExpr) = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to FloatSpec(2.0, 2.0),
                "y" to FloatSpec(0.0, 20.0),
                "z" to FloatSpec(0.0, 20.0),
                "cube" to NamedConstraint(
                    ContinuousRealEquality(
                        ContinuousRealExpr.Multiply(square, x), ContinuousRealExpr.Affine(mapOf("y" to 1.0)),
                    ),
                ),
                "fourth" to NamedConstraint(
                    ContinuousRealEquality(
                        ContinuousRealExpr.Multiply(second, second), ContinuousRealExpr.Affine(mapOf("z" to 1.0)),
                    ),
                ),
            ),
        ).compile().problem

        val shared = compileWith(square)
        val separate = compileWith(ContinuousRealExpr.Multiply(x, x))
        assertTrue(shared.factors.count { it is Product } < separate.factors.count { it is Product })
        for (problem in listOf(shared, separate)) {
            val result = BacktrackSolver.source(problem).solve(BacktrackParams(randomSeed = 0L))
            val witness = assertIs<OpenTheoryResult.Sat>(result).assignment
            assertEquals(8.0, witness.realValue(1).toDouble())
            assertEquals(16.0, witness.realValue(2).toDouble())
        }
    }
}
