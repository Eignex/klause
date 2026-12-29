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
import com.eignex.skema.SchemaDef
import kotlin.test.Test
import kotlin.test.assertEquals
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
        val source = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to FloatSpec(),
                "cube" to NamedConstraint(ContinuousRealEquality(ContinuousRealExpr.Multiply(square, x), x)),
                "fourth" to NamedConstraint(ContinuousRealEquality(ContinuousRealExpr.Multiply(square, square), x)),
            ),
        ).compile().problem

        assertEquals(3, source.factors.filterIsInstance<Product>().size)
    }
}
