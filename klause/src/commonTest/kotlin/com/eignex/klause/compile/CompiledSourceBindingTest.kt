package com.eignex.klause.compile

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.model.FloatLinearConstraint
import com.eignex.klause.model.FloatSpec
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.Not
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.propagation.bake
import com.eignex.klause.schema.FloatHandle
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.eq
import com.eignex.klause.schema.times
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.pipeline.bindOriginalSample
import com.eignex.klause.solver.pipeline.linear.toSample
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.pipelineRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.real.RationalPolynomial
import com.eignex.skema.SchemaDef
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame

class CompiledSourceBindingTest : RuntimeInitializedTest() {
    @Test
    fun `local source witnesses should retain optional values after private helper capture`() {
        for (pinAbsent in listOf(true, false)) {
            val schema = object : VariableSchema() {
                val x by optFloatVar(-1.0, 1.0)
                val y by floatVar(0.0, 1.0)
                init {
                    constraint(Not(x.present.toExpr()))
                    constraint((x.value * x.value) eq y)
                }
            }
            val compiled = schema.compile(semanticOverrides = SemanticOverrides(pinAbsentOptionalValues = pinAbsent))
            val helper = compiled.minimize(schema.x.value)

            val result = assertIs<OpenTheoryResult.Sat>(LocalSearchSolver.source(compiled).solve(
                LocalSearchParams(maxFlips = 1000, randomSeed = 17)))
            val point = assertNotNull(compiled.sourceBinding.bindOriginalSample(
                result.assignment.toSample(compiled.problem), ExecutionControl.Never))

            assertSame(compiled.sourceBinding.originalProblem, point.coordinateFrame)
            assertNull(compiled.decode(schema.x, point))
            val x = compiled.decode(schema.x.value, point)
            if (pinAbsent) assertEquals(0.0, x)
            assertEquals(x * x, compiled.decode(schema.y, point))
            assertEquals(QuadraticVariable.Real(assertNotNull(compiled.sourceRealId(schema.x.value))),
                compiled.sourceObjective(helper).terms.single().first)
        }
    }

    @Test
    fun `source solving should retain the exact real half value`() {
        val x = FloatHandle("x", 0.0, 1.0)
        val compiled = SchemaDef<SchemaEntry>(mapOf(
            "x" to FloatSpec(0.0, 1.0),
            "strict" to NamedConstraint(FloatLinearConstraint(doubleArrayOf(1.0), listOf("x"), IntCmpOp.GT, -1.0)),
            "square" to NamedConstraint((x * x) eq 0.25),
        )).compile()

        val result = assertIs<OpenTheoryResult.Sat>(BacktrackSolver.source(compiled)
            .solve(BacktrackParams(randomSeed = 0L)))

        val point = assertNotNull(result.assignment.algebraicRealValue(assertNotNull(compiled.sourceRealId(x)).index))
        assertEquals(0, AlgebraicArithmetic().signAt(RationalPolynomial.of(-1, 2), point))
    }

    @Test
    fun `decoding should accept source and unbound frames and reject foreign sources`() {
        val x = FloatHandle("x", -1.0, 1.0)
        val definition = SchemaDef<SchemaEntry>(mapOf(
            "x" to FloatSpec(-1.0, 1.0),
            "different" to NamedConstraint(FloatLinearConstraint(doubleArrayOf(1.0), listOf("x"), IntCmpOp.NE, 0.0)),
        ))
        val compiled = definition.compile()
        val other = definition.compile()
        val original = assertNotNull(compiled.sourceBinding.bindOriginalSample(
            Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.25),
                listOf(BigFraction.ofLong(4).reciprocal())), ExecutionControl.Never))
        val unbound = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0))
        val privatePoint = unbound.withCoordinateFrame(compiled.problem)

        assertEquals(0.25, compiled.decode(x, original))
        assertEquals(1.0, compiled.decode(x, privatePoint))
        assertEquals(1.0, compiled.decode(x, unbound))
        assertFailsWith<IllegalArgumentException> {
            compiled.decode(x, unbound.withCoordinateFrame(other.problem))
        }
    }

    @Test
    fun `a foreign compiled helper should reject before source execution`() {
        val x = FloatHandle("x", 0.0, 1.0)
        val definition = SchemaDef<SchemaEntry>(mapOf("x" to FloatSpec(0.0, 1.0)))
        val first = definition.compile()
        val second = definition.compile()
        val objective = first.minimize(x)

        for (strategy in listOf(BacktrackSolver.source(second),
            LocalSearchSolver.source(second), BacktrackSolver.source(second.sourceBinding.originalProblem),
            LocalSearchSolver.source(second.sourceBinding.originalProblem))) {
            assertFailsWith<IllegalArgumentException> { strategy.optimize(objective) }
            assertFailsWith<IllegalArgumentException> { strategy.optimizeOpen(objective) }
        }
    }

    @Test
    fun `continuous schema policy should retain optional source defaults without grid geometry`() {
        val schema = object : VariableSchema() {
            val x by optFloatVar(-1.0, 1.0)
            init {
                constraint(Not(x.present.toExpr()))
            }
        }
        val compiled = schema.compile(semanticOverrides = SemanticOverrides(floats = FloatSemantics.Continuous))

        val point = BacktrackSolver.withLp(compiled.problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L)).single()

        assertNull(compiled.decode(schema.x, point))
        assertEquals(0.0, compiled.decode(schema.x.value, point))
        assertEquals(0, compiled.problem.numIntVars)
    }

    @Test
    fun `a compiled real affine objective should retain the declared coordinate beside product auxiliaries`() {
        val x = FloatHandle("x", -1.0, 1.0)
        val y = FloatHandle("y", 0.0, 1.0)
        val source = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to FloatSpec(-1.0, 1.0),
                "y" to FloatSpec(0.0, 1.0),
                "square" to NamedConstraint((x * x) eq y),
            ),
        ).compile()
        val objective = source.minimize(y)

        val exact = objective.toQuadraticObjectiveSpec()
        val route = assertIs<SourceProblemRoute.Polynomial>(source.problem.pipelineRoute(objective))

        assertSame(objective, route.objective)
        assertSame(objective, route.preparedPlan.objective)
        assertEquals(QuadraticVariable.Real(assertNotNull(source.sourceRealId(y))), exact.terms.single().first)
    }
}
