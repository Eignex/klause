package com.eignex.klause.formats.mps

import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.linearRows
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MpsCompilerExactTest {
    private val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())

    @Test
    fun `decimal cancellation should admit the original source witness`() {
        val source = Mps.parse(
            "ROWS\n N COST\n E ROW\nCOLUMNS\n X ROW 0.1\n X ROW 0.2\n" +
                " Y ROW -0.3\nRHS\n R ROW 0\nBOUNDS\n FR B X\n FR B Y\nENDATA",
            exact,
        )
        val compiled = source.toProblem()

        val witness = source.acceptedWitness(listOf(BigFraction.ONE, BigFraction.ONE))

        assertEquals(listOf(BigFraction.ONE, BigFraction.ONE), witness.values)
        assertTrue(compiled.sourceExact)
        assertTrue(
            compiled.model.factors.all { factor ->
                factor.linearRows.all { row -> row.constants is IntegralConstants }
            },
        )
    }

    @Test
    fun `exact source checking should reject a tolerance only witness`() {
        val text = "ROWS\n N COST\n E ROW\nCOLUMNS\n X ROW 0.1\nRHS\n R ROW 0.3\n" +
            "BOUNDS\n LO B X 0.1\nENDATA"
        val source = Mps.parse(text)
        val value = BigFraction.of(bigIntOf(30000001), bigIntOf(10000000))
        val tolerance = assertNotNull(source.toLinearSourceProblem())
        val exactSource = assertNotNull(Mps.parse(text, exact).toLinearSourceProblem())

        assertTrue(source.toProblem().sourceExact)
        assertFalse(assertNotNull(tolerance.checkMpsWitness(listOf(value))).exact)
        assertNull(exactSource.checkMpsWitness(listOf(value)))
    }

    @Test
    fun `decimal real bounds should remain exact source rows`() {
        val source = Mps.parse(
            "ROWS\n N COST\nCOLUMNS\n X COST 0\nBOUNDS\n LO B X 0.1\n UP B X 0.2\nENDATA",
            exact,
        )
        val compiled = source.toProblem()
        val linear = assertNotNull(source.toLinearSourceProblem())
        val tenth = BigFraction.of(BIG_ONE, bigIntOf(10))

        assertNotNull(linear.checkMpsWitness(listOf(tenth)))

        assertEquals(Double.NEGATIVE_INFINITY, compiled.model.realLower[0])
        assertEquals(Double.POSITIVE_INFINITY, compiled.model.realUpper[0])
        assertNull(linear.checkMpsWitness(listOf(tenth - BigFraction.of(BIG_ONE, bigIntOf(100000000)))))
    }

    @Test
    fun `wide integral bounds should retain original source values`() {
        val source = Mps.parse(
            "ROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 0\n" +
                " M1 'MARKER' 'INTEND'\nBOUNDS\n LO B X 9223372036854775809\nENDATA",
            exact,
        )
        val compiled = source.toProblem()
        val linear = assertNotNull(source.toLinearSourceProblem())
        val value = BigFraction.ofInteger(parseBigInt("9223372036854775809"))

        assertNotNull(linear.checkMpsWitness(listOf(value)))

        assertTrue(compiled.model.intBounds.isOpenLower(0))
        assertNull(linear.checkMpsWitness(listOf(value - BigFraction.ONE)))
    }

    @Test
    fun `decimal real objective should retain scaled units and constant without coupling rows`() {
        val source = Mps.parse(
            "ROWS\n N COST\nCOLUMNS\n X COST 0.1\n Y COST 0.2\n" +
                "RHS\n R COST -0.3\nBOUNDS\n FR B X\n FR B Y\nENDATA",
            exact,
        )
        val compiled = source.toProblem()
        val values = listOf(BigFraction.ONE, BigFraction.ofLong(2))

        val witness = source.acceptedWitness(values)

        val objective = assertNotNull(witness.objective)
        assertEquals(BigFraction.of(bigIntOf(8), bigIntOf(10)), objective)
        assertEquals(0, compiled.model.factors.size)
        assertEquals(10L, compiled.objectiveScale)
        val retained = assertNotNull(compiled.objective)
        assertEquals(listOf(1.0, 2.0), retained.realCoefficients.toList())
        assertEquals(3L, retained.constant)
        val workingValue = BigFraction.ofLong(retained.constant) +
            retained.realCoefficients.indices.fold(BigFraction.ZERO) { sum, id ->
                sum + checkNotNull(BigFraction.ofDouble(retained.realCoefficients[id])) * values[id]
            }
        assertEquals(objective, workingValue * BigFraction.ofLong(compiled.objectiveScale).reciprocal())
    }

    @Test
    fun `retained integer objectives should map back to the original decimal value`() {
        for ((coefficient, denominator) in listOf("0.5" to 2L, "0.2" to 5L)) {
            val source = Mps.parse(
                "ROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST $coefficient\n" +
                    " M1 'MARKER' 'INTEND'\nBOUNDS\n FX B I 1\nENDATA",
                exact,
            )
            val compiled = source.toProblem()

            val witness = source.acceptedWitness(listOf(BigFraction.ONE))
            val retained = checkNotNull(compiled.objective)
            val workingValue = BigFraction.ofLong(retained.intCoefficients.single() + retained.constant)
            val originalValue = workingValue * BigFraction.ofLong(compiled.objectiveScale).reciprocal()

            assertEquals(BigFraction.ofLong(denominator).reciprocal(), witness.objective)
            assertEquals(witness.objective, originalValue)
        }
    }

    @Test
    fun `exact source capture should survive mutations of parser arrays`() {
        val source = Mps.parse("ROWS\n N COST\n E ROW\nCOLUMNS\n X ROW 0.1\nRHS\n R ROW 0.3\nENDATA", exact)
        val linear = assertNotNull(source.toLinearSourceProblem())
        source.constraints.single().coeffs[0] = 1.0

        val witness = assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(3))))

        assertEquals(listOf(BigFraction.ofLong(3)), witness.values)
    }

    @Test
    fun `shared decimal denominators should admit an ordinary dense source row`() {
        val text = "ROWS\n E R\nCOLUMNS\n" +
            (0 until 100).joinToString("\n") { " X$it R 0.0000000000000000001" } +
            "\nRHS\n RHS R 0.00000000000000001\nENDATA"
        val source = Mps.parse(text, exact)
        val compiled = source.toProblem()

        val result = satisfy(compiled, TheoryParams(openWorkLimit = 10000))

        val sat = assertIs<OpenTheoryResult.Sat>(result)
        assertNotNull(assertNotNull(source.toLinearSourceProblem()).checkMpsWitness(
            compiled.columns.map { column -> fraction(sat.assignment.realValue(column.id)) },
        ))
    }

    @Test
    fun `complete strategies should refute an original decimal integrality conflict`() {
        for (engine in listOf(FiniteEngine.BACKTRACK, FiniteEngine.FIXED, FiniteEngine.MIXED)) {
            val source = Mps.parse(fractionalInteger, exact).toProblem()

            val result = satisfy(source, TheoryParams(openWorkLimit = 1000, maxFlips = 4), engine)

            assertIs<OpenTheoryResult.Unsat>(result)
        }
    }

    @Test
    fun `heuristic strategies should not refute the original decimal source`() {
        for (engine in listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS)) {
            val source = Mps.parse(fractionalInteger, exact).toProblem()

            val result = satisfy(source, TheoryParams(openWorkLimit = 1000, maxFlips = 2), engine)

            val unknown = assertIs<OpenTheoryResult.Unknown>(result)
            assertTrue(unknown.stats.ls.moves.sum > 0)
        }
    }

    @Test
    fun `exact arithmetic strategies should publish original decimal mixed witnesses`() {
        for (engine in FiniteEngine.entries) {
            val parsed = Mps.parse(
                "ROWS\n E R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R 0.1\n" +
                    " M1 'MARKER' 'INTEND'\n X R 0.2\nRHS\n RHS R 0.3\n" +
                    "BOUNDS\n FR B I\n FR B X\nENDATA",
                exact,
            )
            val source = parsed.toProblem()

            val result = satisfy(source, TheoryParams(openWorkLimit = 10000, maxFlips = 8), engine)

            val sat = assertIs<OpenTheoryResult.Sat>(result)
            val values = source.columns.map { column ->
                fraction(if (column.real) sat.assignment.realValue(column.id) else sat.assignment.intValue(column.id))
            }
            assertNotNull(assertNotNull(parsed.toLinearSourceProblem()).checkMpsWitness(values), "$engine")
        }
    }

    @Test
    fun `cancelled exact source searches should publish no terminal proof`() {
        for (engine in FiniteEngine.entries) {
            val source = Mps.parse("ROWS\n E R\nCOLUMNS\n X R 0.1\nRHS\n RHS R 0.3\nENDATA", exact)
                .toProblem()

            val result = satisfy(source, TheoryParams(cancellation = ExecutionControl { true }), engine)

            val unknown = assertIs<OpenTheoryResult.Unknown>(result)
            assertEquals(TerminationReason.Cancelled, unknown.reason)
        }
    }

    @Test
    fun `integral objectives should retain exact source recession checks`() {
        val parsed = Mps.parse(
            "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST -1 R -0.1\n" +
                " M1 'MARKER' 'INTEND'\n X R 1\nBOUNDS\n LI B I 0\nENDATA",
            exact,
        )
        val source = parsed.toProblem()

        val result = optimize(source)

        val unbounded = assertIs<OpenTheoryOptimum.Unbounded>(result)
        val values = source.columns.map { column ->
            fraction(if (column.real) unbounded.witness.realValue(column.id) else unbounded.witness.intValue(column.id))
        }
        assertEquals(
            parsed.acceptedWitness(values).objective,
            unbounded.value,
        )
    }

    @Test
    fun `a declared constant source objective should retain its optimum`() {
        val parsed = Mps.parse(
            "ROWS\n N COST\n E R\nCOLUMNS\n X R 0.1\nRHS\n RHS R 0.3 COST 3\nENDATA",
            exact,
        )
        val source = parsed.toProblem()

        val result = optimize(source)

        val optimal = assertIs<OpenTheoryOptimum.Optimal>(result)
        assertEquals(
            parsed.acceptedWitness(listOf(BigFraction.ofLong(3))).objective,
            optimal.value,
        )
    }

    // One integer column whose only row holds at one and a half.
    private val fractionalInteger = "ROWS\n E R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R 0.1\n" +
        " M1 'MARKER' 'INTEND'\nRHS\n RHS R 0.15\nBOUNDS\n FR B I\nENDATA"

    private fun satisfy(
        source: MpsCompiled,
        params: TheoryParams,
        engine: FiniteEngine = FiniteEngine.FIXED,
    ): OpenTheoryResult = assertIs<OpenTheoryExecution.Satisfy>(
        OpenTheoryPipeline.execute(OpenTheoryRequest(source.model), params, engine),
    ).result

    private fun optimize(source: MpsCompiled): OpenTheoryOptimum = assertIs<OpenTheoryExecution.Optimize>(
        OpenTheoryPipeline.execute(
            OpenTheoryRequest(source.model, source.objective?.toLinearObjective()),
            TheoryParams(openWorkLimit = 10000),
        ),
    ).result

    private fun fraction(text: String): BigFraction {
        val parts = text.split('/')
        return BigFraction.of(parseBigInt(parts[0]), parts.getOrNull(1)?.let(::parseBigInt) ?: BIG_ONE)
    }
}
