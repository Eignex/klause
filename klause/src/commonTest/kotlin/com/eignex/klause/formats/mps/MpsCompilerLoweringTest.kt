package com.eignex.klause.formats.mps

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.linearRows
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MpsCompilerLoweringTest {
    private fun lower(vars: List<MpsVar>, row: MpsConstraint): LinearRow {
        val compiled = MpsModel(
            "m",
            ObjectiveSense.MINIMIZE,
            MpsObjective("", IntArray(0), DoubleArray(0), 0.0),
            vars,
            listOf(row),
        ).toProblem()
        return compiled.model.factors.flatMap { it.linearRows }.single { it.size == row.indices.size }
    }

    private fun boundsOf(v: MpsVar): Pair<Long, Long> {
        val compiled = MpsModel(
            "m",
            ObjectiveSense.MINIMIZE,
            MpsObjective("", IntArray(0), DoubleArray(0), 0.0),
            listOf(v),
            emptyList(),
        ).toProblem()
        return compiled.model.intBounds.lower(0) to compiled.model.intBounds.upper(0)
    }

    private val twoFinite = listOf(
        MpsVar("x", integer = true, lower = 0.0, upper = 10.0),
        MpsVar("y", integer = true, lower = 0.0, upper = 10.0),
    )

    @Test
    fun `a ranged source row should share one factor across both sides`() {
        val model = MpsModel(
            "m",
            ObjectiveSense.MINIMIZE,
            MpsObjective("", IntArray(0), DoubleArray(0), 0.0),
            twoFinite,
            listOf(MpsConstraint("range", intArrayOf(0, 1), doubleArrayOf(0.5, 0.25), 0.75, 1.5)),
        )
        val compiled = model.toProblem()

        val factor = compiled.model.factors.single { it.linearRows.any { side -> side.size == 2 } }
        assertEquals(
            mapOf(LinearOp.GE to "3", LinearOp.LE to "6"),
            factor.linearRows.associate { it.relation to (it.constants as IntegralConstants).exactBound.toString() },
        )
    }

    @Test
    fun `a fractional row should lower onto the least common denominator of its decimals`() {
        val row = lower(twoFinite, MpsConstraint("c", intArrayOf(0, 1), doubleArrayOf(0.5, 0.125), null, 1.0))

        val constants = row.constants as IntegralConstants
        assertEquals(listOf("4", "1"), (0 until row.size).map { constants.exactCoeff(it).toString() })
        assertEquals("8", constants.exactBound.toString())
    }

    @Test
    fun `a row touching a continuous column should lower onto the denominator of its decimals`() {
        val compiled = Mps.parse(
            "ROWS\n E C\nCOLUMNS\n X C 0.9\n M0 'MARKER' 'INTORG'\n Y C 1\n" +
                " M1 'MARKER' 'INTEND'\nRHS\n R C 54\nBOUNDS\n UP B X 100\n UI B Y 10\nENDATA",
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        ).toProblem()
        val row = compiled.model.factors.flatMap { it.linearRows }.single { it.size == 2 }

        val constants = row.constants as IntegralConstants
        assertEquals(mapOf(Term.ofRealVar(0) to "9", Term.ofIntVar(0) to "10"),
            (0 until row.size).associate { row.ref(it) to constants.exactCoeff(it).toString() })
        assertEquals("540", constants.exactBound.toString())
    }

    @Test
    fun `an integer row too wide for one scale should keep every term`() {
        val row = lower(
            twoFinite,
            MpsConstraint("c", intArrayOf(0, 1), doubleArrayOf(1e15, 0.25), null, 1e15),
        )

        val constants = row.constants as IntegralConstants
        assertEquals(listOf("4000000000000000", "1"),
            (0 until row.size).map { constants.exactCoeff(it).toString() })
        assertEquals("4000000000000000", constants.exactBound.toString())
    }

    @Test
    fun `an integer row with more decimals than a double carries should lower onto its exact decimals`() {
        val compiled = Mps.parse(
            "ROWS\n N COST\n L R\nCOLUMNS\n M1 'MARKER' 'INTORG'\n X R 1\n Y R 0.12345678901234567\n" +
                " M2 'MARKER' 'INTEND'\nRHS\n RHS R 1\nBOUNDS\n UP BND X 1\n UP BND Y 1\nENDATA",
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        ).toProblem()

        val row = compiled.model.factors.flatMap { it.linearRows }.single { it.size == 2 }
        val constants = row.constants as IntegralConstants
        val coefficients = (0 until row.size).map { constants.exactCoeff(it).toString() }
        assertEquals(listOf("100000000000000000", "12345678901234567"), coefficients)
        assertEquals("100000000000000000", constants.exactBound.toString())
        assertTrue(compiled.sourceExact, compiled.sourceDifference)
    }

    @Test
    fun `an integer row too wide for long coefficients should lower onto exact wide ones`() {
        val compiled = Mps.parse(
            "ROWS\n N COST\n L R\nCOLUMNS\n M1 'MARKER' 'INTORG'\n X R 1e18\n Y R 0.001\n M2 'MARKER' 'INTEND'\n" +
                "RHS\n RHS R 1e18\nBOUNDS\n UP BND X 1\n UP BND Y 1\nENDATA",
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        ).toProblem()

        val row = compiled.model.factors.flatMap { it.linearRows }.single { it.size == 2 }
        val constants = row.constants as IntegralConstants
        val coefficients = (0 until row.size).map { constants.exactCoeff(it).toString() }
        assertEquals(listOf("1000000000000000000000", "1"), coefficients)
        assertEquals("1000000000000000000000", constants.exactBound.toString())
        assertTrue(compiled.sourceExact, compiled.sourceDifference)
    }

    @Test
    fun `a fractional upper bound on an integer column should tighten to the last value it admits`() {
        assertEquals(2L, boundsOf(MpsVar("x", integer = true, lower = 0.0, upper = 2.7)).second)
    }

    @Test
    fun `a fractional lower bound on an integer column should tighten to the first value it admits`() {
        assertEquals(3L, boundsOf(MpsVar("x", integer = true, lower = 2.3, upper = 9.0)).first)
    }

    @Test
    fun `source rows should retain wide values with indistinguishable double projections`() {
        val text = "ROWS\n N COST\n E C1\nCOLUMNS\n M0 'MARKER' 'INTORG'\n" +
            " X COST 1 C1 9007199254740992\n Y COST 2 C1 9007199254740993\n M1 'MARKER' 'INTEND'\n" +
            "RHS\n RHS C1 9999999999999999999\nBOUNDS\n LO B X 1\n" +
            " UP B X 1.000000000000000055511151231257827021181583404541015625\n" +
            " UP B Y 9999999999999999999\nENDATA"
        val source = Mps.parse(text, SemanticOverrides(feasibilityTolerance = SourceTolerance()))

        val compiled = source.toProblem()

        val rows = compiled.model.factors.flatMap { it.linearRows }
        val row = rows.single { it.size == 2 }
        val constants = row.constants as IntegralConstants
        val coefficients = (0 until row.size).map {
            BigFraction.of(constants.exactCoeff(it), BIG_ONE)
        }
        assertEquals(listOf("9007199254740992", "9007199254740993"), coefficients.map { it.toString() })
        assertEquals(coefficients[0].toDouble(), coefficients[1].toDouble())
        assertEquals("9999999999999999999", constants.exactBound.toString())
        val bounds = assertNotNull(source.sourceNumbers()).variableBounds
        assertEquals(BigFraction.of(BIG_ONE, parseBigInt("18014398509481984")),
            checkNotNull(bounds[0].second).fraction - checkNotNull(bounds[0].first).fraction)
        assertEquals("9999999999999999999", bounds[1].second?.fraction.toString())
        assertTrue(compiled.model.intBounds.isOpenUpper(1))
        val wideUpper = rows.single {
            it.size == 1 && it.ref(0) == Term.ofIntVar(1) && it.relation == LinearOp.LE &&
                (it.constants as IntegralConstants).exactCoeff(0) == BIG_ONE
        }
        assertEquals("9999999999999999999", (wideUpper.constants as IntegralConstants).exactBound.toString())
    }

    @Test
    fun `exact MPS infinity classification should use source values`() {
        val source = Mps.parse(
            "ROWS\n L C1\nCOLUMNS\n X C1 1\n Y C1 0\nRHS\n RHS C1 99999999999999999999\n" +
                "BOUNDS\n UP B X 99999999999999999999\n UP B Y 100000000000000000000\nENDATA",
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        )
        val edge = BigFraction.of(parseBigInt("99999999999999999999"), BIG_ONE)
        val compiled = source.toProblem()
        val linear = assertNotNull(source.toLinearSourceProblem())

        assertNotNull(linear.checkMpsWitness(listOf(edge, edge + BigFraction.ofLong(2))))

        val upperRows = compiled.model.factors.flatMap { it.linearRows }
            .filter { it.relation == LinearOp.LE && (it.constants as IntegralConstants).exactBound == edge.num }
        assertEquals(2, upperRows.size)
        assertNull(linear.checkMpsWitness(listOf(edge + BigFraction.ONE, BigFraction.ZERO)))
    }

    @Test
    fun `programmatic signed zero should retain its bound and objective literals`() {
        val source = MpsModel(
            "binary",
            ObjectiveSense.MINIMIZE,
            MpsObjective("cost", intArrayOf(0), doubleArrayOf(1.0), -0.0),
            listOf(MpsVar("x", integer = false, lower = null, upper = -0.0)),
            emptyList(),
        )

        val compiled = source.toProblem()

        assertEquals((-0.0).toRawBits(),
            source.variables.single().upper?.toRawBits())
        assertEquals((-0.0).toRawBits(), source.objective.constant.toRawBits())
        assertEquals((-0.0).toRawBits(), compiled.model.realUpper[compiled.columns.single().id].toRawBits())
        val linear = assertNotNull(source.toLinearSourceProblem())
        assertEquals(BigFraction.ZERO, assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ZERO))).objective)
        assertNull(linear.checkMpsWitness(listOf(BigFraction.ONE)))
    }

    @Test
    fun `maximization should retain original coordinates and objective units`() {
        val source = Mps.parse(
            "OBJSENSE\n MAX\nROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 3\n" +
                " M1 'MARKER' 'INTEND'\nRHS\n RHS COST 7\nBOUNDS\n LO B X 2\n UP B X 8\nENDATA",
        )

        val compiled = source.toProblem()
        val witness = assertNotNull(assertNotNull(source.toLinearSourceProblem())
            .checkMpsWitness(listOf(BigFraction.ofLong(4))))

        assertTrue(compiled.maximize)
        assertEquals(2L, compiled.model.intBounds.lower(0))
        assertEquals(8L, compiled.model.intBounds.upper(0))
        val objective = assertNotNull(compiled.objective)
        assertEquals(3L, objective.intCoefficients.single())
        assertEquals(-7L, objective.constant)
        assertEquals(BigFraction.ofLong(5), witness.objective)
    }

    @Test
    fun `integral source rows bounds and objectives should remain in neutral IR`() {
        val source = Mps.parse(
            "ROWS\n N COST\n L C1\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 2 C1 1\n" +
                " M1 'MARKER' 'INTEND'\nRHS\n RHS C1 4\nBOUNDS\n UP B X 3\nENDATA",
        )

        val compiled = source.toProblem()

        val row = compiled.model.factors.flatMap { it.linearRows }.single {
            (it.constants as IntegralConstants).exactBound.toString() == "4"
        }
        val constants = row.constants as IntegralConstants
        assertEquals("1", constants.exactCoeff(0).toString())
        assertEquals("4", constants.exactBound.toString())
        assertEquals(3L, compiled.model.intBounds.upper(0))
        assertEquals(2L, assertNotNull(compiled.objective).intCoefficients.single())
        assertTrue(compiled.sourceExact)
    }

    @Test
    fun `parsed array edits should take current IEEE authority`() {
        val parsed = Mps.parse(
            "ROWS\n N COST\n L C1\nCOLUMNS\n X COST 3 C1 2\nRHS\n RHS C1 5\nENDATA",
        )
        parsed.objective.coeffs[0] = 7.0
        parsed.constraints[0].coeffs[0] = 9.0

        val edited = parsed.copy(name = "edited")
        val compiled = edited.toProblem()
        val linear = assertNotNull(edited.toLinearSourceProblem())

        val objective = assertNotNull(compiled.objective)
        val auxiliary = objective.realCoefficients.indices.single { objective.realCoefficients[it] != 0.0 }
        assertEquals(1.0, objective.realCoefficients[auxiliary])
        val rows = compiled.model.factors.flatMap { it.linearRows }
        val row = rows.single { it.relation == LinearOp.LE }
        val comparison = row.constants as RealConstants
        assertEquals(9.0, comparison.realCoefficients.at(0))
        assertEquals(5.0, comparison.bound)
        val definition = rows.single { it.relation == LinearOp.EQ }
        val constants = definition.constants as RealConstants
        assertEquals(mapOf(Term.ofRealVar(compiled.columns.single().id) to 7.0,
            Term.ofRealVar(auxiliary) to -1.0),
            (0 until definition.size).associate { definition.ref(it) to constants.realCoefficients.at(it) })
        assertEquals(0.0, constants.bound)
        assertEquals(BigFraction.ofLong(7) * BigFraction.ofLong(2).reciprocal(),
            assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(2).reciprocal()))).objective)
        assertNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(3).reciprocal() * BigFraction.ofLong(2))))
    }

    @Test
    fun `structural edits should not reuse positional parsed authority`() {
        val parsed = Mps.parse(
            "ROWS\n N COST\n L C1\n L C2\nCOLUMNS\n" +
                " X COST 9007199254740993 C1 1\n Y C2 1\n" +
                "RHS\n RHS C1 9007199254740993 C2 3\n" +
                "BOUNDS\n UP B X 9007199254740993\nENDATA",
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
        )
        parsed.objective.indices[0] = 1
        val source = parsed.copy(
            variables = parsed.variables.reversed(), constraints = parsed.constraints.reversed(),
        )

        val linear = assertNotNull(source.toLinearSourceProblem())

        val numbers = assertNotNull(source.sourceNumbers())
        assertEquals("9007199254740993", numbers.variableBounds[1].second?.fraction.toString())
        assertEquals(BigFraction.ofLong(3), numbers.constraintBounds[0].second?.fraction)
        assertEquals("9007199254740993", numbers.constraintBounds[1].second?.fraction.toString())
        assertEquals("9007199254740993",
            assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ZERO, BigFraction.ONE))).objective.toString())
    }

    @Test
    fun `programmatic infinite sides should retain open bound conventions`() {
        val source = MpsModel(
            "open",
            ObjectiveSense.MINIMIZE,
            MpsObjective("", IntArray(0), DoubleArray(0), 0.0),
            listOf(
                MpsVar("x", integer = false, lower = Double.NEGATIVE_INFINITY, upper = Double.POSITIVE_INFINITY),
                MpsVar("y", integer = false, lower = 2.0, upper = Double.POSITIVE_INFINITY),
            ),
            listOf(
                MpsConstraint("open-row", intArrayOf(0), doubleArrayOf(1.0),
                    Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY),
                MpsConstraint("upper-row", intArrayOf(1), doubleArrayOf(1.0), Double.NEGATIVE_INFINITY, 7.0),
            ),
        )

        val compiled = source.toProblem()

        assertEquals(Double.NEGATIVE_INFINITY, compiled.model.realLower[0])
        assertEquals(Double.POSITIVE_INFINITY, compiled.model.realUpper[0])
        assertEquals(2.0, compiled.model.realLower[1])
        assertEquals(Double.POSITIVE_INFINITY, compiled.model.realUpper[1])
        assertEquals(1, compiled.model.factors.size)
        val linear = assertNotNull(source.toLinearSourceProblem())
        assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(-100), BigFraction.ofLong(2))))
        assertNull(linear.checkMpsWitness(listOf(BigFraction.ZERO, BigFraction.ofLong(8))))
    }

    @Test
    fun `programmatic NaN inputs should be rejected`() {
        val objective = MpsObjective("", IntArray(0), DoubleArray(0), 0.0)
        val invalid = listOf(
            MpsModel(
                "bound",
                ObjectiveSense.MINIMIZE,
                objective,
                listOf(MpsVar("x", integer = false, lower = Double.NaN, upper = null)),
                emptyList(),
            ),
            MpsModel(
                "row",
                ObjectiveSense.MINIMIZE,
                objective,
                listOf(MpsVar("x", integer = false, lower = null, upper = null)),
                listOf(MpsConstraint("c", intArrayOf(0), doubleArrayOf(Double.NaN), null, 0.0)),
            ),
        )

        for (model in invalid) assertFailsWith<IllegalArgumentException> { model.toProblem() }
    }

    @Test
    fun `a ranged source indicator should guard both sides of one factor`() {
        val source = Mps.parse(
            "ROWS\n L C\nCOLUMNS\n M0 'MARKER' 'INTORG'\n B C 0\n X C 1\n M1 'MARKER' 'INTEND'\n" +
                "RHS\n RHS C 5\nRANGES\n RG C 2\nBOUNDS\n BV B B\n UP B X 7\nINDICATORS\n IF C B 1\nENDATA",
        )

        val compiled = source.toProblem()
        val guarded = compiled.model.factors.filterIsInstance<Linear>().single { it.isImplied && it.isRange }

        assertEquals(Lit.make(0, true), guarded.activatorLit)
        assertTrue(compiled.columns[0].bool)
        assertEquals(
            mapOf(LinearOp.GE to "3", LinearOp.LE to "5"),
            checkNotNull(guarded.guardedForm).rows.associate {
                it.relation to (it.constants as IntegralConstants).exactBound.toString()
            },
        )
    }

    @Test
    fun `conditional source rows should retain exact integer triggers`() {
        val source = Mps.parse(
            "ROWS\n L C0\n L C1\nCOLUMNS\n M0 'MARKER' 'INTORG'\n" +
                " B C0 0 C1 0\n X C0 1 C1 1\n M1 'MARKER' 'INTEND'\nRHS\n RHS C0 3 C1 3\n" +
                "BOUNDS\n UP B B 2\n UP B X 5\nINDICATORS\n IF C0 B 0\n IF C1 B 1\nENDATA",
        )

        val compiled = source.toProblem()

        val guarded = compiled.model.factors.filterIsInstance<Linear>().filter { it.isImplied }
        assertEquals(2, guarded.size)
        for (factor in guarded) {
            assertEquals(Term.ofIntVar(1), factor.ref(0))
            val constants = assertNotNull(factor.integralConstants)
            assertEquals("1", constants.exactCoeff(0).toString())
            assertEquals("3", constants.exactBound.toString())
            assertEquals(LinearOp.LE, factor.relation)
        }
        val linear = assertNotNull(source.toLinearSourceProblem())
        assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(2), BigFraction.ofLong(5))))
        for (trigger in listOf(0L, 1L)) {
            assertNull(linear.checkMpsWitness(listOf(BigFraction.ofLong(trigger), BigFraction.ofLong(4))))
        }
    }
}
