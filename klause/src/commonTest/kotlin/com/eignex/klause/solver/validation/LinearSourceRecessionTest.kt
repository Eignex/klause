package com.eignex.klause.solver.validation

import com.eignex.klause.formats.lp.lpSemantics
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LinearSourceRecessionTest {
    @Test
    fun `a fixed complementarity coordinate should admit a ray crossing the body sign`() {
        val bound = SemanticRational.ofLong(2)
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false, bound, bound), LinearSourceVariable("y", false)),
            emptyList(), LinearSourceObjective(listOf(term(1, 1, 1))),
            lpSemantics.resolve(SemanticOverrides(feasibilityTolerance = SourceTolerance())), emptySet(),
            listOf(LinearSourceExtension.Complementarity(0, 1, bound, bound)),
        )
        val base = witness(source, BigFraction.ofLong(2), BigFraction.ONE)

        assertTrue(checkLinearSourceRecession(base, listOf(BigFraction.ZERO, BigFraction.MINUS_ONE),
            ExecutionControl.Never))
    }

    @Test
    fun `a decimal ray keeping every enforced row should prove recession`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L), sourceVariable("y", false, 0L)),
            listOf(LinearSourceRow(listOf(term(0, 1, 10), term(1, 1, 1)), lower = decimal(3, 10))),
            LinearSourceObjective(listOf(term(0, -1, 1))),
        )
        val base = witness(source, BigFraction.ZERO, fraction(3, 10))

        assertTrue(checkLinearSourceRecession(base, listOf(BigFraction.ONE, BigFraction.ZERO), ExecutionControl.Never))
    }

    @Test
    fun `a ray against a row that is slack at the base should prove no recession`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L)),
            listOf(LinearSourceRow(listOf(term(0, 1, 1)), upper = SemanticRational.ofLong(10))),
            LinearSourceObjective(listOf(term(0, -1, 1))),
        )
        val base = witness(source, BigFraction.ZERO)

        assertFalse(checkLinearSourceRecession(base, listOf(BigFraction.ONE), ExecutionControl.Never))
    }

    @Test
    fun `a ranged row should admit only a ray that keeps it level`() {
        val source = LinearSourceProblem(
            listOf("x", "y").map { sourceVariable(it, false, 0L) },
            listOf(LinearSourceRow(listOf(term(0, 1, 1), term(1, -1, 1)),
                SemanticRational.ZERO, SemanticRational.ofLong(5))),
            LinearSourceObjective(listOf(term(0, -1, 1))),
        )
        val base = witness(source, BigFraction.ZERO, BigFraction.ZERO)

        val level = checkLinearSourceRecession(base, listOf(BigFraction.ONE, BigFraction.ONE), ExecutionControl.Never)
        val rising = checkLinearSourceRecession(base, listOf(BigFraction.ONE, BigFraction.ZERO), ExecutionControl.Never)

        assertTrue(level)
        assertFalse(rising)
    }

    @Test
    fun `an integer column should move only by a whole step`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("n", true, 0L)), emptyList(), LinearSourceObjective(listOf(term(0, -1, 1))),
        )
        val base = witness(source, BigFraction.ZERO)

        val whole = checkLinearSourceRecession(base, listOf(BigFraction.ONE), ExecutionControl.Never)
        val fractional = checkLinearSourceRecession(base, listOf(fraction(1, 2)), ExecutionControl.Never)

        assertTrue(whole)
        assertFalse(fractional)
    }

    @Test
    fun `a ray moving an indicator guard should prove no recession`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L), LinearSourceVariable("b", true)),
            listOf(LinearSourceRow(listOf(term(0, 1, 1)), upper = SemanticRational.ofLong(10),
                indicator = LinearSourceIndicator(1, whenOne = true))),
            LinearSourceObjective(listOf(term(0, -1, 1))),
        )
        val base = witness(source, BigFraction.ZERO, BigFraction.ZERO)

        assertFalse(checkLinearSourceRecession(base, listOf(BigFraction.ONE, BigFraction.ONE), ExecutionControl.Never))
    }

    @Test
    fun `a ray moving a column towards its declared bound should prove no recession`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L, 5L)), emptyList(), LinearSourceObjective(listOf(term(0, -1, 1))),
        )
        val base = witness(source, BigFraction.ZERO)

        assertFalse(checkLinearSourceRecession(base, listOf(BigFraction.ONE), ExecutionControl.Never))
    }

    @Test
    fun `an indicator row should bind the ray only while its guard holds at the base`() {
        val source = LinearSourceProblem(
            listOf(
                sourceVariable("x", false, 0L),
                sourceVariable("b", true, 0L, 1L),
            ),
            listOf(LinearSourceRow(listOf(term(0, 1, 1)), upper = SemanticRational.ofLong(10),
                indicator = LinearSourceIndicator(1, whenOne = true))),
            LinearSourceObjective(listOf(term(0, -1, 1))),
        )
        val ray = listOf(BigFraction.ONE, BigFraction.ZERO)

        val guarded = checkLinearSourceRecession(witness(source, BigFraction.ZERO, BigFraction.ONE), ray,
            ExecutionControl.Never)
        val released = checkLinearSourceRecession(witness(source, BigFraction.ZERO, BigFraction.ZERO), ray,
            ExecutionControl.Never)

        assertFalse(guarded)
        assertTrue(released)
    }

    @Test
    fun `a maximized objective should prove recession along an increasing ray only`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)),
            emptyList(),
            LinearSourceObjective(listOf(term(0, 1, 10)), sense = ObjectiveSense.MAXIMIZE),
        )
        val base = witness(source, BigFraction.ZERO)

        val increasing = checkLinearSourceRecession(base, listOf(BigFraction.ONE), ExecutionControl.Never)
        val decreasing = checkLinearSourceRecession(base, listOf(BigFraction.MINUS_ONE), ExecutionControl.Never)

        assertTrue(increasing)
        assertFalse(decreasing)
    }

    @Test
    fun `a ray that leaves the objective unchanged should prove no recession`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false), LinearSourceVariable("y", false)),
            emptyList(),
            LinearSourceObjective(listOf(term(1, 1, 1))),
        )
        val base = witness(source, BigFraction.ZERO, BigFraction.ZERO)

        assertFalse(
            checkLinearSourceRecession(base, listOf(BigFraction.ONE, BigFraction.ZERO), ExecutionControl.Never),
        )
    }

    @Test
    fun `an extremum ray inside the relative band at infinity should prove recession`() {
        val semantics = lpSemantics.resolve(SemanticOverrides(
            feasibilityTolerance = SourceTolerance(relative = decimal(1, 3)),
        ))
        val source = LinearSourceProblem(
            listOf("r", "x").map { LinearSourceVariable(it, false) },
            emptyList(),
            LinearSourceObjective(listOf(term(0, 1, 1)), sense = ObjectiveSense.MAXIMIZE),
            semantics,
            binaryColumns = emptySet(),
            extensions = listOf(LinearSourceExtension.Extremum(0, listOf(LinearSourceExtension.Extremum.Operand(1)),
                constant = null, maximum = true)),
        )
        val base = witness(source, BigFraction.ZERO, BigFraction.ZERO)

        assertTrue(checkLinearSourceRecession(base, listOf(BigFraction.ofLong(2), BigFraction.ONE),
            ExecutionControl.Never))
    }

    @Test
    fun `a ray level only in binary64 should prove no recession when read exactly`() {
        val (base, ray) = binary64LevelRay()

        assertFalse(checkLinearSourceRecession(base, ray, ExecutionControl.Never))
    }

    @Test
    fun `a ray level only in binary64 should prove recession within rounding`() {
        val (base, ray) = binary64LevelRay()

        assertTrue(checkLinearSourceRecession(base, ray, ExecutionControl.Never, withinRounding = true))
    }

    @Test
    fun `a row slope beyond binary64 rounding should prove no recession within rounding`() {
        val source = LinearSourceProblem(
            listOf("x", "z").map { sourceVariable(it, false, 0L) },
            listOf(LinearSourceRow(listOf(term(0, 3, 10), term(1, -31, 100)), lower = SemanticRational.ZERO)),
            LinearSourceObjective(listOf(term(1, -1, 1))),
        )
        val base = witness(source, BigFraction.ZERO, BigFraction.ZERO)

        assertFalse(
            checkLinearSourceRecession(base, listOf(BigFraction.ONE, BigFraction.ONE), ExecutionControl.Never,
                withinRounding = true),
        )
    }

    @Test
    fun `a lifted quadratic source should accept a linear improving ray`() {
        val affine = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L), sourceVariable("y", false, -1L, 1L)),
            emptyList(),
            LinearSourceObjective(listOf(term(0, -1, 1))),
        )
        val linearized = LinearSourceProblem(
            listOf(
                sourceVariable("x", false, 0L),
                sourceVariable("y", false, -1L, 1L),
                LinearSourceVariable("yy", false),
            ),
            emptyList(),
            LinearSourceObjective(listOf(term(0, -1, 1), term(2, 1, 1))),
        )
        val quadratic = QuadraticSourceProblem(
            affine, linearized, listOf(QuadraticSourceDefinition.Product(1, 1, 2)),
        )
        val base = quadraticWitness(quadratic, BigFraction.ZERO, BigFraction.ZERO, BigFraction.ZERO)

        assertTrue(checkLinearSourceRecession(base, listOf(BigFraction.ONE, BigFraction.ZERO), ExecutionControl.Never))
    }

    @Test
    fun `a lifted quadratic source should accept a negative curvature improving ray`() {
        val affine = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L)),
            emptyList(),
            LinearSourceObjective(emptyList()),
        )
        val linearized = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L), LinearSourceVariable("xx", false)),
            emptyList(),
            LinearSourceObjective(listOf(term(1, -1, 1))),
        )
        val quadratic = QuadraticSourceProblem(
            affine, linearized, listOf(QuadraticSourceDefinition.Product(0, 0, 1)),
        )
        val base = quadraticWitness(quadratic, BigFraction.ZERO, BigFraction.ZERO)

        assertTrue(checkLinearSourceRecession(base, listOf(BigFraction.ONE), ExecutionControl.Never))
    }

    @Test
    fun `a lifted quadratic source should reject a ray blocked by a quadratic row`() {
        val affine = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L)),
            emptyList(),
            LinearSourceObjective(listOf(term(0, -1, 1))),
        )
        val linearized = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L), LinearSourceVariable("xx", false)),
            listOf(LinearSourceRow(listOf(term(1, 1, 1)), upper = SemanticRational.ofLong(4))),
            LinearSourceObjective(listOf(term(0, -1, 1))),
        )
        val quadratic = QuadraticSourceProblem(
            affine, linearized, listOf(QuadraticSourceDefinition.Product(0, 0, 1)),
        )
        val base = quadraticWitness(quadratic, BigFraction.ZERO, BigFraction.ZERO)

        assertFalse(checkLinearSourceRecession(base, listOf(BigFraction.ONE), ExecutionControl.Never))
    }

    @Test
    fun `a lifted quadratic source should reject a fractional step on an integer column`() {
        val affine = LinearSourceProblem(
            listOf(sourceVariable("n", true, 0L)),
            emptyList(),
            LinearSourceObjective(emptyList()),
        )
        val linearized = LinearSourceProblem(
            listOf(sourceVariable("n", true, 0L), LinearSourceVariable("nn", false)),
            emptyList(),
            LinearSourceObjective(listOf(term(1, -1, 1))),
        )
        val quadratic = QuadraticSourceProblem(
            affine, linearized, listOf(QuadraticSourceDefinition.Product(0, 0, 1)),
        )
        val base = quadraticWitness(quadratic, BigFraction.ZERO, BigFraction.ZERO)

        assertFalse(checkLinearSourceRecession(base, listOf(fraction(1, 2)), ExecutionControl.Never))
        assertTrue(checkLinearSourceRecession(base, listOf(BigFraction.ONE), ExecutionControl.Never))
    }

    @Test
    fun `a lifted quadratic source should confirm and reject rays numerically within rounding`() {
        val affine = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L), sourceVariable("y", false, 0L)),
            listOf(LinearSourceRow(listOf(term(0, 1, 1), term(1, -1, 1)),
                SemanticRational.ZERO, SemanticRational.ZERO)),
            LinearSourceObjective(emptyList()),
        )
        val linearized = LinearSourceProblem(
            listOf(
                sourceVariable("x", false, 0L),
                sourceVariable("y", false, 0L),
                LinearSourceVariable("xx", false),
            ),
            listOf(LinearSourceRow(listOf(term(0, 1, 1), term(1, -1, 1)),
                SemanticRational.ZERO, SemanticRational.ZERO)),
            LinearSourceObjective(listOf(term(2, -1, 1))),
        )
        val quadratic = QuadraticSourceProblem(
            affine, linearized, listOf(QuadraticSourceDefinition.Product(0, 0, 2)),
        )
        val base = quadraticWitness(quadratic, BigFraction.ZERO, BigFraction.ZERO, BigFraction.ZERO)

        assertTrue(
            checkLinearSourceRecession(
                base, listOf(BigFraction.ONE, BigFraction.ONE), ExecutionControl.Never, withinRounding = true,
            ),
        )
        assertFalse(
            checkLinearSourceRecession(
                base, listOf(BigFraction.ONE, BigFraction.ZERO), ExecutionControl.Never, withinRounding = true,
            ),
        )
    }

    @Test
    fun `a tiny positive quadratic row slope should be rejected numerically`() {
        val nearOne = SemanticRational.of(bigIntOf((1L shl 53) - 1L), bigIntOf(1L shl 53))
        val affine = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L), sourceVariable("y", false, 0L)),
            listOf(LinearSourceRow(listOf(term(0, 1, 1), term(1, -1, 1)),
                SemanticRational.ZERO, SemanticRational.ZERO)),
            LinearSourceObjective(emptyList()),
        )
        val linearized = LinearSourceProblem(
            listOf(
                sourceVariable("x", false, 0L),
                sourceVariable("y", false, 0L),
                LinearSourceVariable("xx", false),
                LinearSourceVariable("yy", false),
            ),
            listOf(
                LinearSourceRow(listOf(term(0, 1, 1), term(1, -1, 1)),
                    SemanticRational.ZERO, SemanticRational.ZERO),
                LinearSourceRow(
                    listOf(LinearSourceTerm(2, SemanticRational.ONE), LinearSourceTerm(3, SemanticRational.of(
                        -nearOne.numerator, nearOne.denominator,
                    ))),
                    upper = SemanticRational.ONE,
                ),
            ),
            LinearSourceObjective(listOf(term(2, -1, 1))),
        )
        val quadratic = QuadraticSourceProblem(
            affine, linearized,
            listOf(QuadraticSourceDefinition.Product(0, 0, 2), QuadraticSourceDefinition.Product(1, 1, 3)),
        )
        val base = quadraticWitness(quadratic, BigFraction.ZERO, BigFraction.ZERO, BigFraction.ZERO, BigFraction.ZERO)

        assertFalse(
            checkLinearSourceRecession(
                base, listOf(BigFraction.ONE, BigFraction.ONE), ExecutionControl.Never, withinRounding = true,
            ),
        )
    }

    private fun quadraticWitness(quadratic: QuadraticSourceProblem, vararg values: BigFraction): LinearSourceWitness =
        assertIs<LinearSourceCheck.Accepted>(
            checkLinearSourceWitness(quadratic.linearized, values.toList(), ExecutionControl.Never, quadratic),
        ).witness

    private fun binary64LevelRay(): Pair<LinearSourceWitness, List<BigFraction>> {
        val source = LinearSourceProblem(
            listOf("x", "y", "z").map { sourceVariable(it, false, 0L) },
            listOf(LinearSourceRow(listOf(term(0, 1, 10), term(1, 2, 10), term(2, -3, 10)),
                SemanticRational.ZERO, SemanticRational.ZERO)),
            LinearSourceObjective(listOf(term(2, -1, 1))),
        )
        val base = witness(source, BigFraction.ZERO, BigFraction.ZERO, BigFraction.ZERO)
        val projected = assertNotNull(BigFraction.ofDouble(0.3)) * assertNotNull(BigFraction.ofDouble(0.1)).reciprocal()
        return base to listOf(projected, BigFraction.ZERO, BigFraction.ONE)
    }

    private fun witness(source: LinearSourceProblem, vararg values: BigFraction): LinearSourceWitness =
        assertIs<LinearSourceCheck.Accepted>(
            checkLinearSourceWitness(source, values.toList(), ExecutionControl.Never),
        ).witness

    private fun term(column: Int, numerator: Long, denominator: Long): LinearSourceTerm =
        LinearSourceTerm(column, decimal(numerator, denominator))

    private fun decimal(numerator: Long, denominator: Long): SemanticRational =
        SemanticRational.of(bigIntOf(numerator), bigIntOf(denominator))

    private fun fraction(numerator: Long, denominator: Long): BigFraction =
        BigFraction.ofLong(numerator) * BigFraction.ofLong(denominator).reciprocal()
}
