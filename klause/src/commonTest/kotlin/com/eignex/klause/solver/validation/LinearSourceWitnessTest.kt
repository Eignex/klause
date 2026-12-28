package com.eignex.klause.solver.validation

import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.sourceRow
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LinearSourceWitnessTest {
    @Test
    fun `absolute tolerance should use original rational row units`() {
        val third = BigFraction.ofLong(3).reciprocal()
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)),
            listOf(LinearSourceRow(sourceTerms(0 to 1L), lower = SemanticRational.of(BIG_ONE, bigIntOf(3)))),
            semantics = SourceSemantics(
                SourceFormat.MPS,
                feasibilityTolerance = SourceTolerance(absolute = SemanticRational.of(BIG_ONE, bigIntOf(1_000_000))),
            ).resolve(),
        )
        val value = third - BigFraction.ofLong(2_000_000).reciprocal()

        val result = checkLinearSourceWitness(source, listOf(value), ExecutionControl.Never)

        val witness = assertIs<LinearSourceCheck.Accepted>(result).witness
        assertEquals(listOf(value), witness.values)
        assertFalse(witness.exact)
        assertSame(source, witness.source)
    }

    private fun largeRow() = LinearSourceProblem(
        listOf(LinearSourceVariable("x", false)),
        listOf(sourceRow(0 to 30_000_000_000L, lower = 10_000_000_000L)),
        semantics = SourceSemantics(
            SourceFormat.MPS,
            feasibilityTolerance = SourceTolerance(absolute = SemanticRational.of(BIG_ONE, bigIntOf(10_000_000))),
        ).resolve(),
    )

    @Test
    fun `an accepted point should report its source unit violation`() {
        val third = checkNotNull(BigFraction.ofDouble(1.0 / 3.0))

        val result = checkLinearSourceWitness(largeRow(), listOf(third), ExecutionControl.Never)

        assertEquals(BigFraction.ofLong(10_000_000_000L) - BigFraction.ofLong(30_000_000_000L) * third,
            assertIs<LinearSourceCheck.Accepted>(result).witness.violation)
    }

    @Test
    fun `a point between crossed row sides should report the larger miss`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)),
            listOf(sourceRow(0 to 1L, lower = 5L, upper = 0L)),
            semantics = SourceSemantics(
                SourceFormat.MPS,
                feasibilityTolerance = SourceTolerance(absolute = SemanticRational.ofLong(10L)),
            ).resolve(),
        )

        val result = checkLinearSourceWitness(source, listOf(BigFraction.ofLong(3)), ExecutionControl.Never)

        assertEquals(BigFraction.ofLong(3), assertIs<LinearSourceCheck.Accepted>(result).witness.violation)
    }

    @Test
    fun `an accepted point should list the exponents of only the rows it misses beyond the absolute tolerance`() {
        val large = SemanticRational.ofLong(30_000_000_000L)
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)),
            listOf(
                LinearSourceRow(listOf(LinearSourceTerm(0, large)), lower = SemanticRational.ofLong(10_000_000_000L)),
                LinearSourceRow(listOf(LinearSourceTerm(0, large)), upper = SemanticRational.ofLong(20_000_000_000L)),
            ),
            semantics = largeRow().semantics,
        )
        val third = checkNotNull(BigFraction.ofDouble(1.0 / 3.0))

        val result = checkLinearSourceWitness(source, listOf(third), ExecutionControl.Never)

        assertEquals(mapOf(0 to -35), assertIs<LinearSourceCheck.Accepted>(result).witness.scaledRowExponents)
    }

    @Test
    fun `a violation beyond the absolute tolerance on the equilibrated row should be rejected`() {
        val short = BigFraction.ofLong(3).reciprocal() - BigFraction.ofLong(1_000_000L).reciprocal()

        val result = checkLinearSourceWitness(largeRow(), listOf(short), ExecutionControl.Never)

        assertIs<LinearSourceCheck.Rejected>(result)
    }

    @Test
    fun `a zeroed big M term should not widen a scaled row beyond declared tolerance`() {
        val bigM = SemanticRational.of(bigIntOf(-11704), bigIntOf(100))
        val source = LinearSourceProblem(
            listOf(
                LinearSourceVariable("I.001003", integer = true, SemanticRational.ZERO, SemanticRational.ONE),
                LinearSourceVariable("F.001003", integer = false, SemanticRational.ZERO, null),
            ),
            listOf(
                LinearSourceRow(
                    listOf(LinearSourceTerm(0, bigM), LinearSourceTerm(1, SemanticRational.ONE)),
                    upper = SemanticRational.ZERO,
                ),
            ),
            semantics = largeRow().semantics,
        )
        val overTol = checkNotNull(BigFraction.ofDouble(1.021410599634374e-7))
        val withinTol = checkNotNull(BigFraction.ofDouble(9.9e-8))
        val activeOverTol = checkNotNull(BigFraction.ofDouble(117.04 + 1.021410599634374e-7))

        for (checker in listOf(
            { pts: List<BigFraction> -> checkLinearSourceWitness(source, pts, ExecutionControl.Never) },
            { pts: List<BigFraction> -> checkNumericalSourceWitness(source, pts, ExecutionControl.Never) },
        )) {
            assertIs<LinearSourceCheck.Rejected>(checker(listOf(BigFraction.ZERO, overTol)))

            val ok = assertIs<LinearSourceCheck.Accepted>(checker(listOf(BigFraction.ZERO, withinTol))).witness
            assertEquals(emptyMap(), ok.scaledRowExponents)

            val active = assertIs<LinearSourceCheck.Accepted>(checker(listOf(BigFraction.ONE, activeOverTol))).witness
            assertEquals(mapOf(0 to -7), active.scaledRowExponents)
        }
    }

    @Test
    fun `a zeroed huge coefficient should not allow a large unscaled miss`() {
        val source = LinearSourceProblem(
            listOf(
                LinearSourceVariable("I", integer = true, SemanticRational.ZERO, SemanticRational.ONE),
                LinearSourceVariable("F", integer = false, SemanticRational.ZERO, null),
            ),
            listOf(
                LinearSourceRow(
                    listOf(
                        LinearSourceTerm(0, SemanticRational.ofLong(-30_000_000_000L)),
                        LinearSourceTerm(1, SemanticRational.ONE),
                    ),
                    upper = SemanticRational.ZERO,
                ),
            ),
            semantics = largeRow().semantics,
        )
        val tinyMiss = checkNotNull(BigFraction.ofDouble(5e-7))
        val hugeMiss = BigFraction.ofLong(3400L)

        for (miss in listOf(tinyMiss, hugeMiss)) {
            assertIs<LinearSourceCheck.Rejected>(
                checkLinearSourceWitness(source, listOf(BigFraction.ZERO, miss), ExecutionControl.Never),
            )
            assertIs<LinearSourceCheck.Rejected>(
                checkNumericalSourceWitness(source, listOf(BigFraction.ZERO, miss), ExecutionControl.Never),
            )
        }
    }

    @Test
    fun `relative tolerance should retain canceling original term magnitudes`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)),
            listOf(
                LinearSourceRow(
                    listOf(
                        LinearSourceTerm(0, SemanticRational.ONE),
                        LinearSourceTerm(0, SemanticRational.ofLong(-1)),
                    ),
                    lower = SemanticRational.ONE
                )
            ),
            semantics = SourceSemantics(
                SourceFormat.MPS,
                feasibilityTolerance = SourceTolerance(
                    relative = SemanticRational.of(BIG_ONE, bigIntOf(10)),
                )
            ).resolve(),
        )

        val result = checkLinearSourceWitness(source, listOf(BigFraction.ofLong(10)), ExecutionControl.Never)

        assertFalse(assertIs<LinearSourceCheck.Accepted>(result).witness.exact)
    }

    @Test
    fun `tolerance should not relax integer integrality`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("n", true)),
            emptyList(),
            semantics = SourceSemantics(
                SourceFormat.MPS,
                feasibilityTolerance = SourceTolerance(
                    absolute = SemanticRational.ONE,
                )
            ).resolve(),
        )

        val result = checkLinearSourceWitness(source, listOf(BigFraction.ofLong(2).reciprocal()),
            ExecutionControl.Never)

        assertIs<LinearSourceCheck.Rejected>(result)
    }

    @Test
    fun `inactive integer indicators should leave their row unconstrained`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("guard", true), LinearSourceVariable("x", false)),
            listOf(
                LinearSourceRow(
                    sourceTerms(1 to 1L),
                    lower = SemanticRational.ONE,
                    indicator = LinearSourceIndicator(0, true),
                )
            ),
        )

        val result = checkLinearSourceWitness(source, listOf(BigFraction.ZERO, BigFraction.ZERO),
            ExecutionControl.Never)

        assertTrue(assertIs<LinearSourceCheck.Accepted>(result).witness.exact)
    }

    @Test
    fun `maximization should retain exact source coefficient and constant units`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("n", true)),
            emptyList(),
            LinearSourceObjective(
                listOf(LinearSourceTerm(0, SemanticRational.of(BIG_ONE, bigIntOf(3)))),
                SemanticRational.of(BIG_ONE, bigIntOf(10)),
                ObjectiveSense.MAXIMIZE,
            ),
        )

        val result = checkLinearSourceWitness(source, listOf(BigFraction.ofLong(3)), ExecutionControl.Never)

        assertEquals(BigFraction.ofLong(11) * BigFraction.ofLong(10).reciprocal(),
            assertIs<LinearSourceCheck.Accepted>(result).witness.objective)
    }

    @Test
    fun `a stopped point check should decline without rejecting the source`() {
        val source = LinearSourceProblem(listOf(LinearSourceVariable("x", false)), emptyList())

        val result = checkLinearSourceWitness(source, listOf(BigFraction.ZERO), ExecutionControl { true })

        assertIs<LinearSourceCheck.Declined>(result)
    }

    @Test
    fun `unmetered point checks should observe cancellation within a bounded source batch`() {
        val terms = List(128) { LinearSourceTerm(0, SemanticRational.ONE) }
        val sources = listOf(
            LinearSourceProblem(List(128) { LinearSourceVariable("x$it", false) }, emptyList()),
            LinearSourceProblem(
                listOf(LinearSourceVariable("x", false)),
                listOf(LinearSourceRow(terms, lower = SemanticRational.ZERO)),
            ),
            LinearSourceProblem(
                listOf(LinearSourceVariable("x", false)), emptyList(), LinearSourceObjective(terms),
            ),
        )
        for (source in sources) {
            var charged = 0L
            val stop = ExecutionControl(Cancellation { charged > 0L }, WorkMeter { units -> charged += units })

            val result = checkLinearSourceWitness(source, List(source.variableValues.size) { BigFraction.ZERO }, stop)

            assertIs<LinearSourceCheck.Declined>(result)
            assertTrue(charged in 1L..64L)
        }
    }

    @Test
    fun `cancellation should precede rejecting a point from a short batch`() {
        val source = LinearSourceProblem(listOf(LinearSourceVariable("x", true)), emptyList())
        var cancelled = false
        val stop = ExecutionControl(Cancellation { cancelled }, WorkMeter { units -> cancelled = true })

        val result = checkLinearSourceWitness(source, listOf(BigFraction.ofLong(2).reciprocal()), stop)

        assertIs<LinearSourceCheck.Declined>(result)
    }

    @Test
    fun `unmetered point checks should reject a violation beyond the first batch`() {
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", false)),
            listOf(LinearSourceRow(
                List(128) { LinearSourceTerm(0, SemanticRational.ONE) }, lower = SemanticRational.ONE,
            )),
        )

        val result = checkLinearSourceWitness(source, listOf(BigFraction.ZERO), ExecutionControl.Never)

        assertIs<LinearSourceCheck.Rejected>(result)
    }
}
