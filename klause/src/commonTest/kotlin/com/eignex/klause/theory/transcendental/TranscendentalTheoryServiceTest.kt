package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.RationalInterval
import com.eignex.klause.util.RationalPolynomial
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull

class TranscendentalTheoryServiceTest {
    @Test
    fun `inverse exponential equation should publish an exact logarithmic coordinate`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, x)
        val source = TranscendentalProblem(
            atom(exp, PolynomialRelation.EQ, constant(2)),
            emptyMap(),
            mapOf("x" to 0),
            emptyMap(),
        )

        val result = TranscendentalTheoryService(source).check()

        val witness = assertIs<TranscendentalCheckResult.Witness>(result).value
        assertNull(witness.reals.single().algebraic)
    }

    @Test
    fun `a row over an irrational function result should not lose the witness`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val y = TranscendentalExpression.Variable(SourceRealId(1))
        val z = TranscendentalExpression.Variable(SourceRealId(2))
        val row = TranscendentalExpression.Sum(listOf(y, TranscendentalExpression.Product(listOf(constant(-1), z))))
        val formula = TranscendentalFormula.And(listOf(
            atom(x, PolynomialRelation.GE, constant(1)),
            atom(x, PolynomialRelation.LE, constant(2)),
            atom(TranscendentalExpression.Function(TranscendentalFunction.EXP, x), PolynomialRelation.EQ, y),
            atom(row, PolynomialRelation.EQ, constant(0)),
        ))
        val source = TranscendentalProblem(formula, emptyMap(), mapOf("x" to 0, "y" to 1, "z" to 2), emptyMap())

        val result = TranscendentalTheoryService(source).check()

        assertIs<TranscendentalCheckResult.Witness>(result)
    }

    @Test
    fun `exponential positivity should refute an unrestricted source`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, x)
        val source = TranscendentalProblem(
            atom(exp, PolynomialRelation.LE, constant(0)),
            emptyMap(),
            mapOf("x" to 0),
            emptyMap(),
        )

        val result = TranscendentalTheoryService(source).check()

        assertEquals(TranscendentalCheckResult.Refuted, result)
    }

    @Test
    fun `a relaxed near equality should not publish a source witness`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, x)
        val sum = TranscendentalExpression.Sum(listOf(exp, x))
        val source = TranscendentalProblem(atom(sum, PolynomialRelation.EQ, constant(0)),
            emptyMap(), mapOf("x" to 0), emptyMap())

        val result = TranscendentalTheoryService(source).check()

        assertEquals(TranscendentalCheckResult.Unknown, result)
    }

    @Test
    fun `an exponential tangent should refute a strict affine comparison`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, x)
        val tangent = TranscendentalExpression.Sum(listOf(x, constant(1)))
        val source = TranscendentalProblem(atom(exp, PolynomialRelation.LT, tangent),
            emptyMap(), mapOf("x" to 0), emptyMap())

        val result = TranscendentalTheoryService(source).check()

        assertEquals(TranscendentalCheckResult.Refuted, result)
    }

    @Test
    fun `a proved positive argument should admit a guarded logarithm tangent`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val guard = TranscendentalFormula.BooleanVariable(SourceBoolId(0))
        val log = TranscendentalExpression.Function(TranscendentalFunction.LOG, x)
        val tangent = TranscendentalExpression.Sum(listOf(x, constant(-1)))
        val conditional = TranscendentalFormula.Conditional(guard,
            atom(log, PolynomialRelation.GT, tangent), TranscendentalFormula.Constant(true))
        val source = TranscendentalProblem(conditional, emptyMap(), mapOf("x" to 0), mapOf("b" to 0))
        val service = TranscendentalTheoryService(source)

        val result = service.check(TranscendentalCondition(PolynomialCondition(bools = mapOf(0 to true))))

        assertEquals(TranscendentalCheckResult.Refuted, result)
    }

    @Test
    fun `a strict logarithmic cutoff should refute improvement at an isolated root`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val positive = atom(x, PolynomialRelation.GT, constant(0))
        val guarded = TranscendentalExpression.Conditional(positive, x, constant(1))
        val log = TranscendentalExpression.Function(TranscendentalFunction.LOG, guarded)
        val square = atom(TranscendentalExpression.Power(x, 2), PolynomialRelation.EQ, constant(2))
        val source = TranscendentalProblem(TranscendentalFormula.And(listOf(positive, square)),
            emptyMap(), mapOf("x" to 0), emptyMap())
        val polynomial = RationalPolynomial(listOf(BigFraction.ofLong(-2), BigFraction.ZERO, BigFraction.ONE))
        val root = AlgebraicReal(polynomial, 2, RationalInterval(BigFraction.ONE, BigFraction.ofLong(2)))
        val argument = ExactRealValue(ExactRealExpression.Algebraic(root))
        val value = ExactRealValue(ExactRealExpression.Function(ExactRealFunction.LOG, argument.expression))
        val incumbent = TranscendentalWitness(BooleanArray(0), emptyList(), listOf(argument), listOf(argument), value)
        val objective = TranscendentalObjectiveQuery(log, ObjectiveSense.MINIMIZE, incumbent)

        val result = TranscendentalTheoryService(source).check(TranscendentalCondition(objective = objective))

        assertEquals(TranscendentalCheckResult.Refuted, result)
    }

    @Test
    fun `a sine affine enclosure should refute a comparison across an interval`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val sin = TranscendentalExpression.Function(TranscendentalFunction.SIN, x)
        val comparison = TranscendentalExpression.Sum(listOf(x, constant(1, 64)))
        val formula = TranscendentalFormula.And(listOf(
            atom(x, PolynomialRelation.GE, constant(-1, 8)),
            atom(x, PolynomialRelation.LE, constant(1, 8)),
            atom(sin, PolynomialRelation.GT, comparison),
        ))
        val source = TranscendentalProblem(formula, emptyMap(), mapOf("x" to 0), emptyMap())

        val result = TranscendentalTheoryService(source).check()

        assertEquals(TranscendentalCheckResult.Refuted, result)
    }

    @Test
    fun `an optional sign bound should leave a distinct sine argument available`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val guard = TranscendentalFormula.BooleanVariable(SourceBoolId(0))
        val square = atom(TranscendentalExpression.Power(x, 2), PolynomialRelation.EQ, constant(2))
        val positive = atom(x, PolynomialRelation.GE, constant(0))
        val polynomial = RationalPolynomial(listOf(BigFraction.ofLong(-2), BigFraction.ZERO, BigFraction.ONE))
        val root = AlgebraicReal(polynomial, 2, RationalInterval(BigFraction.ONE, BigFraction.ofLong(2)))
        val exact = TranscendentalExpression.ExactValue(ExactRealValue(ExactRealExpression.Algebraic(root)))
        val comparison = atom(TranscendentalExpression.Function(TranscendentalFunction.SIN, x),
            PolynomialRelation.LT, TranscendentalExpression.Function(TranscendentalFunction.SIN, exact))
        val formula = TranscendentalFormula.And(listOf(square, TranscendentalFormula.Or(listOf(positive, guard)),
            comparison))
        val source = TranscendentalProblem(formula, emptyMap(), mapOf("x" to 0), mapOf("b" to 0))

        val result = TranscendentalTheoryService(source).check(
            TranscendentalCondition(PolynomialCondition(bools = mapOf(0 to true))),
        )

        assertIs<TranscendentalCheckResult.Witness>(result)
    }

    @Test
    fun `a source equality should bound a cosine argument in the relaxation`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val y = TranscendentalExpression.Variable(SourceRealId(1))
        val argument = TranscendentalExpression.Sum(listOf(x, y))
        val cos = TranscendentalExpression.Function(TranscendentalFunction.COS, argument)
        val formula = TranscendentalFormula.And(listOf(
            atom(argument, PolynomialRelation.EQ, constant(0)),
            atom(cos, PolynomialRelation.LT, constant(1)),
        ))
        val source = TranscendentalProblem(formula, emptyMap(), mapOf("x" to 0, "y" to 1), emptyMap())

        val result = TranscendentalTheoryService(source).check()

        assertEquals(TranscendentalCheckResult.Refuted, result)
    }

    @Test
    fun `a bounded integer split should refute an interval with no integer`() {
        val i = TranscendentalExpression.Variable(SourceRealId(0))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, i)
        val formula = TranscendentalFormula.And(listOf(
            atom(i, PolynomialRelation.GT, constant(0)),
            atom(i, PolynomialRelation.LT, constant(1)),
            atom(exp, PolynomialRelation.GT, constant(0)),
        ))
        val source = TranscendentalProblem(formula, mapOf("i" to 0), emptyMap(), emptyMap())

        val result = TranscendentalTheoryService(source).check()

        assertEquals(TranscendentalCheckResult.Refuted, result)
    }

    @Test
    fun `mixed integer source should keep symbolic real coordinate authority`() {
        val integer = TranscendentalExpression.Variable(SourceRealId(0))
        val real = TranscendentalExpression.Variable(SourceRealId(1))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, integer)
        val formula = TranscendentalFormula.And(
            listOf(
                atom(integer, PolynomialRelation.EQ, constant(1)),
                atom(real, PolynomialRelation.EQ, exp),
            ),
        )
        val source = TranscendentalProblem(formula, mapOf("i" to 0), mapOf("y" to 1), emptyMap())

        val result = TranscendentalTheoryService(source).check()

        val witness = assertIs<TranscendentalCheckResult.Witness>(result).value
        assertEquals("1", witness.integers.single().toString())
        assertNull(witness.reals.single().algebraic)
    }

    @Test
    fun `conditioned refutation should be restricted to its pinned neighborhood`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val sine = TranscendentalExpression.Function(TranscendentalFunction.SIN, x)
        val source = TranscendentalProblem(
            atom(sine, PolynomialRelation.GT, constant(0)),
            emptyMap(),
            mapOf("x" to 0),
            emptyMap(),
        )
        val service = TranscendentalTheoryService(source)
        val pins = mapOf(0 to BigFraction.ZERO)

        val restricted = service.check(TranscendentalCondition(PolynomialCondition(lower = pins, upper = pins)))
        val unrestricted = service.check()

        assertEquals(TranscendentalCheckResult.Refuted, restricted)
        assertIs<TranscendentalCheckResult.Witness>(unrestricted)
    }

    @Test
    fun `exponential ordering should retain a complete monotonic refutation`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val y = TranscendentalExpression.Variable(SourceRealId(1))
        val expX = TranscendentalExpression.Function(TranscendentalFunction.EXP, x)
        val expY = TranscendentalExpression.Function(TranscendentalFunction.EXP, y)
        val source = TranscendentalProblem(
            TranscendentalFormula.And(
                listOf(
                    atom(x, PolynomialRelation.LE, y),
                    atom(expX, PolynomialRelation.GT, expY),
                ),
            ),
            emptyMap(),
            mapOf("x" to 0, "y" to 1),
            emptyMap(),
        )

        val result = TranscendentalTheoryService(source).check()

        assertEquals(TranscendentalCheckResult.Refuted, result)
    }

    @Test
    fun `polynomial completion should retain algebraic inputs to symbolic functions`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val y = TranscendentalExpression.Variable(SourceRealId(1))
        val source = TranscendentalProblem(
            TranscendentalFormula.And(
                listOf(
                    atom(TranscendentalExpression.Power(x, 2), PolynomialRelation.EQ, constant(2)),
                    atom(x, PolynomialRelation.GT, constant(0)),
                    atom(y, PolynomialRelation.EQ, TranscendentalExpression.Function(TranscendentalFunction.EXP, x)),
                ),
            ),
            emptyMap(),
            mapOf("x" to 0, "y" to 1),
            emptyMap(),
        )

        val result = TranscendentalTheoryService(source).check()

        val witness = assertIs<TranscendentalCheckResult.Witness>(result).value
        assertEquals(2, witness.reals.size)
        assertNull(witness.reals[1].algebraic)
    }

    @Test
    fun `repeated applications should agree on one result in the same scope`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val sin = TranscendentalExpression.Function(TranscendentalFunction.SIN, x)
        val formula = TranscendentalFormula.And(listOf(
            atom(sin, PolynomialRelation.GT, constant(0)),
            atom(sin, PolynomialRelation.LT, constant(0)),
        ))
        val source = TranscendentalProblem(formula, emptyMap(), mapOf("x" to 0), emptyMap())

        val result = TranscendentalTheoryService(source).check()

        assertEquals(TranscendentalCheckResult.Refuted, result)
    }

    @Test
    fun `a fixed function result should refute both sides of a disequality`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val cos = TranscendentalExpression.Function(TranscendentalFunction.COS, x)
        val formula = TranscendentalFormula.And(listOf(
            atom(x, PolynomialRelation.EQ, constant(0)),
            TranscendentalFormula.Not(atom(cos, PolynomialRelation.EQ, constant(1))),
        ))
        val source = TranscendentalProblem(formula, emptyMap(), mapOf("x" to 0), emptyMap())

        val result = TranscendentalTheoryService(source).check()

        assertEquals(TranscendentalCheckResult.Refuted, result)
    }

    @Test
    fun `a tight LP allocation should preserve a selected algebraic witness`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val guard = TranscendentalFormula.BooleanVariable(SourceBoolId(0))
        val exp = TranscendentalExpression.Function(TranscendentalFunction.EXP, x)
        val selected = TranscendentalFormula.And(listOf(
            atom(TranscendentalExpression.Power(x, 2), PolynomialRelation.EQ, constant(2)),
            atom(x, PolynomialRelation.GT, constant(0)),
            atom(exp, PolynomialRelation.GT, constant(0)),
        ))
        val formula = TranscendentalFormula.Conditional(guard, selected, TranscendentalFormula.Constant(false))
        val source = TranscendentalProblem(formula, emptyMap(), mapOf("x" to 0), mapOf("b" to 0))
        val condition = TranscendentalCondition(PolynomialCondition(bools = mapOf(0 to true)))
        val service = TranscendentalTheoryService(source, polynomialLimits = PolynomialLimits(maxMatrixCells = 32))

        val result = service.check(condition)

        assertIs<TranscendentalCheckResult.Witness>(result)
    }

    @Test
    fun `a monotone comparison should preserve direct algebraic completion`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val square = TranscendentalExpression.Power(x, 2)
        val left = TranscendentalExpression.Function(TranscendentalFunction.EXP, square)
        val right = TranscendentalExpression.Function(TranscendentalFunction.EXP, constant(2))
        val formula = TranscendentalFormula.And(listOf(
            atom(x, PolynomialRelation.GT, constant(0)),
            atom(left, PolynomialRelation.EQ, right),
        ))
        val source = TranscendentalProblem(formula, emptyMap(), mapOf("x" to 0), emptyMap())

        val result = TranscendentalTheoryService(source).check()

        assertIs<TranscendentalCheckResult.Witness>(result)
    }

    @Test
    fun `regional polynomial completion should use the containing call allowance`() {
        val service = TranscendentalTheoryService(regionalPolynomialSource(), maximumWork = 200_000)

        val result = service.check(maximumProposals = 0)

        val witness = assertIs<TranscendentalCheckResult.Witness>(result, "spent ${service.work} work units").value
        assertNull(checkNotNull(witness.reals.single().algebraic).rational)
    }

    @Test
    fun `wide rational constants past 65536 bits should decide without a fixed bit cap`() {
        val source = wideRationalBoundSource()
        val service = TranscendentalTheoryService(source)

        val result = service.check()

        assertIs<TranscendentalCheckResult.Witness>(result)
        assertFalse(service.representationDeclined)
    }

    @Test
    fun `wide rational constants should stop under caller work budget without representation decline`() {
        val source = wideRationalBoundSource()
        val service = TranscendentalTheoryService(source, maximumWork = 200L)

        val result = service.check()

        assertEquals(TranscendentalCheckResult.Unknown, result)
        assertFalse(service.representationDeclined)
    }

    @Test
    fun `explicit maximumBits should still bound transcendental service arithmetic`() {
        val source = wideRationalBoundSource()
        val service = TranscendentalTheoryService(source, maximumBits = 65536)

        val result = service.check(maximumProposals = 1)

        assertEquals(TranscendentalCheckResult.Unknown, result)
    }

    private fun wideRationalBoundSource(): TranscendentalProblem {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val wide = TranscendentalExpression.Constant(PolynomialExpression.Constant.of(BIG_ONE shl 70_000, BIG_ONE))
        val formula = TranscendentalFormula.And(
            listOf(
                atom(x, PolynomialRelation.EQ, constant(1)),
                atom(TranscendentalExpression.Function(TranscendentalFunction.EXP, x), PolynomialRelation.LT, wide),
            ),
        )
        return TranscendentalProblem(formula, emptyMap(), mapOf("x" to 0), emptyMap())
    }

    private fun regionalPolynomialSource(): TranscendentalProblem {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        val left = TranscendentalExpression.Function(TranscendentalFunction.EXP,
            TranscendentalExpression.Power(x, 2))
        val right = TranscendentalExpression.Function(TranscendentalFunction.EXP, constant(2))
        val formula = TranscendentalFormula.And(listOf(atom(x, PolynomialRelation.GT, constant(0)),
            atom(left, PolynomialRelation.EQ, right)))
        val booleans = (0 until 2_200).associateBy { "b$it" }
        return TranscendentalProblem(formula, emptyMap(), mapOf("x" to 0), booleans)
    }

    private fun atom(
        left: TranscendentalExpression,
        relation: PolynomialRelation,
        right: TranscendentalExpression,
    ): TranscendentalFormula.Atom = TranscendentalFormula.Atom(left, relation, right)

    private fun constant(value: Long, denominator: Long = 1): TranscendentalExpression.Constant {
        val fraction = BigFraction.ofLong(value) * BigFraction.ofLong(denominator).reciprocal()
        return TranscendentalExpression.Constant(PolynomialExpression.Constant.of(fraction.num, fraction.den))
    }
}
