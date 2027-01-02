package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.pow
import kotlin.test.Test
import kotlin.test.assertEquals

class SourceRecessionTest {

    private class Case(
        val name: String,
        val factors: List<Factor>,
        val reals: List<Long>,
        val direction: List<Long>,
        val costs: DoubleArray = doubleArrayOf(-1.0, 0.0),
        val realLower: DoubleArray = doubleArrayOf(0.0, Double.NEGATIVE_INFINITY),
        val aux: Boolean = true,
    )

    private fun proves(case: Case): Boolean {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 3)),
            factors = case.factors.toTypedArray(),
            numRealVars = 2,
            realLower = case.realLower,
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val exact = case.reals.map(BigFraction::ofLong)
        val point = Sample(
            booleanArrayOf(case.aux),
            longArrayOf(2L),
            DoubleArray(exact.size) { exact[it].toDouble() },
            exact,
        )
        return problem.provesUnbounded(
            LinearObjective(realCoefficients = case.costs),
            point,
            case.direction.map(BigFraction::ofLong),
        )
    }

    private fun row(coefficients: DoubleArray, op: LinearOp, bound: Long) =
        Linear(longArrayOf(1L), intArrayOf(0), coefficients, intArrayOf(0, 1), op, bound)

    private val tenth = SourceTolerance(SemanticRational.of(bigIntOf(1), bigIntOf(10)))
    private val open = row(doubleArrayOf(-1.0, 0.0), LinearOp.LE, 1L)
    private val sum = row(doubleArrayOf(1.0, 1.0), LinearOp.EQ, 2L)
    private val capped = row(doubleArrayOf(1.0, 0.0), LinearOp.LE, 10L)
    private val product = Product.mixed(0, 0, 1)
    private val atom = Linear.reified(
        Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 5.0,
    )

    @Test
    fun `provesUnbounded should accept a product ray only when it keeps the chosen operand and exact product`() {
        val factor = Product.real(0, 2, 1, 2, doubleArrayOf(0.5), intArrayOf(Lit.make(0, true)))
        val problem = Problem(
            1,
            0,
            emptyArray(),
            arrayOf<Factor>(factor),
            numRealVars = 3,
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = DoubleArray(3) { Double.POSITIVE_INFINITY },
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0, 0.0, 0.0))
        val exact = listOf(BigFraction.ofLong(2), BigFraction.ONE, BigFraction.ofLong(2).reciprocal())
        val point = Sample(booleanArrayOf(true), longArrayOf(), doubleArrayOf(2.0, 1.0, 0.5), exact)
        val valid = listOf(2L, 1L, 0L).map(BigFraction::ofLong)
        val cases = listOf(
            valid to true,
            listOf(1L, 1L, 0L).map(BigFraction::ofLong) to false,
            listOf(2L, 1L, 1L).map(BigFraction::ofLong) to false,
        )
        for ((direction, expected) in cases) {
            assertEquals(expected, problem.provesUnbounded(objective, point, direction))
            assertEquals(expected, problem.provesNumericalUnboundedWithinTolerance(
                objective, point.copy(exactReals = null), DoubleArray(3) { direction[it].toDouble() }, tenth,
            ))
        }
        assertEquals(false, problem.provesUnbounded(objective, point.copy(bools = booleanArrayOf(false)), valid))
    }

    @Test
    fun `provesUnbounded should accept a ray every factor keeps and the objective descends along`() {
        val cases = listOf(
            Case("open row", listOf(open), listOf(1L, 0L), listOf(1L, 0L)),
            Case("equality moving both reals", listOf(sum), listOf(0L, 0L), listOf(1L, -1L)),
            Case(
                "maximum retaining its selected operand",
                listOf(ArrayMinMax.real(0, intArrayOf(0, 1), max = true)),
                listOf(0L, 0L),
                listOf(1L, 0L),
            ),
            Case("follows a selected entry", listOf(Element.real(0, 1, intArrayOf(1, 0))),
                listOf(1L, 1L), listOf(1L, 1L)),
            Case("product at the fixed integer", listOf(product), listOf(1L, 2L), listOf(1L, 2L)),
            Case("complement of a false atom", listOf(atom), listOf(6L, 0L), listOf(1L, 0L), aux = false),
        )
        for (case in cases) assertEquals(true, proves(case), case.name)
    }

    @Test
    fun `provesUnbounded should decline a ray that leaves the model or fails to descend`() {
        val ascending = doubleArrayOf(1.0, 0.0)
        val cases = listOf(
            Case("crosses a finite bound", listOf(open), listOf(1L, 0L), listOf(-1L, 0L), costs = ascending),
            Case("leaves a row", listOf(capped), listOf(1L, 0L), listOf(1L, 0L)),
            Case("objective does not descend", listOf(open), listOf(1L, 0L), listOf(1L, 0L), costs = ascending),
            Case("zero ray", listOf(open), listOf(1L, 0L), listOf(0L, 0L)),
            Case("point violates a row", listOf(open), listOf(0L, 0L), listOf(1L, 0L)),
            Case(
                "minimum crosses its other operand",
                listOf(ArrayMinMax.real(0, intArrayOf(0, 1), max = false)),
                listOf(0L, 0L),
                listOf(1L, 0L),
            ),
            Case("leaves a selected constant", listOf(Element.real(0, 0, doubleArrayOf(0.0, 1.0))),
                listOf(1L, 0L), listOf(1L, 0L)),
            Case("product off the fixed integer", listOf(product), listOf(1L, 2L), listOf(1L, 1L)),
            Case("true atom bounds the ray", listOf(atom), listOf(1L, 0L), listOf(1L, 0L)),
        )
        for (case in cases) assertEquals(false, proves(case), case.name)
    }

    @Test
    fun `strict exact row rays should reject an excluded initial boundary`() {
        val row = Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE),
            LinearOp.GE, BigFraction.ZERO, strict = true)
        val cases = listOf(
            Case("strict interior", listOf(row), listOf(1L, 0L), listOf(1L, 0L)) to true,
            Case("excluded initial point", listOf(row), listOf(0L, 0L), listOf(1L, 0L)) to false,
        )

        for ((case, expected) in cases) assertEquals(expected, proves(case), case.name)
    }

    @Test
    fun `reified exact row rays should preserve the selected complement boundary`() {
        val cases = listOf(false, true).map { strict ->
            val row = Linear.exact(
                intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE),
                LinearOp.LE, BigFraction.ZERO, strict = strict,
                reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(0, true),
            )
            Case("false boundary strict $strict", listOf(row), listOf(0L, 0L), listOf(1L, 0L), aux = false) to strict
        }

        for ((case, expected) in cases) assertEquals(expected, proves(case), case.name)
    }

    @Test
    fun `distinct rays should preserve every affine separation`() {
        val distinct = AllDifferent((0..1).map {
            AllDifferent.Operand(intArrayOf(Term.ofRealVar(it)), listOf(BigFraction.ONE))
        })
        val cases = listOf(
            Case("separating values", listOf(distinct), listOf(1L, 0L), listOf(1L, 0L)) to true,
            Case("crossing values", listOf(distinct), listOf(0L, 1L), listOf(1L, 0L)) to false,
            Case("invalid initial collision", listOf(distinct), listOf(0L, 0L), listOf(1L, 1L)) to false,
        )

        for ((case, expected) in cases) assertEquals(expected, proves(case), case.name)
    }

    @Test
    fun `false distinct rays should retain a permanent affine collision`() {
        val distinct = AllDifferent((0..1).map {
            AllDifferent.Operand(intArrayOf(Term.ofRealVar(it)), listOf(BigFraction.ONE))
        }, activator = 0)
        val cases = listOf(
            Case("persistent collision", listOf(distinct), listOf(0L, 0L), listOf(1L, 1L), aux = false) to true,
            Case("isolated collision", listOf(distinct), listOf(0L, 0L), listOf(1L, 0L), aux = false) to false,
        )

        for ((case, expected) in cases) assertEquals(expected, proves(case), case.name)
    }

    // `x0` and `x1` within a tenth, free unless `lower` bounds `x0`, under the objective `x0`.
    private fun provesWithinTenth(
        factors: List<Factor>,
        reals: List<BigFraction>,
        direction: List<Long>,
        lower: Double = Double.NEGATIVE_INFINITY,
    ): Boolean = provesWithinTenth(
        factors,
        Sample(BooleanArray(0), LongArray(0), DoubleArray(2) { reals[it].toDouble() }, reals),
        direction,
        lower,
    )

    private fun provesWithinTenth(
        factors: List<Factor>,
        point: Sample,
        direction: List<Long>,
        lower: Double = Double.NEGATIVE_INFINITY,
    ): Boolean {
        val problem = Problem(
            0, 0, emptyArray(), factors.toTypedArray(),
            numRealVars = 2,
            realLower = doubleArrayOf(lower, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
            semantics = SourceSemantics(SourceFormat.IR, floats = FloatSemantics.Continuous,
                feasibilityTolerance = tenth).resolve(),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0, 0.0))
        val exact = problem.provesUnboundedWithinTolerance(objective, point, direction.map(BigFraction::ofLong), tenth)
        val numerical = problem.provesNumericalUnboundedWithinTolerance(
            objective, point.copy(exactReals = null), DoubleArray(2) { direction[it].toDouble() }, tenth,
        )
        assertEquals(exact, numerical)
        return exact
    }

    // `sum(coefficients(i) * x(reals(i))) op bound` over the reals alone.
    private fun realRow(
        reals: IntArray,
        coefficients: DoubleArray,
        op: LinearOp,
        bound: Double,
        strict: Boolean = false,
    ) =
        Linear(intArrayOf(), doubleArrayOf(), reals, coefficients, op, bound, strict)

    // `x0 - x1 <= -0.05` holds only within the slack at the origin.
    private val slackRow = realRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, -0.05)
    private val lowerRow = realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.05)
    private val strictRow = realRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0, strict = true)
    private val disequality = realRow(intArrayOf(1), doubleArrayOf(1.0), LinearOp.NE, 5.0)
    private val crossedDisequality = realRow(intArrayOf(1), doubleArrayOf(1.0), LinearOp.NE, -5.0)

    @Test
    fun `provesUnboundedWithinTolerance should accept only a ray that keeps every residual within the slack`() {
        val origin = listOf(BigFraction.ZERO, BigFraction.ZERO)
        val unit = listOf(BigFraction.ONE, BigFraction.ONE)
        val diagonal = listOf(-1L, -1L)

        val cases = mapOf(
            "slack row kept" to provesWithinTenth(listOf(slackRow), origin, diagonal),
            "row residual grows" to provesWithinTenth(listOf(lowerRow), origin, listOf(-1L, 0L)),
            "absolute value from zero" to provesWithinTenth(listOf(Abs.real(0, 1)), origin, listOf(-1L, 1L)),
            "absolute value sign flips" to provesWithinTenth(listOf(Abs.real(0, 1)), unit, listOf(-1L, 1L)),
            "strict row on its boundary" to provesWithinTenth(listOf(strictRow), origin, diagonal),
            "disequality moved away" to provesWithinTenth(listOf(disequality), origin, diagonal),
            "disequality crossed" to provesWithinTenth(listOf(crossedDisequality), origin, diagonal),
            "toward a declared bound" to provesWithinTenth(emptyList(), origin, listOf(-1L, 0L), lower = -10.0),
        )

        assertEquals(mapOf("slack row kept" to true, "row residual grows" to false,
            "absolute value from zero" to true, "absolute value sign flips" to false,
            "strict row on its boundary" to false,
            "disequality moved away" to true, "disequality crossed" to false,
            "toward a declared bound" to false), cases)
    }

    @Test
    fun `provesUnboundedWithinTolerance should read a float point holding a negative zero`() {
        val point = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(-0.0, 0.0))

        assertEquals(true, provesWithinTenth(listOf(slackRow), point, listOf(-1L, -1L)))
    }

    @Test
    fun `provesUnboundedWithinTolerance should read a row slope within binary64 rounding as level`() {
        val origin = listOf(BigFraction.ZERO, BigFraction.ZERO)
        val row = realRow(intArrayOf(0, 1), doubleArrayOf(0.3, -0.1), LinearOp.EQ, 0.0)

        val cases = mapOf(
            "slope only rounding leaves" to provesWithinTenth(listOf(row), origin, listOf(-1L, -3L)),
            "slope beyond rounding" to provesWithinTenth(listOf(row), origin, listOf(-1L, -2L)),
        )

        assertEquals(mapOf("slope only rounding leaves" to true, "slope beyond rounding" to false), cases)
    }

    @Test
    fun `a numerical extremum ray should preserve its selected operand within the slack`() {
        val minimum = ArrayMinMax.real(0, intArrayOf(1), max = false)
        val origin = listOf(BigFraction.ZERO, BigFraction.ofLong(20).reciprocal())

        assertEquals(true, provesWithinTenth(listOf(minimum), origin, listOf(-1L, -1L)))
    }

    @Test
    fun `a numerical extremum ray should reject a growing selection residual`() {
        val minimum = ArrayMinMax.real(0, intArrayOf(1), max = false)
        val origin = listOf(BigFraction.ZERO, BigFraction.ZERO)

        assertEquals(false, provesWithinTenth(listOf(minimum), origin, listOf(-1L, 0L)))
    }

    // Integers `x0`, `x1` and `x2` without bounds, minimizing `x2` from `point` along `step`.
    private fun provesIntegerRay(factor: Factor, point: List<Long>, step: List<Long>): Boolean {
        val problem = Problem(
            0, 3, Array(3) { IntDomain(0, 0) }, arrayOf(factor),
            openIntLo = BooleanArray(3) { true }, openIntHi = BooleanArray(3) { true },
            semantics = SourceSemantics(SourceFormat.IR, floats = FloatSemantics.Continuous,
                feasibilityTolerance = tenth).resolve(),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(0L, 0L, 1L))
        val sample = Sample(BooleanArray(0), point.toLongArray(), DoubleArray(0))
        val exact = problem.provesUnboundedWithinTolerance(
            objective, sample, emptyList(), tenth, integers = step.map(BigFraction::ofLong),
        )
        val numerical = problem.provesNumericalUnboundedWithinTolerance(
            objective, sample, DoubleArray(0), tenth, integers = step.toLongArray(),
        )
        assertEquals(exact, numerical)
        return exact
    }

    @Test
    fun `an integer ray should follow every relation without rounding`() {
        val product = Product(0, 1, 2)
        val level = Linear(longArrayOf(1_000_000_000_000_000L, -1L), intArrayOf(1, 2), LinearOp.EQ, 0L)
        val excluded = Linear(longArrayOf(1L), intArrayOf(2), LinearOp.NE, 5L)

        val cases = mapOf(
            "first power follows base" to provesIntegerRay(Power(0, 1, 2), listOf(0L, 0L, 0L), listOf(-1L, 0L, -1L)),
            "zero power moves" to provesIntegerRay(Power(0, 0, 2), listOf(1L, 0L, 1L), listOf(-1L, 0L, -1L)),
            "product holding an operand" to provesIntegerRay(product, listOf(1L, 0L, 0L), listOf(0L, -1L, -1L)),
            "product moving both operands" to provesIntegerRay(product, listOf(0L, 0L, 0L), listOf(1L, -1L, -1L)),
            "product result alone" to provesIntegerRay(product, listOf(1L, 0L, 0L), listOf(0L, 0L, -1L)),
            "level row" to provesIntegerRay(level, listOf(0L, 0L, 0L), listOf(0L, -1L, -1_000_000_000_000_000L)),
            "row off level by one" to
                provesIntegerRay(level, listOf(0L, 0L, 0L), listOf(0L, -1L, -1_000_000_000_000_001L)),
            "away from an excluded value" to provesIntegerRay(excluded, listOf(0L, 0L, 4L), listOf(0L, 0L, -1L)),
            "across an excluded value" to provesIntegerRay(excluded, listOf(0L, 0L, 6L), listOf(0L, 0L, -1L)),
        )

        assertEquals(mapOf("first power follows base" to true, "zero power moves" to false,
            "product holding an operand" to true, "product moving both operands" to false,
            "product result alone" to false, "level row" to true, "row off level by one" to false,
            "away from an excluded value" to true, "across an excluded value" to false), cases)
    }

    @Test
    fun `numerical ray check should decline when authored real terms cancel to zero in binary64`() {
        val cancelled = Linear(
            intArrayOf(),
            doubleArrayOf(),
            intArrayOf(0, 0, 0),
            doubleArrayOf(1e16, 1.0, -1e16),
            LinearOp.LE,
            1e16,
            strict = true,
        )
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(cancelled),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
            semantics = SourceSemantics(
                SourceFormat.IR,
                floats = FloatSemantics.Continuous,
                feasibilityTolerance = tenth,
            ).resolve(),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))
        val origin = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.0))

        assertEquals(
            false,
            problem.provesNumericalUnboundedWithinTolerance(objective, origin, doubleArrayOf(1.0), tenth),
        )
    }

    @Test
    fun `numerical ray check should reject an overflowing sum of row slope magnitudes`() {
        val tol = SourceTolerance(SemanticRational.of(bigIntOf(1), bigIntOf(10_000_000)))
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(
                realRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.EQ, 0.0),
                realRow(intArrayOf(0, 1), doubleArrayOf(1e308, -9e307), LinearOp.LE, 0.0),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
            semantics = SourceSemantics(
                SourceFormat.IR,
                floats = FloatSemantics.Continuous,
                feasibilityTolerance = tol,
            ).resolve(),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0, 0.0))
        val origin = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.0, 0.0))

        assertEquals(
            false,
            problem.provesNumericalUnboundedWithinTolerance(objective, origin, doubleArrayOf(1.0, 1.0), tol),
        )
    }

    @Test
    fun `numerical ray check should reject a positive single term slope under subnormal underflow`() {
        val tol = SourceTolerance(SemanticRational.of(bigIntOf(1), bigIntOf(10_000_000)))
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(realRow(intArrayOf(0), doubleArrayOf(2.0.pow(-600)), LinearOp.LE, 0.0)),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
            semantics = SourceSemantics(
                SourceFormat.IR,
                floats = FloatSemantics.Continuous,
                feasibilityTolerance = tol,
            ).resolve(),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))
        val origin = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.0))

        assertEquals(
            false,
            problem.provesNumericalUnboundedWithinTolerance(objective, origin, doubleArrayOf(2.0.pow(-474)), tol),
        )
    }
}
