package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.RealConsts
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.TaggedLinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.WideConsts
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.presolve.tolerantSemantics
import com.eignex.klause.realRow
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class DependentEqualitiesTest {
    private fun exact(refs: IntArray, coefficients: List<BigFraction>, bound: BigFraction) =
        Linear.exact(refs, coefficients, LinearOp.EQ, bound)

    private fun realProblem(factors: List<Factor>, integers: Int = 0) = Problem(
        0, integers, Array(integers) { IntDomain(0, 10) }, factors,
        numRealVars = 3, realLower = DoubleArray(3) { Double.NEGATIVE_INFINITY },
        realUpper = DoubleArray(3) { Double.POSITIVE_INFINITY },
    )

    private fun realEq(vars: IntArray, coeffs: DoubleArray, bound: Double) = realRow(vars, coeffs, LinearOp.EQ, bound)

    private fun eq(coeffs: IntArray, vars: IntArray, bound: Int) = Linear(coeffs, vars, LinearOp.EQ, bound)

    private fun problem(vararg factors: Factor) = Problem(0, 3, Array(3) { IntDomain(0, 10) }, factors.toList())

    private class DropOutcome(
        val droppedIndices: List<Int>,
        val infeasible: Boolean,
        val changed: Boolean,
    ) {
        val isEmpty: Boolean get() = !changed && !infeasible
    }

    private fun dropped(p: Problem, control: ExecutionControl = ExecutionControl.Never): DropOutcome {
        val matrix = assertNotNull(PresolveMatrixCodec.load(p, foldSingleVar = false))
        val result = DependentEqualities.dropImpliedOnMatrix(matrix, matrix.newCursor(), control)
        val droppedSlots = (0 until p.factors.size).filter { !matrix.isLive(it) }
        return DropOutcome(droppedSlots, result.infeasible, result.changed)
    }

    @Test
    fun `pure real blocks should drop dependent equalities at exact fractional and wide scales`() {
        val refs = IntArray(3, Term::ofRealVar)
        val scales = listOf(BigFraction.ONE, BigFraction.of(bigIntOf(1), bigIntOf(3)),
            BigFraction.of(bigIntOf(1) shl 90, BIG_ONE))
        for (scale in scales) {
            val rows = listOf(
                exact(refs.copyOfRange(0, 2), listOf(scale, scale), scale),
                exact(refs.copyOfRange(1, 3), listOf(scale, scale), scale * BigFraction.ofLong(2)),
                exact(intArrayOf(refs[0], refs[2]), listOf(scale, scale.negated()), scale.negated()),
            )
            val p = realProblem(rows)

            assertTrue(PresolvePass.DROP_DEPENDENT_EQUALITIES.namespaceEligible(p))
            assertEquals(listOf(2), dropped(p).droppedIndices.toList())
        }
    }

    @Test
    fun `pure real equality blocks should refute incompatible bounds`() {
        val one = BigFraction.ONE
        val rows = listOf(
            exact(intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1)), listOf(one, one), one),
            exact(intArrayOf(Term.ofRealVar(1), Term.ofRealVar(2)), listOf(one, one), BigFraction.ofLong(2)),
            exact(intArrayOf(Term.ofRealVar(0), Term.ofRealVar(2)), listOf(one, one.negated()), BigFraction.ZERO),
        )

        assertTrue(dropped(realProblem(rows)).infeasible)
    }

    @Test
    fun `integer and real coordinates with the same id should stay independent`() {
        val rows = listOf(
            exact(intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)), List(2) { BigFraction.ONE }, BigFraction.ONE),
            exact(intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, BigFraction.ONE.negated()), BigFraction.ZERO),
        )

        assertTrue(dropped(realProblem(rows, integers = 1)).isEmpty)
    }

    @Test
    fun `mixed equalities should supply exact real elimination premises`() {
        val one = BigFraction.ONE
        val rows = listOf(
            exact(intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)), listOf(one, one), one),
            exact(intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1)), listOf(one, one), BigFraction.ofLong(2)),
            exact(intArrayOf(Term.ofIntVar(0), Term.ofRealVar(1)), listOf(one, one.negated()), one.negated()),
        )

        assertEquals(listOf(2), dropped(realProblem(rows, integers = 1)).droppedIndices.toList())
    }

    @Test
    fun `binary64 fractional rows should use exact rational cancellation`() {
        val rows = listOf(
            realEq(intArrayOf(0, 1), doubleArrayOf(0.5, 0.25), 0.75),
            realEq(intArrayOf(1, 2), doubleArrayOf(0.25, 0.5), 1.25),
            realEq(intArrayOf(0, 1, 2), doubleArrayOf(0.5, 0.5, 0.5), 2.0),
        )

        assertEquals(listOf(2), dropped(realProblem(rows)).droppedIndices.toList())
    }

    @Test
    fun `wide repeated coefficients should merge without signed word overflow`() {
        val wide = bigIntOf(1) shl 80
        val row = TaggedLinearRow(intArrayOf(Term.ofIntVar(0), Term.ofIntVar(0)),
            WideConstants(WideConsts(arrayOf(wide, wide)), wide shl 1), LinearOp.EQ)
        val factor = object : Factor by eq(intArrayOf(1), intArrayOf(0), 1) {
            override val linearForm = LinearForm.Conjunction(listOf(row))
        }

        assertEquals(listOf(1), dropped(problem(eq(intArrayOf(1), intArrayOf(0), 1), factor)).droppedIndices.toList())
    }

    @Test
    fun `cancelled coordinates should expose a constant contradiction`() {
        val row = TaggedLinearRow(intArrayOf(Term.ofIntVar(0), Term.ofIntVar(0)),
            RealConstants(RealConsts(doubleArrayOf(0.5, -0.5)), RealConsts(doubleArrayOf()), 0.25, false), LinearOp.EQ)
        val factor = object : Factor by eq(intArrayOf(1), intArrayOf(0), 1) {
            override val linearForm = LinearForm.Conjunction(listOf(row))
        }

        assertTrue(dropped(problem(factor)).infeasible)
    }

    private val tolerance = tolerantSemantics(SourceFormat.IR, absolute = 10_000_000L)

    private fun tolerated(factors: List<Factor>) = realProblem(factors, integers = 3).withSourceSemantics(tolerance)

    private fun boundedReals(factors: List<Factor>, lower: DoubleArray, upper: DoubleArray) = Problem(
        0, 0, emptyArray(), factors,
        numRealVars = lower.size, realLower = lower, realUpper = upper, semantics = tolerance,
    )

    private fun assertUntouched(p: Problem) {
        val outcome = dropped(p)
        assertTrue(outcome.isEmpty)
        assertFalse(outcome.infeasible)
    }

    @Test
    fun `contradictory integer equalities should be refuted under a positive tolerance`() {
        val p = tolerated(listOf(eq(intArrayOf(1, 1), intArrayOf(0, 1), 1), eq(intArrayOf(2, 2), intArrayOf(0, 1), 3)))

        assertTrue(dropped(p).infeasible)
    }

    @Test
    fun `real equalities that disagree only through decimal rounding should be dropped under a tolerance`() {
        fun binary64(value: Double) = checkNotNull(BigFraction.ofDouble(value))
        val refs = IntArray(2, Term::ofRealVar)
        val exactFactors = listOf(
            exact(intArrayOf(refs[0]), listOf(BigFraction.ONE), binary64(0.1)),
            exact(intArrayOf(refs[1]), listOf(BigFraction.ONE), binary64(0.2)),
            exact(refs, listOf(BigFraction.ONE, BigFraction.ONE), binary64(0.3)),
        )
        val doubleFactors = listOf(
            realEq(intArrayOf(0), doubleArrayOf(1.0), 0.1),
            realEq(intArrayOf(1), doubleArrayOf(1.0), 0.2),
            realEq(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), 0.3),
        )

        assertTrue(dropped(realProblem(exactFactors)).infeasible)
        for (factors in listOf(exactFactors, doubleFactors)) {
            val outcome = dropped(tolerated(factors))
            assertFalse(outcome.infeasible)
            assertEquals(listOf(2), outcome.droppedIndices)
        }
    }

    @Test
    fun `dependent real equalities should be dropped under a positive tolerance`() {
        val balanceRows = listOf(
            realEq(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), 1.0),
            realEq(intArrayOf(1, 2), doubleArrayOf(1.0, -1.0), 2.0),
            realEq(intArrayOf(0, 2), doubleArrayOf(1.0, -1.0), 3.0),
        )
        val nonDyadicRows = listOf(
            realEq(intArrayOf(0, 1, 2), doubleArrayOf(3.0, 1.0, 1.0), 5.0),
            realEq(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 2.0, 1.0), 4.0),
            realEq(intArrayOf(0, 1, 2), doubleArrayOf(4.0, 3.0, 2.0), 9.0),
        )

        for (rows in listOf(balanceRows, nonDyadicRows)) {
            val outcome = dropped(tolerated(rows))
            assertFalse(outcome.infeasible)
            assertEquals(1, outcome.droppedIndices.size)
        }
    }

    @Test
    fun `contradictory real equalities exceeding the combined slack should refute under a tolerance`() {
        val decimalContradiction = listOf(
            realEq(intArrayOf(0), doubleArrayOf(1.0), 0.1),
            realEq(intArrayOf(1), doubleArrayOf(1.0), 0.2),
            realEq(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), 0.4),
        )
        val balanceContradiction = listOf(
            realEq(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), 1.0),
            realEq(intArrayOf(1, 2), doubleArrayOf(1.0, -1.0), 2.0),
            realEq(intArrayOf(0, 2), doubleArrayOf(1.0, -1.0), 4.0),
        )

        for (rows in listOf(decimalContradiction, balanceContradiction)) {
            assertTrue(dropped(tolerated(rows)).infeasible)
        }
    }

    @Test
    fun `real equalities disagreeing inside the combined slack band should stay untouched`() {
        val factors = listOf(
            realEq(intArrayOf(0), doubleArrayOf(1.0), 1.0),
            realEq(intArrayOf(1), doubleArrayOf(1.0), 2.0),
            realEq(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), 3.0 + 2e-7),
        )

        assertUntouched(tolerated(factors))
    }

    @Test
    fun `mixed equalities should use pure integer premises without dropping them under a tolerance`() {
        val factors = listOf(
            eq(intArrayOf(1, 1), intArrayOf(0, 1), 3),
            Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 5.0),
            Linear(intArrayOf(1), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.EQ, -2.0),
        )

        val outcome = dropped(tolerated(factors))

        assertFalse(outcome.infeasible)
        assertEquals(listOf(2), outcome.droppedIndices)
    }

    @Test
    fun `implied real equalities should supply premises without dropping their factor under a tolerance`() {
        val first = realEq(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), 3.0)
        val second = realEq(intArrayOf(1, 2), doubleArrayOf(1.0, 1.0), 4.0)
        val sum = realEq(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 2.0, 1.0), 7.0)
        val premises = first.linearRows + second.linearRows
        val factor = object : Factor by sum {
            override val linearForm: LinearForm = LinearForm.Relaxation(premises)
        }

        val outcome = dropped(tolerated(listOf(factor, sum)))

        assertFalse(outcome.infeasible)
        assertEquals(listOf(1), outcome.droppedIndices)
    }

    @Test
    fun `near singular real equalities should neither drop nor falsely refute under a tolerance`() {
        val factors = listOf(
            realEq(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0 + 1e-12), 0.0),
            realEq(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), 1.0),
        )

        assertUntouched(tolerated(factors))
    }

    @Test
    fun `unbounded near equal real equalities with a finite exact solution should not be refuted under a tolerance`() {
        val tinyDiff = 1.0 / (1L shl 50).toDouble()
        val factors = listOf(
            realEq(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), 0.0),
            realEq(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0 + tinyDiff), 1.0),
        )

        assertUntouched(tolerated(factors))
    }

    @Test
    fun `bounded real equalities with exact large solution hidden by multiplier rounding should not be refuted`() {
        val oneThird = 1.0 / 3.0
        val factors = listOf(
            realEq(intArrayOf(0, 1), doubleArrayOf(3.0, 1.0), 0.0),
            realEq(intArrayOf(0, 1), doubleArrayOf(1.0, oneThird), 1.0),
        )
        val p = boundedReals(factors, doubleArrayOf(-1e17, -1e17), doubleArrayOf(1e17, 1e17))

        assertUntouched(p)
    }

    @Test
    fun `rounded integral coefficients over bounded reals should not falsely refute an exact solution`() {
        val refs = intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1))
        val c0 = BigFraction.ofLong((1L shl 53) + 3L)
        val c1 = BigFraction.ofLong((1L shl 53) + 5L)
        val rhs = BigFraction.ofLong(-(1L shl 55))
        val bound = (1L shl 54).toDouble()
        val factors = listOf(
            exact(refs, listOf(c0, c1), rhs),
            exact(refs, listOf(BigFraction.ONE, BigFraction.ONE), BigFraction.ZERO),
        )
        val p = boundedReals(factors, doubleArrayOf(-bound, -bound), doubleArrayOf(bound, bound))

        assertUntouched(p)
    }

    @Test
    fun `coalesced authored real contributions that lose precision should not falsely refute under a tolerance`() {
        val authored = RealConsts(doubleArrayOf(0.0), doubleArrayOf(1e16, 1.0, -1e16), intArrayOf(0, 3))
        val row = TaggedLinearRow(
            intArrayOf(Term.ofRealVar(0)),
            RealConstants(RealConsts(doubleArrayOf()), authored, 1.0, false),
            LinearOp.EQ,
        )
        val dummy = realEq(intArrayOf(0), doubleArrayOf(1.0), 1.0)
        val factor = object : Factor by dummy {
            override val linearForm = LinearForm.Relaxation(listOf(row))
        }
        val p = boundedReals(listOf(factor), doubleArrayOf(0.0), doubleArrayOf(2.0))

        assertUntouched(p)
    }

    @Test
    fun `unbounded real equalities under a relative tolerance should not be falsely refuted`() {
        val factors = listOf(
            realEq(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), 0.0),
            realEq(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), 1.0),
        )
        val relativeOnly = realProblem(factors).withSourceSemantics(
            tolerantSemantics(SourceFormat.IR, absolute = 10_000_000L, relative = 1_000_000L),
        )

        assertUntouched(relativeOnly)
    }

    @Test
    fun `numerical MPS models with redundant real equalities should lose them in presolve`() {
        val mpsText = """
            NAME          FLOW
            ROWS
             N  OBJ
             E  N1
             E  N2
             E  N3
            COLUMNS
             X1  OBJ  1.0
             X1  N1   1.0
             X1  N3   1.0
             X2  N1  -1.0
             X2  N2   1.0
             X3  N2  -1.0
             X3  N3  -1.0
            RHS
             B   N1   0.1
             B   N2   0.2
             B   N3   0.3
            ENDATA
        """.trimIndent()
        val source = assertNotNull(Mps.parse(mpsText).toLinearSourceProblem())
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), numerical = true, ExecutionControl.Never))

        val reduced = Presolver.runSource(view.model, PresolveConfig.parse("off,+dependent-rows"))

        assertFalse(reduced.infeasible)
        assertEquals(view.model.factors.size - 1, reduced.problem.factors.size)
    }

    @Test
    fun `numerical FlatZinc models with redundant real equalities should lose them in presolve`() {
        val fzn = """
            var 0.0..10.0: x;
            var 0.0..10.0: y;
            var 0.0..10.0: z;
            constraint float_lin_eq([1.0, -1.0], [x, y], 0.1);
            constraint float_lin_eq([1.0, -1.0], [y, z], 0.2);
            constraint float_lin_eq([1.0, -1.0], [x, z], 0.3);
            solve satisfy;
        """.trimIndent()
        val problem = parseFlatZinc(fzn).sourceProgram.problem

        val reduced = Presolver.runSource(problem, PresolveConfig.parse("off,+dependent-rows"))

        assertFalse(reduced.infeasible)
        assertEquals(problem.factors.size - 1, reduced.problem.factors.size)
    }

    @Test
    fun `a typed float source without real coordinates should keep nominal row deductions`() {
        val p = Problem(0, 3, Array(3) { IntDomain(0, 10) }, listOf(
            eq(intArrayOf(1), intArrayOf(0), 1), eq(intArrayOf(1), intArrayOf(0), 2),
        ), semantics = SourceSemantics(SourceFormat.IR, floats = FloatSemantics.Continuous,
            feasibilityTolerance = SourceTolerance(absolute = SemanticRational.ofLong(1))).resolve())

        assertTrue(dropped(p).infeasible)
    }

    @Test
    fun `wide-bit exact equalities should be funded from presolve budget instead of dropped by a fixed bit limit`() {
        val scale = BigFraction.of(bigIntOf(1) shl 4096, BIG_ONE)
        val factor = exact(intArrayOf(Term.ofRealVar(0)), listOf(scale), scale)
        val problem = realProblem(listOf(factor, factor))

        assertEquals(listOf(1), dropped(problem).droppedIndices.toList())

        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val tight = PresolveBudget(100L)
        val interrupted = DependentEqualities.dropImpliedOnMatrix(
            matrix, matrix.newCursor(), tight.orSpent(ExecutionControl.Never),
        )
        assertTrue(interrupted.interrupted)
        assertFalse(interrupted.changed)
    }

    @Test
    fun `exact equalities wider than 4096 terms should drop duplicates when funded`() {
        val width = 4200
        val coeffs = IntArray(width) { 1 }
        val vars = IntArray(width) { it }
        val row = eq(coeffs, vars, 1)
        val p = Problem(0, width, Array(width) { IntDomain(0, 10) }, listOf(row, row))

        assertEquals(listOf(1), dropped(p).droppedIndices.toList())

        val matrix = assertNotNull(PresolveMatrixCodec.load(p, foldSingleVar = false))
        val tight = PresolveBudget(500L)
        val interrupted = DependentEqualities.dropImpliedOnMatrix(
            matrix, matrix.newCursor(), tight.orSpent(ExecutionControl.Never),
        )
        assertTrue(interrupted.interrupted)
        assertFalse(interrupted.changed)
    }

    @Test
    fun `numerical equalities wider than 4096 terms should drop duplicates under positive tolerance`() {
        val width = 4200
        val vars = IntArray(width) { it }
        val coeffs = DoubleArray(width) { 1.0 }
        val row = realEq(vars, coeffs, 1.5)
        val p = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(row, row),
            numRealVars = width,
            realLower = DoubleArray(width) { 0.0 },
            realUpper = DoubleArray(width) { 10.0 },
        ).withSourceSemantics(tolerantSemantics(SourceFormat.IR, absolute = 1_000_000L))

        assertEquals(listOf(1), dropped(p).droppedIndices.toList())

        val matrix = assertNotNull(PresolveMatrixCodec.load(p, foldSingleVar = false))
        val tight = PresolveBudget(500L)
        val interrupted = DependentEqualities.dropImpliedOnMatrix(
            matrix, matrix.newCursor(), tight.orSpent(ExecutionControl.Never),
        )
        assertTrue(interrupted.interrupted)
        assertFalse(interrupted.changed)
    }

    @Test
    fun `an equality that is the sum of two others should be dropped`() {
        val rows = listOf(
            eq(intArrayOf(1, 1), intArrayOf(0, 1), 3),
            eq(intArrayOf(1, 1), intArrayOf(1, 2), 4),
            eq(intArrayOf(1, 2, 1), intArrayOf(0, 1, 2), 7),
        )

        for (factors in listOf(rows, rows.map { object : Factor by it {} })) {
            assertEquals(listOf(2), dropped(problem(*factors.toTypedArray())).droppedIndices.toList())
        }
    }

    @Test
    fun `an equality block with no rational solution should refute the model`() {
        val rows = listOf(
            eq(intArrayOf(1, 1), intArrayOf(0, 1), 3),
            eq(intArrayOf(1, 1), intArrayOf(1, 2), 4),
            eq(intArrayOf(1, 2, 1), intArrayOf(0, 1, 2), 8),
        )

        for (factors in listOf(rows, rows.map { object : Factor by it {} })) {
            assertTrue(dropped(problem(*factors.toTypedArray())).infeasible)
        }
    }

    @Test
    fun `dependent binary partition equations should retain their finite search structure`() {
        for (scale in listOf(-1, 1, 2)) {
            val rows = listOf(
                eq(intArrayOf(scale, scale), intArrayOf(0, 1), scale),
                eq(intArrayOf(scale, scale), intArrayOf(2, 3), scale),
                eq(intArrayOf(scale, scale), intArrayOf(0, 2), scale),
                eq(intArrayOf(scale, scale), intArrayOf(1, 3), scale),
            )
            val p = Problem(0, 4, Array(4) { IntDomain(0, 1) }, rows)

            val delta = dropped(p)

            assertTrue(delta.isEmpty)
        }
    }

    @Test
    fun `binary partition equations should supply premises for other redundant equalities`() {
        val rows = listOf(
            eq(intArrayOf(1, 1), intArrayOf(0, 1), 1),
            eq(intArrayOf(1, 1), intArrayOf(2, 3), 1),
            eq(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), 2),
        )
        val p = Problem(0, 4, Array(4) { IntDomain(0, 1) }, rows)

        val delta = dropped(p)

        assertEquals(listOf(2), delta.droppedIndices.toList())
    }

    @Test
    fun `inconsistent binary partition equations should refute the model`() {
        val rows = listOf(
            eq(intArrayOf(1, 1), intArrayOf(0, 1), 1),
            eq(intArrayOf(1, 1), intArrayOf(0, 1), 0),
        )
        val p = Problem(0, 2, Array(2) { IntDomain(0, 1) }, rows)

        val delta = dropped(p)

        assertTrue(delta.infeasible)
    }

    @Test
    fun `an inequality the equalities imply should not be read`() {
        val p = problem(
            eq(intArrayOf(1, 1), intArrayOf(0, 1), 3),
            eq(intArrayOf(1, 1), intArrayOf(1, 2), 4),
            Linear(intArrayOf(1, 2, 1), intArrayOf(0, 1, 2), LinearOp.LE, 7),
        )

        assertTrue(dropped(p).isEmpty)
    }

    @Test
    fun `implied rows should supply premises without authorizing factor removal`() {
        val first = eq(intArrayOf(1, 1), intArrayOf(0, 1), 3)
        val second = eq(intArrayOf(1, 1), intArrayOf(1, 2), 4)
        val sum = eq(intArrayOf(1, 2, 1), intArrayOf(0, 1, 2), 7)
        val premises = first.linearRows + second.linearRows
        for (form in listOf(LinearForm.Conjunction(premises), LinearForm.Relaxation(premises))) {
            val factor = object : Factor by sum {
                override val linearForm: LinearForm = form
            }
            val p = problem(factor, sum)

            assertEquals(listOf(1), dropped(p).droppedIndices.toList())
        }
    }

    @Test
    fun `one redundant equality should not authorize dropping its multi-row factor`() {
        val first = eq(intArrayOf(1, 1), intArrayOf(0, 1), 3)
        val second = eq(intArrayOf(1, 1), intArrayOf(1, 2), 4)
        val sum = eq(intArrayOf(1, 2, 1), intArrayOf(0, 1, 2), 7)
        val extra = eq(intArrayOf(1), intArrayOf(0), 1)
        val factor = object : Factor by sum {
            override val linearForm: LinearForm = LinearForm.Conjunction(sum.linearRows + extra.linearRows)
        }

        assertTrue(dropped(problem(first, second, factor)).isEmpty)
    }

    @Test
    fun `a redundant relaxation row should not authorize dropping its factor`() {
        val equality = eq(intArrayOf(1, 1), intArrayOf(0, 1), 3)
        val factor = object : Factor by equality {
            override val linearForm: LinearForm = LinearForm.Relaxation(equality.linearRows)
        }

        assertTrue(dropped(problem(equality, factor)).isEmpty)
    }

    @Test
    fun `alternative equalities should not be treated as simultaneous premises`() {
        val first = eq(intArrayOf(1), intArrayOf(0), 1)
        val second = eq(intArrayOf(1), intArrayOf(0), 2)
        val factor = object : Factor by first {
            override val linearForm: LinearForm = LinearForm.Disjunction(first.linearRows + second.linearRows)
        }

        val delta = dropped(problem(first, factor))

        assertTrue(delta.isEmpty)
        assertFalse(delta.infeasible)
    }

    @Test
    fun `reified equality declarations should not be unconditional premises`() {
        val equality = eq(intArrayOf(1), intArrayOf(0), 1)
        val reified = LinearRow.ofColumns(
            intArrayOf(0),
            intArrayOf(),
            eq(intArrayOf(1), intArrayOf(0), 2).linearRows.single().constants,
            LinearOp.EQ,
            activator = 0,
        )
        val factor = object : Factor by equality {
            override val linearForm: LinearForm = LinearForm.Conjunction(listOf(reified))
        }
        val p = Problem(1, 3, Array(3) { IntDomain(0, 10) }, listOf(equality, factor))

        val delta = dropped(p)

        assertTrue(delta.isEmpty)
        assertFalse(delta.infeasible)
    }

    @Test
    fun `large-coefficient relaxed integer equalities within equilibration slack should not refute`() {
        val p = tolerated(
            listOf(
                Linear(longArrayOf(100_000_000L), intArrayOf(0), LinearOp.EQ, 100_000_000L),
                Linear(longArrayOf(100_000_000L), intArrayOf(0), LinearOp.EQ, 100_000_001L),
            ),
        )

        assertFalse(dropped(p).infeasible)
    }
}
