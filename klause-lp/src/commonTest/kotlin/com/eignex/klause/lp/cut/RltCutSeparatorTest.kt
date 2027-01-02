package com.eignex.klause.lp.cut

import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.toOutwardLowerDouble
import com.eignex.klause.util.numeric.toOutwardUpperDouble
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class RltCutSeparatorTest {

    @Test
    fun `numerical RLT separates clique row multiplied by binary variable`() {
        // Binary x0, x1, x2 (cols 0, 1, 2); products w01=col3, w02=col4.
        // Row: x0 + x1 + x2 <= 2. Multiplying by x0 >= 0 yields -x0 + w01 + w02 <= 0.
        val system = RltSystem(
            numColumns = 5,
            rows = listOf(RltLinearRow(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), 2.0)),
            products = listOf(
                RltProductRep(0, 1, wCol = 3),
                RltProductRep(0, 2, wCol = 4),
            ),
        )
        val primal = doubleArrayOf(2.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0)
        val lo = doubleArrayOf(0.0, 0.0, 0.0, 0.0, 0.0)
        val hi = doubleArrayOf(1.0, 1.0, 1.0, 1.0, 1.0)
        val isBin = booleanArrayOf(true, true, true, true, true)

        val cuts = system.separate(
            NumericalRltLane(
                primal = primal,
                lowerBounds = lo,
                upperBounds = hi,
                isBinary = isBin,
                feasibilityTolerance = 1e-7,
            ),
            maxCuts = 8,
            workLimit = 100_000L,
            stop = ExecutionControl.Never,
        )

        val cut = cuts.first()
        assertEquals(listOf(0, 3, 4), cut.columns.toList())
        assertEquals(listOf(-1.0, 1.0, 1.0), cut.coefficients.toList())
        assertTrue(cut.rhs >= 0.0 && cut.rhs <= 1e-12)
        val lhsAtPrimal = cut.columns.indices.sumOf { cut.coefficients[it] * primal[cut.columns[it]] }
        assertTrue(lhsAtPrimal > cut.rhs + 1e-4)
    }

    @Test
    fun `numerical RLT remains sound when some row products are missing`() {
        // Row: x0 + x1 - x2 <= 1, binary x0, x1, x2; only w01 = col3 exists (w02 is missing).
        val system = RltSystem(
            numColumns = 4,
            rows = listOf(RltLinearRow(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, -1.0), 1.0)),
            products = listOf(RltProductRep(0, 1, wCol = 3)),
        )
        val primal = doubleArrayOf(0.5, 0.8, 0.3, 0.0)
        val cuts = system.separate(
            NumericalRltLane(
                primal = primal,
                lowerBounds = doubleArrayOf(0.0, 0.0, 0.0, 0.0),
                upperBounds = doubleArrayOf(1.0, 1.0, 1.0, 1.0),
                isBinary = booleanArrayOf(true, true, true, true),
                feasibilityTolerance = 1e-7,
            ),
            maxCuts = 8,
            workLimit = 100_000L,
            stop = ExecutionControl.Never,
        )
        // Representative tight feasible point (x0=1, x1=1, x2=1, w01=1) must satisfy every emitted cut.
        val corner = doubleArrayOf(1.0, 1.0, 1.0, 1.0)
        for (cut in cuts) {
            val lhs = cut.columns.indices.sumOf { cut.coefficients[it] * corner[cut.columns[it]] }
            assertTrue(lhs <= cut.rhs + 1e-9)
        }
    }

    @Test
    fun `numerical RLT encloses non-dyadic rational source coefficient rounding`() {
        // Exact row: (1/3) x0 + (1/3) x1 + (1/3) x2 <= 2/3 (equivalent to x0 + x1 + x2 <= 2).
        val third = BigFraction.of(bigIntOf(1L), bigIntOf(3L))
        val twoThirds = BigFraction.of(bigIntOf(2L), bigIntOf(3L))
        val thirdBox = RealBox(third.toOutwardLowerDouble(), third.toOutwardUpperDouble())
        val twoThirdsBox = RealBox(twoThirds.toOutwardLowerDouble(), twoThirds.toOutwardUpperDouble())
        val row = RltLinearRow(
            cols = intArrayOf(0, 1, 2),
            coeffs = doubleArrayOf(third.toDouble(), third.toDouble(), third.toDouble()),
            rhs = twoThirds.toDouble(),
            coeffBoxes = arrayOf(thirdBox, thirdBox, thirdBox),
            rhsBox = twoThirdsBox,
        )
        val system = RltSystem(
            numColumns = 5,
            rows = listOf(row),
            products = listOf(RltProductRep(0, 1, wCol = 3), RltProductRep(0, 2, wCol = 4)),
        )
        val primal = doubleArrayOf(2.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0)
        val cuts = system.separate(
            NumericalRltLane(
                primal = primal,
                lowerBounds = DoubleArray(5) { 0.0 },
                upperBounds = DoubleArray(5) { 1.0 },
                isBinary = BooleanArray(5) { true },
                feasibilityTolerance = 1e-7,
            ),
            maxCuts = 4,
            workLimit = 100_000L,
            stop = ExecutionControl.Never,
        )
        assertTrue(cuts.isNotEmpty())
        val cut = cuts.first()
        // At tight feasible corner (x0=1, x1=1, x2=0, w01=1, w02=0), exact LHS == 0 and outward RHS >= 0.
        val corner = doubleArrayOf(1.0, 1.0, 0.0, 1.0, 0.0)
        val lhs = cut.columns.indices.sumOf { cut.coefficients[it] * corner[cut.columns[it]] }
        assertTrue(lhs <= cut.rhs, "Outward RHS ${cut.rhs} must cover rounded LHS $lhs")
    }

    @Test
    fun `finite RLT separator cuts off a fractional point for equivalent integer and Boolean rows`() {
        val integers = intProblem(
            Array(5) { IntDomain(0L, 1L) },
            Linear(longArrayOf(1L, 1L, 1L), intArrayOf(0, 1, 2), LinearOp.LE, 2L),
            Product(0, 1, 3),
            Product(0, 2, 4),
        )
        val gates = andClauses(6, 0, 2) + andClauses(8, 0, 4)
        val booleans = boolProblem(
            5, *gates.toTypedArray(), PseudoBoolean(longArrayOf(1, 1, 1), intArrayOf(1, 3, 5), PbOp.GE, 1),
        )
        for (problem in listOf(integers, booleans)) {
            val session = PropagationSession(problem)
            val objective = LinearObjective(
                intCoefficients = LongArray(problem.numIntVars) { 1L },
                boolWeights = LongArray(problem.numBoolVars) { 1L },
            )
            val rel = CpToLpRelaxation(problem, objective).build(session)
            val columns = if (problem === integers) rel.intColOf else rel.boolColOf
            val primal = DoubleArray(rel.model.n)
            for (i in 0 until 5) primal[columns[i]] = 2.0 / 3.0

            val cut = RltCutSeparator().separate(CutContext(problem, rel, primal, session)).first()

            assertEquals(CutFamily.RLT, cut.family)
            assertEquals(Relation.LE, cut.rel)
            assertEquals(0L, cut.rhs)
            // The feasible corner x0=x1=1 and x2=0 is tight.
            val corner = LongArray(rel.model.n)
            for (i in intArrayOf(0, 1, 3)) corner[columns[i]] = 1L
            val lhs = (0 until cut.terms.size).sumOf { cut.terms.coefficientAt(it) * corner[cut.terms.columnAt(it)] }
            assertEquals(cut.rhs, lhs)
        }
    }
}
