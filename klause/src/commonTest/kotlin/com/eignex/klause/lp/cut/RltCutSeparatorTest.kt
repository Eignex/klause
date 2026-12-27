package com.eignex.klause.lp.cut

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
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
        // McCormick-feasible point x=(2/3, 2/3, 2/3), w01=2/3, w02=2/3 satisfies x0+x1+x2=2
        // but violates -x0 + w01 + w02 <= 0 (lhs = 2/3 > 0).
        val primal = doubleArrayOf(2.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0)
        val lo = doubleArrayOf(0.0, 0.0, 0.0, 0.0, 0.0)
        val hi = doubleArrayOf(1.0, 1.0, 1.0, 1.0, 1.0)
        val isBin = booleanArrayOf(true, true, true, true, true)

        val cuts = system.separateNumerical(
            primal = primal,
            lowerBounds = lo,
            upperBounds = hi,
            isBinary = isBin,
            feasibilityTolerance = 1e-7,
            maxCuts = 8,
            workLimit = 100_000L,
            stop = ExecutionControl.Never,
        )

        assertTrue(cuts.isNotEmpty())
        for (cut in cuts) {
            var lhsAtPrimal = 0.0
            for (i in cut.columns.indices) lhsAtPrimal += cut.coefficients[i] * primal[cut.columns[i]]
            assertTrue(lhsAtPrimal > cut.rhs + 1e-4)
            // Verify validity on every feasible binary point satisfying x0 + x1 + x2 <= 2.
            for (mask in 0 until 8) {
                val x0 = mask and 1
                val x1 = (mask ushr 1) and 1
                val x2 = (mask ushr 2) and 1
                if (x0 + x1 + x2 > 2) continue
                val vals = doubleArrayOf(
                    x0.toDouble(), x1.toDouble(), x2.toDouble(),
                    (x0 * x1).toDouble(), (x0 * x2).toDouble(),
                )
                var lhs = 0.0
                for (i in cut.columns.indices) lhs += cut.coefficients[i] * vals[cut.columns[i]]
                assertTrue(lhs <= cut.rhs + 1e-9, "RLT cut violated at feasible mask=$mask: $lhs > ${cut.rhs}")
            }
        }
    }

    @Test
    fun `numerical RLT remains sound when some row products are missing`() {
        // Row: x0 + x1 - x2 <= 1, binary x0, x1, x2; only w01 = col3 exists (w02 is missing!).
        // Multiplying by x0 >= 0 with missing term -x2 * x0 >= -1 * x0 yields:
        // x0 + w01 - x0 - x0 <= 0 => w01 - x0 <= 0 (always valid, even though x2 could be 1!).
        // Multiplying by (1 - x0) >= 0 with missing -x2 * (1 - x0) >= -(1 - x0) yields:
        // (x1 - w01) - (1 - x0) <= 1 - x0 => x1 - w01 + 2*x0 <= 2.
        val system = RltSystem(
            numColumns = 4,
            rows = listOf(RltLinearRow(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, -1.0), 1.0)),
            products = listOf(RltProductRep(0, 1, wCol = 3)),
        )
        val primal = doubleArrayOf(0.5, 0.8, 0.3, 0.0)
        val cuts = system.separateNumerical(
            primal = primal,
            lowerBounds = doubleArrayOf(0.0, 0.0, 0.0, 0.0),
            upperBounds = doubleArrayOf(1.0, 1.0, 1.0, 1.0),
            isBinary = booleanArrayOf(true, true, true, true),
            feasibilityTolerance = 1e-7,
            maxCuts = 8,
            workLimit = 100_000L,
            stop = ExecutionControl.Never,
        )
        for (cut in cuts) {
            for (mask in 0 until 8) {
                val x0 = mask and 1
                val x1 = (mask ushr 1) and 1
                val x2 = (mask ushr 2) and 1
                if (x0 + x1 - x2 > 1) continue
                val vals = doubleArrayOf(x0.toDouble(), x1.toDouble(), x2.toDouble(), (x0 * x1).toDouble())
                var lhs = 0.0
                for (i in cut.columns.indices) lhs += cut.coefficients[i] * vals[cut.columns[i]]
                assertTrue(lhs <= cut.rhs + 1e-9, "Partial-product RLT cut violated at mask=$mask: $lhs > ${cut.rhs}")
            }
        }
    }

    @Test
    fun `finite RLT separator emits valid exact cut from linear row and integer products`() {
        val zeroOne = IntDomain.range(0L, 1L)
        // x0, x1, x2 in {0, 1}; w01 = x0*x1 (v3), w02 = x0*x2 (v4); row x0 + x1 + x2 <= 2.
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 5,
            declaredIntDomains = Array(5) { zeroOne },
            factors = arrayOf(
                Linear(intArrayOf(0, 1, 2), longArrayOf(1L, 1L, 1L), LinearOp.LE, 2L),
                Product(0, 1, 3),
                Product(0, 2, 4),
            ),
        )
        val session = PropagationSession(problem)
        val rel = CpToLpRelaxation(problem, LinearObjective(intCoefficients = LongArray(5))).build(session)
        val primal = DoubleArray(rel.model.n)
        primal[rel.intColOf[0]] = 2.0 / 3.0
        primal[rel.intColOf[1]] = 2.0 / 3.0
        primal[rel.intColOf[2]] = 2.0 / 3.0
        primal[rel.intColOf[3]] = 2.0 / 3.0
        primal[rel.intColOf[4]] = 2.0 / 3.0

        val cuts = RltCutSeparator().separate(CutContext(problem, rel, primal, session))
        assertTrue(cuts.isNotEmpty())
        for (cut in cuts) {
            assertEquals(CutFamily.RLT, cut.family)
            assertEquals(Relation.LE, cut.rel)
            for (mask in 0 until 8) {
                val x0 = mask and 1
                val x1 = (mask ushr 1) and 1
                val x2 = (mask ushr 2) and 1
                if (x0 + x1 + x2 > 2) continue
                val vals = LongArray(rel.model.n)
                vals[rel.intColOf[0]] = x0.toLong()
                vals[rel.intColOf[1]] = x1.toLong()
                vals[rel.intColOf[2]] = x2.toLong()
                vals[rel.intColOf[3]] = (x0 * x1).toLong()
                vals[rel.intColOf[4]] = (x0 * x2).toLong()
                var lhs = 0L
                for (i in 0 until cut.terms.size) lhs += cut.terms.coefficientAt(i) * vals[cut.terms.columnAt(i)]
                assertTrue(lhs <= cut.rhs, "Exact RLT cut violated at mask=$mask: $lhs > ${cut.rhs}")
            }
        }
    }
}
