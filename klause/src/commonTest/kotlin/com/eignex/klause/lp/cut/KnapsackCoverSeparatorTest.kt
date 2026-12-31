package com.eignex.klause.lp.cut

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class KnapsackCoverSeparatorTest {

    private fun posLits(n: Int) = IntArray(n) { Lit.make(it, true) }

    private fun coverVarsOf(r: LpRelaxation, cut: Cut): Set<Int> = cut.cols.map { r.colVarId[it] }.toSet()

    @Test
    fun `separator should lift a violated cover into a valid cut`() {
        val p = boolProblem(3, PseudoBoolean(longArrayOf(3, 3, 2), posLits(3), PbOp.LE, 4L))
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = longArrayOf(-1, -1, 0))).build(PropagationSession(p))
        val sol = requireNotNull(RevisedSimplex(r.model).solve())
        val cuts = KnapsackCoverSeparator().separate(CutContext(p, r, sol.primal, PropagationSession(p)))

        assertTrue(cuts.isNotEmpty())
        val cut = cuts.first()
        assertEquals(Relation.LE, cut.rel)
        assertEquals(setOf(0, 1, 2), coverVarsOf(r, cut))
        assertEquals(1L, cut.rhs)
    }

    @Test
    fun `lifting can combine conflicts from different source rows`() {
        val (a, b, c) = posLits(3)
        val p = boolProblem(
            4,
            PseudoBoolean(longArrayOf(3, 3, 3, 2), posLits(4), PbOp.LE, 8L),
            Cardinality(intArrayOf(a, b), min = 0, max = 1),
            Clause(intArrayOf(Lit.negate(b), Lit.negate(c))),
            PseudoBoolean(longArrayOf(1, 1), intArrayOf(a, c), PbOp.LE, 1L),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = longArrayOf(-1, -1, -1, -1))).build(session)
        val sol = requireNotNull(RevisedSimplex(r.model).solve())

        val cut = KnapsackCoverSeparator().separate(CutContext(p, r, sol.primal, session)).first()

        assertEquals(setOf(0, 1, 2, 3), coverVarsOf(r, cut))
        assertEquals(listOf(1L, 1L, 1L, 1L), cut.coeffs.toList())
        assertEquals(2L, cut.rhs)
    }

    @Test
    fun `separator should handle mixed sign pseudo boolean rows by complementing negative weights`() {
        // 3*x0 + 3*x1 - 2*x2 <= 2  <=>  3*x0 + 3*x1 + 2*(1 - x2) <= 4.
        // Fractional point x = (2/3, 2/3, 1) violates x0 + x1 + (1 - x2) <= 1 <=> x0 + x1 - x2 <= 0.
        val p = boolProblem(3, PseudoBoolean(longArrayOf(3, 3, -2), posLits(3), PbOp.LE, 2L))
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = longArrayOf(-1, -1, 0))).build(session)
        val primal = DoubleArray(r.model.n)
        primal[r.boolColOf[0]] = 0.7
        primal[r.boolColOf[1]] = 0.7
        primal[r.boolColOf[2]] = 1.0

        val cuts = KnapsackCoverSeparator().separate(CutContext(p, r, primal, session))

        assertTrue(cuts.isNotEmpty())
        val cut = cuts.first()
        val lpLhs = cut.cols.indices.sumOf { cut.coeffs[it] * primal[cut.cols[it]] }
        assertTrue(lpLhs > cut.rhs + 1e-6)
        for (vals in listOf(
            longArrayOf(1L, 0L, 1L),
            longArrayOf(0L, 1L, 1L),
            longArrayOf(0L, 0L, 0L),
            longArrayOf(0L, 0L, 1L),
        )) {
            val lhs = cut.cols.indices.sumOf { cut.coeffs[it] * vals[r.colVarId[cut.cols[it]]] }
            assertTrue(lhs <= cut.rhs)
        }
    }

    @Test
    fun `linear binary knapsack lifting should use at most one linear clique groups`() {
        // 3*x0 + 3*x1 + 3*x2 + 2*x3 <= 8 with clique x0 + x1 + x2 <= 1 over binary integers.
        // Without cliques, lifting x3 gets alpha = 0; with the clique, max cover sum in {0,1,2} is 1, so alpha = 1.
        val p = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(3, 3, 3, 2), intArrayOf(0, 1, 2, 3), LinearOp.LE, 8),
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 1),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(intCoefficients = longArrayOf(-1, -1, -1, -1))).build(session)
        val primal = DoubleArray(r.model.n)
        primal[r.intColOf[0]] = 0.8
        primal[r.intColOf[1]] = 0.8
        primal[r.intColOf[2]] = 0.8
        primal[r.intColOf[3]] = 0.8

        val cut = KnapsackCoverSeparator().separate(CutContext(p, r, primal, session)).first()

        assertEquals(setOf(0, 1, 2, 3), coverVarsOf(r, cut))
        assertEquals(listOf(1L, 1L, 1L, 1L), cut.coeffs.toList())
        assertEquals(2L, cut.rhs)
    }

    @Test
    fun `an unfunded width check stops separation before the next cover`() {
        val n = 128
        val weights = LongArray(n) { 2L }.apply { this[lastIndex] = Long.MAX_VALUE }
        val p = boolProblem(
            n,
            PseudoBoolean(weights, posLits(n), PbOp.LE, Long.MAX_VALUE),
            PseudoBoolean(longArrayOf(2, 2), posLits(2), PbOp.LE, 3L),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = LongArray(n) { -1L })).build(session)
        val point = DoubleArray(r.model.n) { 0.75 }
        val separator = KnapsackCoverSeparator()

        val stopped = separator.separate(CutContext(p, r, point, session, workLimit = n / 2L))
        val funded = separator.separate(CutContext(p, r, point, session))

        assertTrue(stopped.isEmpty())
        assertEquals(setOf(0, 1), coverVarsOf(r, funded.single()))
    }

    @Test
    fun `separator should stop early when cancellation poll trips mid separation`() {
        val n = 24
        val lits = posLits(n)
        val factors = buildList<Factor> {
            for (row in 0 until 6) {
                add(PseudoBoolean(LongArray(n) { i -> if (i % 6 == row) 17L else 11L }, lits, PbOp.LE, 60L))
            }
            for (i in 0 until n) {
                for (j in i + 1 until minOf(n, i + 4)) add(Clause(intArrayOf(Lit.negate(lits[i]), Lit.negate(lits[j]))))
            }
        }.toTypedArray()
        val p = boolProblem(n, *factors)
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = LongArray(n) { -1L })).build(session)
        val primal = DoubleArray(r.model.n) { 0.45 }
        var fullWork = 0L
        KnapsackCoverSeparator().separate(CutContext(p, r, primal, session, onWork = { fullWork += it }))
        var cancelledWork = 0L
        var polls = 0

        KnapsackCoverSeparator().separate(
            CutContext(
                p, r, primal, session,
                cancellation = ExecutionControl { ++polls >= 3 },
                onWork = { cancelledWork += it },
            ),
        )

        assertTrue(cancelledWork > 0L, "expected cancellation after work started, got $cancelledWork")
        assertTrue(cancelledWork < fullWork, "expected early stop work $cancelledWork < $fullWork")
    }

    @Test
    fun `separator should stop within the configured work limit`() {
        val n = 24
        val lits = posLits(n)
        val factors = buildList<Factor> {
            for (row in 0 until 6) {
                add(PseudoBoolean(LongArray(n) { i -> if (i % 6 == row) 17L else 11L }, lits, PbOp.LE, 60L))
            }
            for (i in 0 until n) {
                for (j in i + 1 until minOf(n, i + 4)) add(Clause(intArrayOf(Lit.negate(lits[i]), Lit.negate(lits[j]))))
            }
        }.toTypedArray()
        val p = boolProblem(n, *factors)
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = LongArray(n) { -1L })).build(session)
        var recorded = 0L
        val limit = 300L

        KnapsackCoverSeparator().separate(
            CutContext(p, r, DoubleArray(r.model.n) { 0.45 }, session, onWork = { recorded += it }, workLimit = limit),
        )

        assertTrue(recorded in 1L..limit, "expected work in 1..$limit, got $recorded")
    }

    @Test
    fun `mixed binary row with non-binary slack and large capacity should separate lifted cover cut`() {
        // GeneralizedMKP shape: Σ w_i * x_i - w <= 0 with x_i ∈ {0, 1} and w ∈ [0, 10000] (b > maxCoverLiftCapacity).
        val weights = longArrayOf(4000, 4000, 4000, 3500, -1)
        val p = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 10_000)),
            Linear(weights, intArrayOf(0, 1, 2, 3, 4), LinearOp.LE, 0),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(intCoefficients = longArrayOf(-1, -1, -1, -1, 0))).build(session)
        val sol = requireNotNull(RevisedSimplex(r.model).solve())

        val cuts = KnapsackCoverSeparator().separate(CutContext(p, r, sol.primal, session))

        assertTrue(cuts.isNotEmpty(), "expected lifted cover cut on large-capacity mixed binary/slack row")
        val cut = cuts.first()
        val lpLhs = cut.cols.indices.sumOf { cut.coeffs[it] * sol.primal[cut.cols[it]] }
        assertTrue(lpLhs > cut.rhs + 1e-6)
        assertEquals(setOf(0, 1, 2, 3), coverVarsOf(r, cut))
        for (point in listOf(longArrayOf(1, 1, 0, 0, 8_000), longArrayOf(0, 1, 0, 1, 7_500))) {
            val lhs = cut.cols.indices.sumOf { cut.coeffs[it] * point[r.colVarId[cut.cols[it]]] }
            assertTrue(lhs <= cut.rhs, "cut violated at feasible ${point.contentToString()}: $lhs > ${cut.rhs}")
        }
    }

    @Test
    fun `heavy general integer variable should lift sequentially into binary cover cut`() {
        // 10*x0 + 10*x1 + 10*y <= 15 with x0, x1 ∈ {0, 1}, y ∈ [0, 2] => x0 + x1 + y <= 1.
        val p = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 2)),
            Linear(intArrayOf(10, 10, 10), intArrayOf(0, 1, 2), LinearOp.LE, 15),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(intCoefficients = longArrayOf(-1, -1, -1))).build(session)
        val primal = DoubleArray(r.model.n)
        primal[r.intColOf[0]] = 0.5
        primal[r.intColOf[1]] = 0.5
        primal[r.intColOf[2]] = 0.5

        val cuts = KnapsackCoverSeparator().separate(CutContext(p, r, primal, session))

        assertTrue(cuts.isNotEmpty())
        val lifted = cuts.first { coverVarsOf(r, it) == setOf(0, 1, 2) }
        val lpLhs = lifted.cols.indices.sumOf { lifted.coeffs[it] * primal[lifted.cols[it]] }
        assertTrue(lpLhs > lifted.rhs + 1e-6)
        for (point in listOf(longArrayOf(1, 0, 0), longArrayOf(0, 0, 1))) {
            val lhs = lifted.cols.indices.sumOf { lifted.coeffs[it] * point[r.colVarId[lifted.cols[it]]] }
            assertTrue(lhs <= lifted.rhs, "cut violated at ${point.contentToString()}: $lhs > ${lifted.rhs}")
        }
    }

    @Test
    fun `bounded non-binary integer knapsack row should separate sound generalized cover cut`() {
        // 7*y0 + 6*y1 + 5*y2 <= 15 with y_i ∈ [0, 2].
        val p = intProblem(
            arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2)),
            Linear(intArrayOf(7, 6, 5), intArrayOf(0, 1, 2), LinearOp.LE, 15),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(intCoefficients = longArrayOf(-1, -1, -1))).build(session)
        val primal = DoubleArray(r.model.n)
        primal[r.intColOf[0]] = 0.0
        primal[r.intColOf[1]] = 5.0 / 6.0
        primal[r.intColOf[2]] = 2.0

        val cuts = KnapsackCoverSeparator().separate(CutContext(p, r, primal, session))

        assertTrue(cuts.isNotEmpty(), "expected generalized integer cover cut")
        val representatives = listOf(
            longArrayOf(2, 0, 0),
            longArrayOf(1, 1, 0),
            longArrayOf(0, 1, 1),
            longArrayOf(0, 0, 2),
        )
        for (cut in cuts) {
            val lpLhs = cut.cols.indices.sumOf { cut.coeffs[it] * primal[cut.cols[it]] }
            assertTrue(lpLhs > cut.rhs + 1e-6, "cut not violated at primal: $lpLhs <= ${cut.rhs}")
            for (point in representatives) {
                val lhs = cut.cols.indices.sumOf { cut.coeffs[it] * point[r.colVarId[cut.cols[it]]] }
                assertTrue(lhs <= cut.rhs, "cut violated at ${point.contentToString()}: $lhs > ${cut.rhs}")
            }
        }
    }

    @Test
    fun `shifted non-zero lower bound row should unshift cover cut soundly`() {
        // 3*x0 + 3*x1 + 2*x2 <= 12 with x_i ∈ [1, 2] <=> 3*y0 + 3*y1 + 2*y2 <= 4 (y_i = x_i - 1 ∈ {0, 1}).
        // Lifted cover: y0 + y1 + y2 <= 1 <=> x0 + x1 + x2 <= 4.
        val p = intProblem(
            Array(3) { IntDomain(1, 2) },
            Linear(intArrayOf(3, 3, 2), intArrayOf(0, 1, 2), LinearOp.LE, 12),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(intCoefficients = longArrayOf(-1, -1, -1))).build(session)
        val sol = requireNotNull(RevisedSimplex(r.model).solve())

        val cuts = KnapsackCoverSeparator().separate(CutContext(p, r, sol.primal, session))

        assertTrue(cuts.isNotEmpty())
        val cut = cuts.first()
        val lpLhs = cut.cols.indices.sumOf { cut.coeffs[it] * sol.primal[cut.cols[it]] }
        assertTrue(lpLhs > cut.rhs + 1e-6)
        for (point in listOf(longArrayOf(2, 1, 1), longArrayOf(1, 1, 2))) {
            val lhs = cut.cols.indices.sumOf { cut.coeffs[it] * point[r.colVarId[cut.cols[it]]] }
            assertTrue(lhs <= cut.rhs, "cut violated at ${point.contentToString()}: $lhs > ${cut.rhs}")
        }
    }

    @Test
    fun `generalized cover MIR should search beyond five distinct divisors when work allows`() {
        val weights = intArrayOf(17, 21, 14, 18, 39, 19)
        val p = intProblem(
            Array(6) { IntDomain(0, 10) },
            Linear(weights, IntArray(6) { it }, LinearOp.LE, 1174),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(intCoefficients = LongArray(6) { -1L })).build(session)
        val raw = doubleArrayOf(9.51, 8.005, 8.9, 9.01, 9.46, 9.91)
        val primal = DoubleArray(r.model.n)
        for (i in raw.indices) primal[r.intColOf[i]] = raw[i]

        val cuts = KnapsackCoverSeparator().separate(CutContext(p, r, primal, session))

        assertTrue(cuts.isNotEmpty(), "expected violated generalized MIR cut from sixth distinct divisor")
        val cut = cuts.first()
        val lpLhs = cut.cols.indices.sumOf { cut.coeffs[it] * primal[cut.cols[it]] }
        assertTrue(lpLhs > cut.rhs + 1e-6, "cut not violated at primal: $lpLhs <= ${cut.rhs}")
        for (point in listOf(longArrayOf(10, 4, 10, 10, 10, 10), longArrayOf(8, 10, 10, 10, 8, 10))) {
            val lhs = cut.cols.indices.sumOf { cut.coeffs[it] * point[r.colVarId[cut.cols[it]]] }
            assertTrue(lhs <= cut.rhs, "cut violated at feasible ${point.contentToString()}: $lhs > ${cut.rhs}")
        }
    }

    @Test
    fun `row with open variable lacking required global bound should emit no cover cut`() {
        // 3*x0 + 3*x1 - y <= 0 where y has no stated upper bound cannot validly relax y <= u.
        val p = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 4)),
            factors = listOf(Linear(intArrayOf(3, 3, -1), intArrayOf(0, 1, 2), LinearOp.LE, 0)),
            openIntHi = booleanArrayOf(false, false, true),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(intCoefficients = longArrayOf(-1, -1, 0))).build(session)
        val primal = DoubleArray(r.model.n)
        primal[r.intColOf[0]] = 0.75
        primal[r.intColOf[1]] = 0.75
        primal[r.intColOf[2]] = 4.5

        val cuts = KnapsackCoverSeparator().separate(CutContext(p, r, primal, session))

        assertTrue(cuts.isEmpty(), "expected no cut when negative-weight variable lacks a global upper bound")
    }
}
