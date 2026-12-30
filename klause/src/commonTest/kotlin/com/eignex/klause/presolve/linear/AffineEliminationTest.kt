package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Table
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveContext
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.presolve.checkPassRoundTrip
import com.eignex.klause.presolve.forEachBoxPoint
import com.eignex.klause.presolve.isFeasible
import com.eignex.klause.presolve.row
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.validation.verifyCapturedRealTolerance
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class AffineEliminationTest {
    private val affineOnce = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1)

    @Test
    fun `source affine elimination should carry the declared pivot endpoints`() {
        val source = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(1, 3), IntDomain(0, 4)),
            factors = listOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0)),
            modelBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(4, 4), openLo = null, openHi = null),
        )

        val res = Presolver.runSource(source, affineOnce, PresolveContext(objectiveIntCoeffs = mapOf(1 to 1L)))
        val reduced = res.problem.bake()

        assertTrue(res.passesFired.isNotEmpty())
        assertTrue(res.problem.factors.none { it is Linear && it.op == LinearOp.EQ })
        assertEquals(IntDomain(1, 3), reduced.rootIntDomain(1))
    }

    @Test
    fun `a definition should stay when a comparison clause reads its variable`() {
        val source = Problem(0, 2, Array(2) { IntDomain(-4, 4) }, listOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 2),
            ComparisonClause(intArrayOf(0), arrayOf(LinearOp.NE), longArrayOf(0)),
        ))

        val res = Presolver.runSource(source, affineOnce, PresolveContext(objectiveIntCoeffs = mapOf(1 to 1L)))

        assertTrue(res.passesFired.isEmpty())
    }

    @Test
    fun `a conditional equality should not supply an asserted affine pivot`() {
        val source = Problem(1, 2, Array(2) { IntDomain(0, 4) },
            listOf(Linear.reified(Lit.make(0, true), intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 1)))

        val res = Presolver.runSource(source, affineOnce)

        assertTrue(res.passesFired.isEmpty())
    }

    @Test
    fun `unnegatable affine constants should retain their source equality`() {
        for ((coefficients, bound) in listOf(
            longArrayOf(1, -1) to Long.MIN_VALUE,
            longArrayOf(1, Long.MIN_VALUE) to 0L,
        )) {
            val source = Problem(0, 2, arrayOf(IntDomain(Long.MIN_VALUE, Long.MIN_VALUE + 1), IntDomain(0, 1)),
                listOf(Linear(coefficients, intArrayOf(0, 1), LinearOp.EQ, bound)))

            val res = Presolver.runSource(source, affineOnce)

            assertTrue(res.passesFired.isEmpty())
        }
    }

    @Test
    fun `overflowing carried bounds should retain the source definition`() {
        val source = Problem(0, 2, arrayOf(IntDomain(-2, 0), IntDomain(Long.MIN_VALUE, -Long.MAX_VALUE)),
            listOf(Linear(longArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, Long.MAX_VALUE)))

        val res = Presolver.runSource(source, affineOnce, PresolveContext(objectiveIntCoeffs = mapOf(1 to 1L)))

        assertTrue(res.passesFired.isEmpty())
    }

    @Test
    fun `wide residue intermediates should not exclude representable source values`() {
        val source = Problem(0, 2, arrayOf(IntDomain(0, Long.MAX_VALUE), IntDomain(-1, 1)),
            listOf(Linear(longArrayOf(2, Long.MAX_VALUE), intArrayOf(0, 1), LinearOp.EQ, Long.MAX_VALUE)))

        val res = Presolver.run(source.bake(), affineOnce)

        assertTrue(res.passesFired.isEmpty())
    }

    @Test
    fun `affine elimination should fold declared rows and reconstruct a feasible assignment`() {
        val rows = listOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 1),
            Linear(intArrayOf(2, 1), intArrayOf(0, 1), LinearOp.LE, 7),
        )
        val factors = rows.map { object : Factor by it, Propagator by it.propagatorProjection() {} }
        val model = Problem(0, 2, Array(2) { IntDomain(0, 3) }, factors)

        checkRoundTrip("declared rows", model, expectEliminated = true, expectSat = true)
    }

    private fun checkRoundTrip(name: String, original: Problem, expectEliminated: Boolean, expectSat: Boolean) =
        checkPassRoundTrip("affine", name, original, expectEliminated, expectSat)

    private fun checkFeasibleSetPreserved(name: String, original: Problem) {
        val baked = original.bake()
        val res = Presolver.run(baked, affineOnce)
        assertTrue(res.passesFired.isNotEmpty(), "$name: expected an elimination")
        val reduced = res.problem
        val reconstruct = res.reconstruct
        val origFeasible = feasibleSet(original)
        val reconstructed = HashSet<List<Long>>()
        forEachBoxPoint(reduced.rootIntDomains()) { assign ->
            if (isFeasible(reduced, Sample(BooleanArray(0), assign))) {
                val full = reconstruct(Sample(BooleanArray(0), assign.copyOf()))
                assertTrue(isFeasible(original, full), "$name: reconstructed $full infeasible in original")
                reconstructed.add(full.ints.toList())
            }
        }
        assertEquals(origFeasible, reconstructed, "$name: feasible set not preserved")
    }

    private fun feasibleSet(problem: Problem): Set<List<Long>> {
        val out = HashSet<List<Long>>()
        forEachBoxPoint(problem.finiteIntDomains()) { assign ->
            if (isFeasible(problem, Sample(BooleanArray(0), assign))) out.add(assign.toList())
        }
        return out
    }

    @Test
    fun `a holed pivot with one partner should keep only partner values that rebuild onto its domain`() {
        val problem = intProblem(
            arrayOf(IntDomain(3, 7).excludeValues(longArrayOf(4, 5, 6))!!, IntDomain(1, 3), IntDomain(0, 1)),
            Linear(intArrayOf(1, -2), intArrayOf(0, 1), LinearOp.EQ, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 4),
        )
        checkFeasibleSetPreserved("holed pivot, one partner", problem)
    }

    @Test
    fun `a holed pivot with several partners should stay in the model`() {
        val problem = intProblem(
            Linear(intArrayOf(1, -1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
            IntDomain(0, 4).excludeValues(longArrayOf(1, 2, 3))!!,
            IntDomain(0, 2),
            IntDomain(0, 2),
        )
        checkFeasibleSetPreserved("holed pivot, two partners", problem)
    }

    @Test
    fun `affine elimination should fold a substitution whose product coefficient exceeds Int range`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 300000), IntDomain(0, 2)),
            Linear(intArrayOf(1, -100000), intArrayOf(0, 1), LinearOp.EQ, 0),
            Linear(intArrayOf(100000, 1), intArrayOf(0, 1), LinearOp.LE, 500000),
        )
        checkRoundTrip("wide fold", problem, expectEliminated = true, expectSat = true)
    }

    @Test
    fun `affine elimination should skip a fold whose product coefficient would overflow Long`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 10_000_000_000L), IntDomain(0, 2)),
            Linear(longArrayOf(1, -5_000_000_000L), intArrayOf(0, 1), LinearOp.EQ, 0),
            Linear(longArrayOf(5_000_000_000L, 1), intArrayOf(0, 1), LinearOp.LE, 10_000_000_000L),
        )
        checkRoundTrip("long-overflow fold", problem, expectEliminated = false, expectSat = true)
    }

    @Test
    fun `an equation whose vars both appear in a non-linear factor should not be eliminated`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 5), IntDomain(0, 3), IntDomain(0, 5)),
            Linear(intArrayOf(1, -2), intArrayOf(0, 1), LinearOp.EQ, 1),
            AllDifferent(intArrayOf(0, 1, 2)),
        )
        checkRoundTrip("vars-in-global", problem, expectEliminated = false, expectSat = true)
    }

    @Test
    fun `an alias x = y should be substituted out of a non-linear factor`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            AllDifferent(intArrayOf(0, 2)),
        )
        checkRoundTrip("alias-into-global", problem, expectEliminated = true, expectSat = true)
    }

    @Test
    fun `an affine definition should translate the entries of a table that reads it`() {
        val problem = intProblem(
            arrayOf(IntDomain(1, 3), IntDomain(0, 2), IntDomain(0, 2)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 1),
            Table(intArrayOf(0, 2), longArrayOf(1, 0, 2, 1, 3, 2)),
        )
        checkRoundTrip("offset-into-table", problem, expectEliminated = true, expectSat = true)
    }

    @Test
    fun `chained aliases should coalesce reified terms on the surviving column`() {
        val source = Problem(2, 3, Array(3) { IntDomain(0, 4) }, listOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            Linear(intArrayOf(1, -1), intArrayOf(1, 2), LinearOp.EQ, 0),
            Linear.reified(Lit.make(1, true), intArrayOf(1, 2), intArrayOf(0, 1), LinearOp.LE, 6),
        ))
        val expected = Linear.reified(Lit.make(1, true), intArrayOf(3), intArrayOf(2), LinearOp.LE, 6)

        val res = Presolver.run(source.bake(), affineOnce, PresolveContext(objectiveIntCoeffs = mapOf(2 to 1L)))

        assertEquals(expected.structuralKey(), res.problem.factors.single().structuralKey())
    }

    @Test
    fun `an alias should stay when remapping its linear row would overflow`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            Linear(longArrayOf(Long.MAX_VALUE, Long.MAX_VALUE), intArrayOf(0, 1), LinearOp.LE, Long.MAX_VALUE),
        )

        assertTrue(
            Presolver.run(problem.bake(), affineOnce)
                .passesFired.isEmpty(),
        )
    }

    @Test
    fun `a scaled element index should not be affine-substituted`() {
        val problem = intProblem(
            arrayOf(IntDomain(1, 3), IntDomain(5, 7), IntDomain(0, 1)),
            Linear(intArrayOf(1, -2), intArrayOf(0, 2), LinearOp.EQ, 1),
            Linear(intArrayOf(1), intArrayOf(2), LinearOp.LE, 1), // keeps the residue pass from acting
            Element(idx = 0, result = 1, arr = longArrayOf(5, 6, 7), arrIsVars = false, indexOffset = 1),
        )
        checkRoundTrip("element-scaled-index", problem, expectEliminated = false, expectSat = true)
    }

    @Test
    fun `chained eliminations should reconstruct correctly`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 20), IntDomain(0, 10), IntDomain(0, 4)),
            Linear(intArrayOf(1, -2), intArrayOf(0, 1), LinearOp.EQ, 1),
            Linear(intArrayOf(1, -1), intArrayOf(1, 2), LinearOp.EQ, 1),
        )
        checkRoundTrip("chain", problem, expectEliminated = true, expectSat = true)
    }

    @Test
    fun `a contained non-unit pivot that does not divide a partner should not be eliminated`() {
        val problem = intProblem(
            Linear(intArrayOf(2, 4, 3), intArrayOf(0, 1, 2), LinearOp.EQ, 8),
            IntDomain(0, 6), IntDomain(0, 3), IntDomain(0, 3),
        )
        checkRoundTrip("nonunit-partner-indivisible", problem, expectEliminated = false, expectSat = true)
    }

    @Test
    fun `a contained non-unit pivot that does not divide the bound should not be eliminated`() {
        val problem = intProblem(
            Linear(intArrayOf(2, -4, -6), intArrayOf(0, 1, 2), LinearOp.EQ, 7),
            IntDomain(0, 20), IntDomain(0, 3), IntDomain(0, 3),
        )
        checkRoundTrip("nonunit-bound-indivisible", problem, expectEliminated = false, expectSat = false)
    }

    @Test
    fun `a non-unit pivot should not be eliminated when neither equation var is contained`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 12), IntDomain(0, 3), IntDomain(0, 12)),
            Linear(intArrayOf(2, -4), intArrayOf(0, 1), LinearOp.EQ, 8),
            AllDifferent(intArrayOf(0, 1, 2)),
        )
        checkRoundTrip("nonunit-not-contained", problem, expectEliminated = false, expectSat = true)
    }

    @Test
    fun `a non-unit pivot in the objective should not be eliminated`() {
        val problem = intProblem(
            Linear(intArrayOf(2, -4, -6), intArrayOf(0, 1, 2), LinearOp.EQ, 8),
            IntDomain(0, 20), IntDomain(0, 3), IntDomain(0, 3),
        )
        val res = Presolver.run(
            problem.bake(),
            affineOnce,
            PresolveContext(objectiveIntCoeffs = mapOf(0 to 1L)),
        )
        assertTrue(res.passesFired.isEmpty())
    }

    @Test
    fun `a non-unit doubleton should be eliminated via residue-class restriction`() {
        val problem = intProblem(
            Linear(intArrayOf(2, 3), intArrayOf(0, 1), LinearOp.EQ, 12),
            IntDomain(0, 6), IntDomain(0, 4),
        )
        checkRoundTrip("residue", problem, expectEliminated = true, expectSat = true)
        checkFeasibleSetPreserved("residue", problem)
    }

    @Test
    fun `a zero pivot coefficient should never be used as a divisor`() {
        val problem = intProblem(
            Linear(intArrayOf(0, -2), intArrayOf(0, 1), LinearOp.EQ, 1),
            IntDomain(0, 5), IntDomain(0, 3),
        )
        checkRoundTrip("zero-pivot", problem, expectEliminated = false, expectSat = false)
    }

    @Test
    fun `a column with declared holes should never be a pivot`() {
        // y is an objective column, so x is the only pivot the equality offers.
        val problem = intProblem(
            arrayOf(IntDomain(0, 4).excludeValues(longArrayOf(1, 2, 3))!!, IntDomain(0, 10)),
            row(0 to 1L, 1 to -1L, op = LinearOp.EQ, bound = 1L),
            row(0 to 1L, 1 to 1L, op = LinearOp.LE, bound = 9L),
        )

        val res = Presolver.runSource(problem, affineOnce, PresolveContext(objectiveIntCoeffs = mapOf(1 to 1L)))

        assertTrue(res.passesFired.isEmpty())
    }

    @Test
    fun `affine elimination should fold beyond old fill-in cap when funded by presolve budget`() {
        // 500 independent 3-variable equalities each with 2 target readers yield > 2000 nonzeros of fill-in.
        val blocks = 450
        val n = blocks * 4
        val factors = ArrayList<Factor>(blocks * 3)
        for (b in 0 until blocks) {
            val base = b * 4
            factors.add(
                Linear(intArrayOf(1, -1, -1, -1), intArrayOf(base, base + 1, base + 2, base + 3), LinearOp.EQ, 0),
            )
            factors.add(Linear(intArrayOf(1, 1), intArrayOf(base, base + 1), LinearOp.LE, 5))
            factors.add(Linear(intArrayOf(1, 1), intArrayOf(base, base + 2), LinearOp.LE, 5))
            factors.add(Linear(intArrayOf(1, 1), intArrayOf(base, base + 3), LinearOp.LE, 5))
        }
        val problem = Problem(0, n, Array(n) { IntDomain(0, 4) }, factors)

        val res = Presolver.runSource(problem, affineOnce)

        assertTrue(res.passesFired.isNotEmpty())
        assertTrue(res.problem.factors.none { it is Linear && it.op == LinearOp.EQ })
    }

    @Test
    fun `a holed pivot should intersect partner holes with post-fold tightened bounds`() {
        val even = IntDomain(0, 10).excludeValues(longArrayOf(1, 3, 5, 7, 9))!!
        val problem = intProblem(
            arrayOf(even, IntDomain(0, 10)),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 10),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
        )

        checkFeasibleSetPreserved("holed pivot post-fold bounds", problem)
    }

    @Test
    fun `a holed pivot whose post-fold bounds exclude every partner value should refute`() {
        val even = IntDomain(0, 10).excludeValues(longArrayOf(1, 3, 5, 7, 9))!!
        val problem = intProblem(
            arrayOf(even, IntDomain(0, 10)),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 10),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.GE, 0),
        )

        val res = Presolver.run(problem.bake(), affineOnce)

        assertTrue(res.infeasible)
    }

    @Test
    fun `a holed pivot should preserve interior holes carved during folding`() {
        val even = IntDomain(0, 10).excludeValues(longArrayOf(1, 3, 5, 7, 9))!!
        val problem = intProblem(
            arrayOf(even, IntDomain(0, 10)),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 10),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.NE, -2),
        )

        checkFeasibleSetPreserved("holed pivot post-fold hole", problem)
    }

    @Test
    fun `integer alias should not merge floating terms whose binary64 sum rounds`() {
        val tiny = 1.0 / (1L shl 54).toDouble()
        val problem = intProblem(
            arrayOf(IntDomain(-1, 1), IntDomain(-1, 1)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            Linear(intArrayOf(0, 1), doubleArrayOf(1.0, tiny), intArrayOf(), doubleArrayOf(), LinearOp.GE, 1.0, true),
        )

        val res = Presolver.runSource(problem, affineOnce)

        assertFalse(res.infeasible)
        assertTrue(res.passesFired.isEmpty())
    }

    @Test
    fun `residue elimination should finish many disjoint doubletons within a linear work budget`() {
        val count = 2_000
        val domains = Array(2 * count) { if (it % 2 == 0) IntDomain(0, 3) else IntDomain(0, 2) }
        val factors = Array<Factor>(count) { i ->
            Linear(intArrayOf(2, 3), intArrayOf(2 * i, 2 * i + 1), LinearOp.EQ, 6)
        }
        val problem = Problem(0, 2 * count, domains, factors)
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 2_000_000L }, WorkMeter { work += it })

        val res = Presolver.run(problem.bake(), affineOnce, cancellation = control)

        assertFalse(res.infeasible)
        assertTrue(res.problem.factors.isEmpty())
        val lifted = res.reconstruct(Sample(booleanArrayOf(), LongArray(2 * count) { 0L }))
        for (i in 0 until count) {
            assertEquals(6L, 2L * lifted.intValue(2 * i) + 3L * lifted.intValue(2 * i + 1))
        }
    }

    @Test
    fun `residue elimination should recheck earlier doubletons freed by a later elimination`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 2), IntDomain(0, 2)),
            Linear(intArrayOf(2, 3), intArrayOf(1, 2), LinearOp.EQ, 6),
            Linear(intArrayOf(2, 3), intArrayOf(0, 1), LinearOp.EQ, 6),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.LE, 4),
        )

        val res = Presolver.run(problem.bake(), affineOnce)

        assertFalse(res.infeasible)
        assertTrue(res.problem.factors.none { it is Linear && it.op == LinearOp.EQ })
        val lifted = res.reconstruct(Sample(booleanArrayOf(), longArrayOf(0L, 0L, 2L, 0L)))
        assertEquals(6L, 2L * lifted.intValue(0) + 3L * lifted.intValue(1))
        assertEquals(6L, 2L * lifted.intValue(1) + 3L * lifted.intValue(2))
    }

    private fun wideToleranceFoldProblem(): Problem = intProblem(
        arrayOf(IntDomain(0, 5000), IntDomain(0, 1), IntDomain(0, 1)),
        Linear(longArrayOf(1L, -5000L), intArrayOf(0, 1), LinearOp.EQ, 0L),
        Linear(longArrayOf(5000L, 1L), intArrayOf(0, 2), LinearOp.LE, 24_999_999L),
    ).withSourceSemantics(mpsSemantics.resolve())

    private fun assertWideToleranceFoldRejected(source: Problem, reduced: Problem) {
        val policy = assertNotNull(source.semantics.effective.feasibilityTolerance)
        val invalid = Sample(booleanArrayOf(), longArrayOf(5000L, 1L, 0L))
        assertIs<Verification.Rejected>(
            verifyCapturedRealTolerance(source, invalid, policy, ExecutionControl.Never),
        )
        assertIs<Verification.Rejected>(
            verifyCapturedRealTolerance(reduced, invalid, policy, ExecutionControl.Never),
        )
    }

    @Test
    fun `source affine elimination should skip a fold that widens row tolerance scale`() {
        val problem = wideToleranceFoldProblem()
        assertWideToleranceFoldRejected(problem, Presolver.runSource(problem, affineOnce).problem)
    }

    @Test
    fun `finite affine elimination should skip a fold that widens row tolerance scale`() {
        val problem = wideToleranceFoldProblem()
        assertWideToleranceFoldRejected(problem, Presolver.run(problem.bake(), affineOnce).problem)
    }
}
