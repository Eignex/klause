package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.RationalBasisLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration

class ExactBasisVerifyTest {
    @Test
    fun `a sparse rational core should certify primal and transpose within the same allowance`() {
        val n = 96
        val zero = ExactLpNumber.of(0L)
        val third = ExactLpNumber.of(BigFraction.ofLong(3L).reciprocal())
        val twoFifths = BigFraction.ofLong(2L) * BigFraction.ofLong(5L).reciprocal()
        val fixed = ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(zero)))
        val source = ExactLpModel(
            List(n) { j ->
                listOf(ExactLpEntry(j, third)) + if (j == 0) listOf(ExactLpEntry(n, ExactLpNumber.of(twoFifths)))
                else emptyList()
            },
            List(n) { third } + ExactLpNumber.of(BigFraction.ONE + twoFifths),
            List(n) { ExactLpColumn(ExactLpBounds()) } + List(n) { fixed } +
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero))),
            List(n + 1) { ExactLpRow() },
            ExactLpObjective(List(n) { ExactLpNumber.of(1L) } + List(n) { zero } + ExactLpNumber.of(5L)),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val basis = Basis(
            intArrayOf(2 * n) + IntArray(n) { n - 1 - it },
            Array(2 * n + 1) { if (it in n until 2 * n) VarStatus.FIXED else VarStatus.BASIC },
        )
        val limits = ExactBasisLimits(RationalBasisLimits(work = 50_000L, allocationBytes = 4L shl 20))

        val checked = verifyExactBasis(model, basis, limits = limits)

        assertEquals(List(n) { BigFraction.ONE }, checked.witness?.primal)
        assertEquals(BigFraction.ofLong(101L), checked.bound?.value)
        assertEquals(BigFraction.ofLong(-3L), checked.bound?.dualMultipliers?.first())
        assertTrue(checked.complementary)
    }

    @Test
    fun `primal verification should recover reordered logical seats under a bounded allowance`() {
        val model = LpBuilder().apply {
            addVar(0L, 10L)
            addRow(intArrayOf(0), longArrayOf(3L), Relation.EQ, 1L)
            for (row in 1 until 64) addRow(intArrayOf(0), longArrayOf(1L), Relation.LE, row.toLong())
        }.build(Sense.MINIMIZE)
        val headings = IntArray(64) { if (it == 63) 0 else it + 2 }
        val statuses = Array(65) { if (it == 1) VarStatus.FIXED else VarStatus.BASIC }
        val limits = ExactBasisLimits(RationalBasisLimits(work = 10_000L, allocationBytes = 1024L * 1024L))

        val result = verifyExactBasis(model, Basis(headings, statuses), primalOnly = true, limits = limits)

        assertEquals(listOf(BigFraction.ofLong(3).reciprocal()), assertNotNull(result.witness).primal)
        assertNull(result.metrics.decline)
        assertNull(result.bound)
        assertNull(result.conflict)
    }

    @Test
    fun `primal only verification should withhold objective and conflict authority`() {
        val model = LpBuilder().apply {
            addVar(0L, 10L, cost = 3L)
            addRow(intArrayOf(0), longArrayOf(3L), Relation.EQ, 1L)
        }.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(0), arrayOf(VarStatus.BASIC, VarStatus.FIXED))

        val result = verifyExactBasis(model, basis, primalOnly = true)

        assertEquals(listOf(BigFraction.ofLong(3).reciprocal()), assertNotNull(result.witness).primal)
        assertEquals(1, result.metrics.solves)
        assertNull(result.bound)
        assertNull(result.conflict)
        assertFalse(result.complementary)
    }

    @Test
    fun `transient entry stops should take precedence over structural rejection and permit retry`() {
        val model = LpBuilder().apply {
            addVar(0L, 1L)
            addRow(intArrayOf(0), longArrayOf(1L), Relation.EQ, 1L)
        }.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(0), arrayOf(VarStatus.BASIC, VarStatus.FIXED))
        val cache = ExactBasisCache()
        val cases = listOf(
            Triple(RationalBasisLimits(dimension = 0, work = 0L), ExecutionControl.Never, ExactBasisDecline.WORK),
            Triple(
                RationalBasisLimits(dimension = 0, time = Duration.ZERO),
                ExecutionControl.Never,
                ExactBasisDecline.TIME,
            ),
            Triple(RationalBasisLimits(dimension = 0), ExecutionControl { true }, ExactBasisDecline.CANCELLED),
        )
        for ((limit, cancellation, reason) in cases) {
            val stopped = verifyExactBasis(
                model,
                basis,
                cache = cache,
                limits = ExactBasisLimits(limit),
                cancellation = cancellation,
            )
            val retried = verifyExactBasis(model, basis, cache = cache)

            assertEquals(reason, stopped.metrics.decline)
            assertNull(stopped.witness)
            assertNotNull(retried.witness)
            assertNull(retried.metrics.decline)
        }
    }

    @Test
    fun `a reordered nonsymmetric basis should verify primal and true dual objective`() {
        val model = LpBuilder().apply {
            addVar(0L, 10L, cost = 3L)
            addVar(0L, 10L, cost = 4L)
            addRow(intArrayOf(0, 1), longArrayOf(2L, 1L), Relation.EQ, 4L)
            addRow(intArrayOf(0, 1), longArrayOf(1L, 3L), Relation.EQ, 7L)
        }.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(1, 0), arrayOf(VarStatus.BASIC, VarStatus.BASIC, VarStatus.FIXED, VarStatus.FIXED))

        val checked = verifyExactBasis(model, basis)

        assertEquals(listOf(1L, 2L).map(BigFraction::ofLong), checked.witness?.primal)
        assertEquals(BigFraction.ofLong(11L), checked.bound?.value)
        assertTrue(checked.complementary)
        assertEquals(1, checked.metrics.factoryCalls)
        assertEquals(2, checked.metrics.solves)
        assertNull(checked.metrics.decline)
    }

    @Test
    fun `verification should treat logical basic cost and source objective units as authoritative`() {
        val zero = ExactLpNumber.of(0L)
        val source = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, ExactLpNumber.of(2L)))),
            listOf(ExactLpNumber.of(10L)),
            listOf(
                ExactLpColumn(
                    ExactLpBounds(ExactLpSide(zero), ExactLpSide(ExactLpNumber.of(3L))),
                    origin = ExactLpNumber.of(4L),
                ),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero))),
            ),
            listOf(ExactLpRow()),
            ExactLpObjective(
                listOf(ExactLpNumber.of(5L), ExactLpNumber.of(2L)),
                constant = ExactLpNumber.of(7L),
                scale = ExactLpNumber.of(3L),
                externalConstant = ExactLpNumber.of(11L),
            ),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())

        val checked = verifyExactBasis(model, Basis(intArrayOf(1), arrayOf(VarStatus.AT_LOWER, VarStatus.BASIC)))

        assertEquals(listOf(BigFraction.ofLong(4L)), checked.witness?.primal)
        assertEquals(BigFraction.ofLong(20L), checked.witness?.objective)
        assertEquals(checked.witness?.objective, checked.bound?.value)
        assertTrue(checked.complementary)
    }

    @Test
    fun `free upper only and fixed nonbasic seats should contribute exact rhs`() {
        val zero = ExactLpNumber.of(0L)
        val three = ExactLpSide(ExactLpNumber.of(3L))
        val source = ExactLpModel(
            List(3) { listOf(ExactLpEntry(0, ExactLpNumber.of(1L))) },
            listOf(ExactLpNumber.of(5L)),
            listOf(
                ExactLpColumn(ExactLpBounds()),
                ExactLpColumn(ExactLpBounds(upper = ExactLpSide(ExactLpNumber.of(-2L)))),
                ExactLpColumn(ExactLpBounds(three, three)),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero))),
            ),
            listOf(ExactLpRow()),
            ExactLpObjective(List(4) { zero }),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val basis = Basis(intArrayOf(3), arrayOf(VarStatus.FREE, VarStatus.AT_UPPER, VarStatus.FIXED, VarStatus.BASIC))

        val checked = verifyExactBasis(model, basis)

        assertEquals(listOf(0L, -2L, 3L).map(BigFraction::ofLong), checked.witness?.primal)
        assertTrue(checked.complementary)
    }

    @Test
    fun `a near singular source beyond Long should restart without rounded coefficients`() {
        val large = BigFraction.of(BIG_ONE shl 140, BIG_ONE)
        val one = BigFraction.ONE
        val zero = ExactLpNumber.of(0L)
        val fixed = ExactLpBounds(ExactLpSide(zero), ExactLpSide(zero))
        val source = ExactLpModel(
            listOf(
                listOf(ExactLpEntry(0, ExactLpNumber.of(large)), ExactLpEntry(1, ExactLpNumber.of(large - one))),
                listOf(ExactLpEntry(0, ExactLpNumber.of(large + one)), ExactLpEntry(1, ExactLpNumber.of(large))),
            ),
            listOf(ExactLpNumber.of(large + large + one), ExactLpNumber.of(large + large - one)),
            listOf(
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(ExactLpNumber.of(2L)))),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(ExactLpNumber.of(2L)))),
                ExactLpColumn(fixed),
                ExactLpColumn(fixed),
            ),
            List(2) { ExactLpRow() },
            ExactLpObjective(listOf(ExactLpNumber.of(1L), ExactLpNumber.of(1L), zero, zero)),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val basis = Basis(intArrayOf(1, 0), arrayOf(VarStatus.BASIC, VarStatus.BASIC, VarStatus.FIXED, VarStatus.FIXED))

        val checked = verifyExactBasis(model, basis)

        assertEquals(listOf(one, one), checked.witness?.primal)
        assertEquals(BigFraction.ofLong(2L), checked.bound?.value)
        assertTrue(checked.complementary)
        assertTrue(checked.metrics.restarts > 0)
        assertTrue(checked.metrics.builds >= 2)
    }

    @Test
    fun `BTRAN with nonzero free column residue should not prove infeasibility`() {
        val zero = ExactLpNumber.of(0L)
        val source = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, ExactLpNumber.of(1L)))),
            listOf(ExactLpNumber.of(2L)),
            listOf(ExactLpColumn(ExactLpBounds()), ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))),
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(zero, zero)),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())

        val checked = verifyExactBasis(
            model,
            Basis(intArrayOf(0), arrayOf(VarStatus.BASIC, VarStatus.AT_LOWER)),
            rayRow = 0,
        )

        assertNull(checked.conflict)
        assertNull(checked.integerRay)
        assertEquals(ExactBasisDecline.CANDIDATE, checked.metrics.decline)
        assertNull(checked.singularRank)
    }

    @Test
    fun `bound status rhs and cost edits should reuse factors and recompute proofs`() {
        val model = LpBuilder().apply {
            addVar(0L, 10L, cost = 1L)
            addVar(0L, 2L)
            addRow(intArrayOf(0, 1), longArrayOf(1L, 1L), Relation.EQ, 5L)
        }.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(0), arrayOf(VarStatus.BASIC, VarStatus.AT_UPPER, VarStatus.FIXED))
        val cache = ExactBasisCache()
        val first = verifyExactBasis(model, basis, cache = cache)
        assertEquals(BigFraction.ofLong(3L), first.witness?.objective)
        assertEquals(1, first.metrics.factoryCalls)

        model.upper[1] = 1L
        model.rhs[0] = 7L
        model.cost[0] = 2L
        basis.status[1] = VarStatus.AT_LOWER
        val changed = verifyExactBasis(model, basis, cache = cache)

        assertEquals(listOf(7L, 0L).map(BigFraction::ofLong), changed.witness?.primal)
        assertEquals(BigFraction.ofLong(14L), changed.witness?.objective)
        assertEquals(BigFraction.ofLong(12L), changed.bound?.value)
        assertFalse(changed.complementary)
        assertEquals(1, changed.metrics.reuse)
        assertEquals(0, changed.metrics.factoryCalls)
        assertEquals(0, changed.metrics.builds)
        assertEquals(BigFraction.ofLong(3L), first.witness?.objective)
    }

    @Test
    fun `a mutated integer matrix or reordered headings should not reuse factors`() {
        val model = LpBuilder().apply {
            repeat(2) { addVar(0L, 2L) }
            addRow(intArrayOf(0), longArrayOf(1L), Relation.EQ, 1L)
            addRow(intArrayOf(1), longArrayOf(1L), Relation.EQ, 1L)
        }.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(0, 1), arrayOf(VarStatus.BASIC, VarStatus.BASIC, VarStatus.FIXED, VarStatus.FIXED))
        val cache = ExactBasisCache()
        assertNotNull(verifyExactBasis(model, basis, cache = cache).witness)
        model.csc.colVal[0] = 2L

        val changed = verifyExactBasis(model, basis, cache = cache)
        val reordered = verifyExactBasis(
            model,
            Basis(intArrayOf(1, 0), basis.status),
            cache = cache,
        )

        assertEquals(BigFraction.ofDouble(0.5), changed.witness?.primal?.first())
        assertEquals(changed.witness?.primal, reordered.witness?.primal)
        assertEquals(1, changed.metrics.factoryCalls)
        assertEquals(1, reordered.metrics.factoryCalls)
    }

    @Test
    fun `exact singularity should remain distinct from failed resource attempts`() {
        val model = LpBuilder().apply {
            repeat(2) { addVar(0L, 2L) }
            repeat(2) { addRow(intArrayOf(0, 1), longArrayOf(1L, 1L), Relation.EQ, 1L) }
        }.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(0, 1), arrayOf(VarStatus.BASIC, VarStatus.BASIC, VarStatus.FIXED, VarStatus.FIXED))
        val cache = ExactBasisCache()

        val singular = verifyExactBasis(model, basis, cache = cache)
        val limited = verifyExactBasis(
            model,
            basis,
            cache = cache,
            limits = ExactBasisLimits(RationalBasisLimits(fill = 0)),
        )
        val retried = verifyExactBasis(
            model,
            basis,
            cache = cache,
            limits = ExactBasisLimits(RationalBasisLimits(fill = 0)),
        )

        assertEquals(1, singular.singularRank)
        assertEquals(ExactBasisDecline.SINGULAR, singular.metrics.decline)
        for (declined in listOf(limited, retried)) {
            assertNull(declined.singularRank)
            assertEquals(ExactBasisDecline.FILL, declined.metrics.decline)
            assertEquals(1, declined.metrics.factoryCalls)
            assertEquals(1, declined.metrics.builds)
            assertTrue(declined.metrics.work > 0L)
        }
    }

    @Test
    fun `dimension work time and cancellation declines should publish no proof`() {
        val model = LpBuilder().apply {
            addVar(0L, 1L)
            addRow(intArrayOf(0), longArrayOf(1L), Relation.EQ, 1L)
        }.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(0), arrayOf(VarStatus.BASIC, VarStatus.FIXED))
        val variants = listOf(
            RationalBasisLimits(dimension = 0) to ExactBasisDecline.DIMENSION,
            RationalBasisLimits(work = 0L) to ExactBasisDecline.WORK,
            RationalBasisLimits(time = Duration.ZERO) to ExactBasisDecline.TIME,
            RationalBasisLimits(allocationBytes = 0L) to ExactBasisDecline.MEMORY,
        )
        for ((limits, reason) in variants) {
            val checked = verifyExactBasis(model, basis, limits = ExactBasisLimits(limits))
            assertNull(checked.witness)
            assertNull(checked.bound)
            assertNull(checked.singularRank)
            assertEquals(reason, checked.metrics.decline)
        }
        val cancelled = verifyExactBasis(model, basis, cancellation = ExecutionControl { true })
        assertEquals(ExactBasisDecline.CANCELLED, cancelled.metrics.decline)
        assertNull(cancelled.witness)
    }

    @Test
    fun `cancellation at publication should retain work and withhold checked claims`() {
        val model = LpBuilder().apply {
            addVar(0L, 1L, cost = 1L)
            addRow(intArrayOf(0), longArrayOf(1L), Relation.EQ, 1L)
        }.build(Sense.MINIMIZE)
        val basis = Basis(intArrayOf(0), arrayOf(VarStatus.BASIC, VarStatus.FIXED))
        var polls = 0
        val countPoll = ExecutionControl {
            polls++
            false
        }
        val completed = verifyExactBasis(model, basis, cancellation = countPoll)
        var remaining = polls

        val stopped = verifyExactBasis(model, basis, cancellation = ExecutionControl { --remaining == 0 })

        assertTrue(completed.complementary)
        assertEquals(ExactBasisDecline.CANCELLED, stopped.metrics.decline)
        assertEquals(completed.metrics.work, stopped.metrics.work)
        assertNull(stopped.witness)
        assertNull(stopped.bound)
        assertFalse(stopped.complementary)
    }

    @Test
    fun `logical support should retain local row premises even with zero dual`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val premises = ExactLpPremises(emptyList(), listOf(17))
        val source = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, one))),
            listOf(one),
            listOf(
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(one))),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero))),
            ),
            listOf(ExactLpRow(global = false, premises = premises)),
            ExactLpObjective(listOf(zero, one)),
        )
        val state = LpExactState(source)
        val checked = verifyExactBasis(
            assertNotNull(state.toWorkingModel()),
            Basis(intArrayOf(0), arrayOf(VarStatus.BASIC, VarStatus.AT_LOWER)),
        )

        val support = assertNotNull(checked.bound?.support)
        assertEquals(state, support.state)
        assertEquals(listOf(0), support.rows.map { it.first })
        assertEquals(premises, support.rows.single().second.premises)
        assertEquals(listOf(1), support.sides.map { it.column })
        assertTrue(checked.complementary)
    }

    @Test
    fun `a strict selected side should prove contradiction with zero surplus`() {
        val zero = ExactLpNumber.of(0L)
        val source = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, ExactLpNumber.of(1L)))),
            listOf(zero),
            listOf(
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero, strict = true))),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero))),
            ),
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(zero, zero)),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val checked = verifyExactBasis(
            model,
            Basis(intArrayOf(1), arrayOf(VarStatus.AT_LOWER, VarStatus.BASIC)),
            rayRow = 0,
        )

        assertTrue(checkedLpConflict(model, assertNotNull(checked.conflict)))
        assertTrue(assertNotNull(checked.conflictSupport).sides.any { it.side.strict })
        assertNull(checked.witness)
    }

    @Test
    fun `repair requests should reject stale authority and invalidate only matching owner state`() {
        val model = LpBuilder().apply {
            addVar(0L, 2L, cost = 1L)
            addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 1L)
        }.build(Sense.MINIMIZE)
        val foreign = LpBuilder().apply {
            addVar(0L, 2L, cost = 1L)
            addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 2L)
        }.build(Sense.MINIMIZE)
        RevisedSimplex(model).use { solver ->
            val result = assertNotNull(solver.solve())
            assertEquals(1, verifyExactBasis(model, result.basis, cache = solver.exactBasisCache).metrics.factoryCalls)
            assertFalse(solver.rejectSingularBasis(foreign, result.basis))
            assertEquals(1, verifyExactBasis(model, result.basis, cache = solver.exactBasisCache).metrics.reuse)

            assertTrue(solver.rejectSingularBasis(model, result.basis))
            assertNull(solver.resolveBounds())
            val verified = verifyExactBasis(model, result.basis, cache = solver.exactBasisCache)

            assertFalse(solver.lastWarmStarted)
            assertEquals(1, verified.metrics.factoryCalls)
            assertEquals(BigFraction.ONE, verified.bound?.value)
        }
    }

    @Test
    fun `a basis proof should not bypass a disabled basis acceptance policy`() {
        val model = LpBuilder().apply {
            addVar(0L, 3L, cost = 1L)
            addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 2L)
        }.build(Sense.MINIMIZE)
        val hint = FloatLpResult(
            Basis(intArrayOf(1), arrayOf(VarStatus.AT_LOWER, VarStatus.BASIC)),
            0.0,
            doubleArrayOf(Double.NaN),
            doubleArrayOf(0.0),
        )
        val policy = LpCertificationPolicy { certifier, success -> certifier != LpCertifier.EXACT_BASIS && success }

        val result = newLpSolver(model).use { certifyLpResult(model, it, hint, policy = policy) }

        assertEquals(LpVerdict.INDETERMINATE, result.verdict)
        assertNull(result.bound)
        assertEquals(1, result.basisVerification?.factoryCalls)
    }
}
