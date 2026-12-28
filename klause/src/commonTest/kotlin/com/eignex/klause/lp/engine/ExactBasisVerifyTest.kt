package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.RationalBasisLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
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
        val fixed = exactColumn(0L, 0L)
        val source = ExactLpModel(
            List(n) { j ->
                listOf(ExactLpEntry(j, third)) + if (j == 0) listOf(ExactLpEntry(n, ExactLpNumber.of(twoFifths)))
                else emptyList()
            },
            List(n) { third } + ExactLpNumber.of(BigFraction.ONE + twoFifths),
            List(n) { exactColumn() } + List(n) { fixed } +
                exactColumn(0L),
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
    fun `transient entry stops should take precedence over structural rejection and permit retry`() {
        val model = singleRowLp(longArrayOf(1L), Relation.EQ, 1L) { addVar(0L, 1L) }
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
        val source = exactModel(
            listOf(
                ExactLpColumn(
                    ExactLpBounds(ExactLpSide(zero), ExactLpSide(ExactLpNumber.of(3L))), origin = ExactLpNumber.of(4L),
                ),
                exactColumn(0L),
            ),
            matrix = listOf(exactEntries(2L)),
            rhs = longArrayOf(10L),
            objective = ExactLpObjective(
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
        val three = ExactLpSide(ExactLpNumber.of(3L))
        val source = exactModel(
            listOf(
                exactColumn(), exactColumn(upper = -2L), ExactLpColumn(ExactLpBounds(three, three)), exactColumn(0L),
            ),
            matrix = List(3) { exactEntries(1L) },
            rhs = longArrayOf(5L),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val basis = Basis(intArrayOf(3), arrayOf(VarStatus.FREE, VarStatus.AT_UPPER, VarStatus.FIXED, VarStatus.BASIC))

        val checked = verifyExactBasis(model, basis)

        assertEquals(listOf(0L, -2L, 3L).map(BigFraction::ofLong), checked.witness?.primal)
        assertTrue(checked.complementary)
    }

    @Test
    fun `a near singular source beyond Long should verify directly without rounded coefficients`() {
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
            listOf(exactColumn(0L, 2L), exactColumn(0L, 2L), ExactLpColumn(fixed), ExactLpColumn(fixed)),
            List(2) { ExactLpRow() },
            ExactLpObjective(listOf(ExactLpNumber.of(1L), ExactLpNumber.of(1L), zero, zero)),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val basis = Basis(intArrayOf(1, 0), arrayOf(VarStatus.BASIC, VarStatus.BASIC, VarStatus.FIXED, VarStatus.FIXED))

        val checked = verifyExactBasis(model, basis)

        assertEquals(listOf(one, one), checked.witness?.primal)
        assertEquals(BigFraction.ofLong(2L), checked.bound?.value)
        assertTrue(checked.complementary)
        assertEquals(0, checked.metrics.restarts)
        assertEquals(1, checked.metrics.builds)
    }

    @Test
    fun `BTRAN with nonzero free column residue should not prove infeasibility`() {
        val source = exactModel(
            listOf(exactColumn(), exactColumn(0L)), matrix = listOf(exactEntries(1L)), rhs = longArrayOf(2L),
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
        val model = singleRowLp(longArrayOf(1L, 1L), Relation.EQ, 5L) {
            addVar(0L, 10L, cost = 1L)
            addVar(0L, 2L)
        }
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
        val model = singleRowLp(longArrayOf(1L), Relation.EQ, 1L) { addVar(0L, 1L) }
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
        val model = singleRowLp(longArrayOf(1L), Relation.EQ, 1L) { addVar(0L, 1L, cost = 1L) }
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
        val premises = ExactLpPremises(emptyList(), listOf(17))
        val source = exactModel(
            listOf(exactColumn(0L, 1L), exactColumn(0L)),
            matrix = listOf(exactEntries(1L)),
            rhs = longArrayOf(1L),
            rows = listOf(ExactLpRow(global = false, premises = premises)),
            costs = longArrayOf(0L, 1L),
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
        val source = exactModel(
            listOf(ExactLpColumn(ExactLpBounds(ExactLpSide(zero, strict = true))), exactColumn(0L)),
            matrix = listOf(exactEntries(1L)),
            rhs = longArrayOf(0L),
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
        val model = singleRowLp(longArrayOf(1L), Relation.GE, 1L) { addVar(0L, 2L, cost = 1L) }
        val foreign = singleRowLp(longArrayOf(1L), Relation.GE, 2L) { addVar(0L, 2L, cost = 1L) }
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
    fun `primal only verification should decline strict nonbasic seats without building factors`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val strictColumn = exactModel(
            listOf(
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero, strict = true), ExactLpSide(one))),
                exactColumn(0L),
            ),
            matrix = listOf(exactEntries(1L)),
            rhs = longArrayOf(1L),
            costs = longArrayOf(1L, 0L),
        )
        val strictColumnModel = assertNotNull(LpExactState(strictColumn).toWorkingModel())
        val strictColumnBasis = Basis(intArrayOf(1), arrayOf(VarStatus.AT_LOWER, VarStatus.BASIC))

        val primalOnlyColumn = verifyExactBasis(strictColumnModel, strictColumnBasis, primalOnly = true)
        assertNull(primalOnlyColumn.witness)
        assertEquals(ExactBasisDecline.CANDIDATE, primalOnlyColumn.metrics.decline)
        assertEquals(0, primalOnlyColumn.metrics.builds)
        assertEquals(LpPointRejection.STRICT_COLUMN_ENDPOINT, primalOnlyColumn.pointRejection)

        val fullColumn = verifyExactBasis(strictColumnModel, strictColumnBasis, primalOnly = false)
        assertNull(fullColumn.witness)
        assertEquals(BigFraction.ZERO, assertNotNull(fullColumn.bound).value)

        val strictLogical = exactModel(
            listOf(exactColumn(0L, 1L), exactColumn(0L)),
            matrix = listOf(exactEntries(1L)),
            rhs = longArrayOf(1L),
            rows = listOf(ExactLpRow(strict = true)),
        )
        val strictLogicalModel = assertNotNull(LpExactState(strictLogical).toWorkingModel())
        val strictLogicalBasis = Basis(intArrayOf(0), arrayOf(VarStatus.BASIC, VarStatus.AT_LOWER))

        val primalOnlyLogical = verifyExactBasis(strictLogicalModel, strictLogicalBasis, primalOnly = true)
        assertNull(primalOnlyLogical.witness)
        assertEquals(ExactBasisDecline.CANDIDATE, primalOnlyLogical.metrics.decline)
        assertEquals(0, primalOnlyLogical.metrics.builds)
        assertEquals(LpPointRejection.STRICT_LOGICAL_ENDPOINT, primalOnlyLogical.pointRejection)
    }
}
