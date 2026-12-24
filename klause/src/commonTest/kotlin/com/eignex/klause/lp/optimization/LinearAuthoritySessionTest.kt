package com.eignex.klause.lp.optimization

import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLp
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.SparseSourceLpRowPolicy
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpRootGuidance
import com.eignex.klause.lp.engine.SilentCertificationObserver
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LinearAuthoritySessionTest {
    private val observer = SilentCertificationObserver()
    private val scope = SourceScope(SourceRevision("session-fixture", "exact-affine"))
    private val unitCosts = List(2) { BigFraction.ONE }
    private val rows = listOf(exactRow(0L, 0 to -1L), exactRow(0L, 1 to -1L), exactRow(-1L, 0 to -1L, 1 to -1L))
    private val extended = rows + exactRow(-2L, 0 to -1L, 1 to -1L)

    private fun model(rows: List<ExactRationalInequality>, inactive: Set<Int> = emptySet()) =
        assertNotNull(LinearAuthorityModel.prepare(rows, 2, ExecutionControl.Never, inactive))

    private fun LinearAuthoritySession.guide(
        packed: LinearAuthorityModel,
        costs: List<BigFraction> = unitCosts,
        policy: SparseSourceLpPolicy = SparseSourceLpPolicy(),
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): LpRootGuidance? =
        advance(packed, costs, BigFraction.ZERO, scope, cancellation, policy, observer) { guidance, _, _ -> guidance }

    @Test
    fun `a grant pause during append inspection should resume within the admitted operation budget`() {
        val root = model(rows)
        val appended = model(extended)
        val funding = SourceLpFunding(100_000_000L, 100_000_000L)
        val budget = SourceLpBudget(maxOperations = 2, funding = funding)
        funding.grant(100_000_000L)
        var pause = false
        LinearAuthoritySession(budget, { name, _ ->
            if (pause && name == "OwnerAppendInspectionWork") funding.grant(0L)
        }).use { session ->
            session.guide(root)
            pause = true

            val stopped = session.guide(appended)

            assertNull(stopped)
            assertEquals(2, budget.operations)
            pause = false
            funding.grant(100_000_000L)
            val resumed = assertNotNull(session.guide(appended))
            assertEquals(BigFraction.ofLong(2), assertNotNull(resumed.bound).value)
            assertEquals(2, budget.operations)
            assertEquals(1L, session.preparations)
        }
    }

    @Test
    fun `an appended source row should retract and restore within the retained owner`() {
        LinearAuthoritySession(SourceLpBudget()).use { session ->
            for ((input, inactive, expected) in listOf(
                Triple(rows, emptySet(), BigFraction.ONE),
                Triple(extended, emptySet(), BigFraction.ofLong(2)),
                Triple(extended, setOf(3), BigFraction.ONE),
                Triple(extended, emptySet(), BigFraction.ofLong(2)),
            )) {
                val result = assertNotNull(session.guide(model(input, inactive)))
                assertEquals(expected, assertNotNull(result.bound).value)
            }
            assertEquals(1L, session.preparations)
        }
    }

    @Test
    fun `changed equality packing should rebuild instead of appending an incompatible logical row`() {
        val upper = listOf(exactRow(0L, 0 to -1L), exactRow(0L, 1 to -1L), exactRow(2L, 0 to 1L, 1 to 1L))
        val equality = upper + exactRow(-2L, 0 to -1L, 1 to -1L)
        val policy = SparseSourceLpPolicy(rowPolicy = SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES)
        val costs = List(2) { BigFraction.MINUS_ONE }
        LinearAuthoritySession(SourceLpBudget()).use { session ->
            session.guide(model(upper), costs, policy)

            val changed = assertNotNull(session.guide(model(equality), costs, policy))

            assertEquals(BigFraction.ofLong(-2), assertNotNull(changed.bound).value)
            assertEquals(2L, session.preparations)
        }
    }

    @Test
    fun `cancelled append inspection should retain charged work without publishing changed guidance`() {
        val budget = SourceLpBudget()
        var stopped = false
        LinearAuthoritySession(budget, { name, _ -> if (name == "OwnerAppendInspectionWork") stopped = true })
            .use { session ->
                session.guide(model(rows))
                val before = budget.measuredPreparationWork

                val cancelled = session.guide(model(extended), cancellation = ExecutionControl { stopped })

                assertNull(cancelled)
                assertTrue(stopped)
                assertTrue(budget.measuredPreparationWork > before)
                stopped = false
                val restored = assertNotNull(session.guide(model(rows)))
                assertEquals(BigFraction.ONE, assertNotNull(restored.bound).value)
            }
    }

    @Test
    fun `suspending a row after a packed equality should preserve scoped bounds and the numerical owner`() {
        val packedRows = listOf(
            exactRow(0L, 0 to -1L), exactRow(2L, 0 to 1L), exactRow(0L, 1 to -1L), exactRow(2L, 1 to 1L),
            exactRow(1L, 0 to 1L, 1 to 1L), exactRow(-1L, 0 to -1L, 1 to -1L), exactRow(0L, 0 to 1L, 1 to -1L),
        )
        val root = model(packedRows)
        val retired = model(packedRows, setOf(6))
        val costs = listOf(BigFraction.MINUS_ONE, BigFraction.ZERO)
        val policy = SparseSourceLpPolicy(rowPolicy = SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES)
        LinearAuthoritySession(SourceLpBudget()).use { session ->
            val first = assertNotNull(session.guide(root, costs, policy))
            assertEquals(BigFraction.ofLong(2).reciprocal().negated(), assertNotNull(first.bound).value)

            val changed = assertNotNull(session.guide(retired, costs, policy))
            val restored = assertNotNull(session.guide(root, costs, policy))

            assertEquals(BigFraction.MINUS_ONE, assertNotNull(changed.bound).value)
            assertEquals(assertNotNull(first.bound).value, assertNotNull(restored.bound).value)
            assertEquals(1L, session.preparations)
        }
    }

    @Test
    fun `batched source rebinding should preserve witnesses strict rows and scope retraction`() {
        val boxed = listOf(
            exactRow(0L, 0 to -1L), exactRow(5L, 0 to 1L), exactRow(0L, 1 to -1L), exactRow(5L, 1 to 1L),
            exactRow(9L, 0 to 1L, 1 to 1L, strict = true),
        )
        val packed = model(boxed)
        val child = model(boxed + exactRow(-2L, 0 to -1L))
        val model = assertNotNull(SparseSourceLp.prepare(packed.rows,
            packed.columns.map { it.copy(bounds = ExactLpBounds()) }, unitCosts, BigFraction.ZERO,
            SparseSourceLpPolicy(), ExecutionControl.Never).prepared).model
        LinearAuthoritySession(SourceLpBudget()).use { session ->
            val owner = assertNotNull(session.bind(packed, model.objective, ExecutionControl.Never, { model }, scope))
            val restricted = scope.copy(condition = SourceCondition(lower = mapOf(
                SourceCoordinate(SourceCoordinate.Kind.Real, 0) to BigFraction.ofLong(2))))
            assertSame(owner, session.bind(child, model.objective, ExecutionControl.Never, { model }, restricted))
            assertEquals(BigFraction.ofLong(2), owner.state.activeSide(0, false)?.side?.number?.value)

            assertSame(owner, session.bind(packed, model.objective, ExecutionControl.Never, { model }, scope))

            assertEquals(BigFraction.ZERO, owner.state.activeSide(0, false)?.side?.number?.value)
            assertEquals(listOf(0L, 1L, 2L, 3L), owner.state.assertions.map { it.witness })
            assertEquals(List(4) { 1 }, owner.state.assertions.map { it.depth })
            assertEquals(listOf(false, true, false, true), owner.state.assertions.map { it.upper })
            assertTrue(owner.state.model.column(owner.state.model.numVars - 1).bounds.lower?.strict == true)
            assertEquals(1L, session.preparations)
        }
    }

    @Test
    fun `unchanged funding stops should cache until the query allowance is promoted`() {
        val packed = model(rows)
        val budget = SourceLpBudget(maxOperations = 1)
        val policy = SparseSourceLpPolicy(floating = LpFloatAllowance(100_000L, 1), quantum = 100_000L)
        LinearAuthoritySession(budget).use { session ->
            fun advance(policy: SparseSourceLpPolicy): LpRootGuidance =
                assertNotNull(session.guide(packed, policy = policy))
            val stopped = advance(policy)
            val work = budget.measuredFloatWork
            val preparation = budget.measuredPreparationWork

            assertFalse(stopped.paused)
            assertEquals(LpFloatTermination.PIVOTS, stopped.termination)
            assertNull(stopped.primal)
            assertEquals(LpFloatTermination.PIVOTS, advance(policy).termination)
            assertEquals(work, budget.measuredFloatWork)
            val resumed = advance(policy.copy(floating = LpFloatAllowance(200_000L, 100)))

            assertNotNull(resumed.primal)
            assertEquals(preparation, budget.measuredPreparationWork)
            assertEquals(1L, session.preparations)
            assertEquals(1, budget.operations)
        }
    }

    @Test
    fun `funding spent during preparation should preserve its admission before binding`() {
        val packed = assertNotNull(LinearAuthorityModel.prepare(listOf(exactRow(-1L, 0 to -1L)), 1,
            ExecutionControl.Never))
        val funding = SourceLpFunding(1_000_000L, 1_000_000L)
        var interrupt = true
        val budget = SourceLpBudget(maxOperations = 1, funding = funding, onWork = { work ->
            if (interrupt && work.preparationWork > 0L) {
                interrupt = false
                funding.charge(funding.availableWork)
            }
        })
        LinearAuthoritySession(budget).use { session ->
            funding.grant(100_000L)
            val stopped = session.guide(packed, listOf(BigFraction.ONE))
            val preparation = budget.measuredPreparationWork

            assertNull(stopped)
            assertTrue(funding.paused)
            funding.grant(100_000L)
            val resumed = session.guide(packed, listOf(BigFraction.ONE))

            assertNotNull(assertNotNull(resumed).primal)
            assertTrue(preparation > 0L)
            assertEquals(1, budget.operations)
            assertEquals(1L, session.preparations)
        }
    }

    @Test
    fun `a caller funded query should pass the unfunded pivot ceiling without another preparation`() {
        val packed = model(rows)
        val funding = SourceLpFunding(1_000_000L, 1_000_000L)
        val budget = SourceLpBudget(maxOperations = 1, funding = funding)
        val policy = SparseSourceLpPolicy(floating = LpFloatAllowance(100_000L, 1), quantum = 1L)
        LinearAuthoritySession(budget).use { session ->
            funding.grant(100_000L)
            var result: LpRootGuidance? = null
            repeat(16) {
                if (result?.primal == null) {
                    result = session.guide(packed, policy = policy)
                    funding.grant(100_000L)
                }
            }

            assertNotNull(assertNotNull(result).primal)
            assertFalse(funding.exhausted)
            assertTrue(funding.spent >= budget.measuredFloatWork)
            assertEquals(1L, session.preparations)
            assertEquals(1, budget.operations)
        }
    }
}
