package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisRepair
import com.eignex.klause.simplex.basis.BasisRepairControl
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ArithmeticBudget
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LpScopedSolverEditTest {
    @Test
    fun `empty scope advancement stops charging when admission is exhausted`() {
        val source = LpExactState(scopedLowerBoundModel())
        val budget = ArithmeticBudget(ExecutionControl.Never, 3L)
        val token = ExecutionControl.Never.withAccounting(budget)
        LpScopedSolver(source).use { solver ->
            val advanced = solver.pushToDepth(8, token) { token.charge(1L) }

            assertFalse(advanced)
            assertEquals(3L, budget.spent)
            assertSame(source, solver.state)
        }
    }

    @Test
    fun `an invalid bound in a structural batch should preserve the original authority`() {
        val source = singleRowLp(longArrayOf(1L), Relation.GE, 1L) { addVar(0L, 3L, cost = 1L) }
        val row = scopedRow(1L, 0 to -1L, rhs = -2L)
        LpScopedSolver(source.authorityState()).use { owner ->
            assertEquals(BigFraction.ONE, assertNotNull(owner.solve()).lowerBound)
            assertTrue(owner.push())
            val before = owner.state

            assertFalse(
                owner.replaceRows(
                    setOf(0L),
                    emptyList(),
                    listOf(row),
                    true,
                    assertions = listOf(LpBoundAssertion(2, false, ExactLpSide(ExactLpNumber.of(2L)), 0L, 0)),
                ),
            )

            assertSame(before, owner.state)
            assertEquals(BigFraction.ONE, assertNotNull(owner.solve()).lowerBound)
        }
    }

    @Test
    fun `mixed row lifetimes should prepare once and keep a permanent definition through pop`() {
        val source = LpBuilder().apply { addVar(0L, 3L, cost = 1L) }.build(Sense.MINIMIZE)
        val rows = listOf(scopedRow(0L, 0 to -1L, rhs = -1L), scopedRow(1L, 0 to -1L, rhs = -2L))
        val factory = RecordingLpEngineFactory()
        LpScopedSolver(source.authorityState(), context = LpSolveContext(factory)).use { owner ->
            assertEquals(BigFraction.ZERO, assertNotNull(owner.solve()).lowerBound)
            assertTrue(owner.push())
            val before = factory.calls.size

            assertTrue(owner.replaceRows(emptySet(), emptyList(), rows, true, permanentRows = setOf(0L)))

            assertEquals(BigFraction.ofLong(2L), assertNotNull(owner.solve()).lowerBound)
            assertEquals(1, factory.calls.size - before)
            assertTrue(owner.pop(0))
            assertEquals(BigFraction.ONE, assertNotNull(owner.solve()).lowerBound)
            assertTrue(owner.state.rows.row(0).active)
            assertFalse(owner.state.rows.row(1).active)
            assertTrue(owner.compact())
            assertEquals(1, owner.state.model.m)
        }
    }

    @Test
    fun `an appended row conflict should cancel structural coefficients and preserve guarded proof after pop`() {
        val source = exactModel(listOf(exactColumn()))
        LpScopedSolver(LpExactState(source)).use { solver ->
            assertTrue(solver.append(scopedRow(2, 0 to 1L, rhs = 0L, metadata = guardedRow(41)), false))
            assertTrue(solver.push())
            assertTrue(solver.append(scopedRow(3, 0 to -1L, rhs = -1L, metadata = guardedRow(42)), true))

            val result = assertNotNull(solver.solve())

            assertTrue(solver.pop(0))
            assertTrue(solver.compact())

            assertEquals(LpVerdict.INFEASIBLE, result.verdict)
            val proof = assertNotNull(result.rationalConflict)
            val support = assertNotNull(result.conflictSupport)
            assertEquals(setOf(0, 1), proof.rows.toSet())
            assertEquals(
                setOf(41, 42),
                support.rows.map { assertNotNull(it.second.premises).literalEntries().single() }.toSet(),
            )
            assertEquals(listOf(2L, 3L), support.state.rows.entries().map { it.id })
            assertTrue(checkedLpConflict(assertNotNull(support.state.toWorkingModel()), proof))
        }
    }

    @Test
    fun `explicit deactivation of strict sides should permit the exact boundary witness`() {
        val one = ExactLpNumber.of(1L)
        val source = exactModel(listOf(exactColumn(0L, 1L)), costs = longArrayOf(1L))
        LpScopedSolver(LpExactState(source)).use { solver ->
            assertTrue(
                solver.append(
                    LpScopedRow(
                        4,
                        listOf(0 to one),
                        one,
                        ExactLpColumn(ExactLpBounds(upper = ExactLpSide(one, strict = true))),
                    ),
                    scoped = false,
                ),
            )
            assertEquals(LpVerdict.FEASIBLE, assertNotNull(solver.solve()).verdict)

            assertTrue(solver.deactivate(4))
            val result = assertNotNull(solver.solve())

            assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
            assertEquals(listOf(BigFraction.ZERO), result.exactPrimal)
            assertTrue(assertNotNull(result.bound?.support).rows.isEmpty())
        }
    }

    @Test
    fun `a logical objective should be explicitly removed before row lifetime ends`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val bounds = ExactLpBounds(ExactLpSide(zero), ExactLpSide(one))
        val source = exactModel(listOf(ExactLpColumn(bounds)))
        LpScopedSolver(LpExactState(source)).use { solver ->
            assertTrue(solver.push())
            assertTrue(solver.append(LpScopedRow(1, listOf(0 to one), one, ExactLpColumn(bounds), cost = one), true))
            val priced = assertNotNull(solver.solve())
            assertEquals(listOf(BigFraction.ONE), priced.exactPrimal)
            assertEquals(BigFraction.ZERO, priced.lowerBound)
            val before = solver.state
            assertFalse(solver.pop(0))
            assertSame(before, solver.state)
            assertSame(priced, solver.lastResult)

            assertTrue(solver.replaceObjective(ExactLpObjective(listOf(one, zero))))
            assertTrue(solver.pop(0))
            assertTrue(solver.compact())

            val result = assertNotNull(solver.solve())
            assertEquals(listOf(BigFraction.ZERO), result.exactPrimal)
            assertEquals(BigFraction.ZERO, result.lowerBound)
        }
    }

    @Test
    fun `failed append preparation should close staged owners and preserve the current solve`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val source = exactModel(listOf(exactColumn(0L, 1L)), costs = longArrayOf(1L))
        for (failure in listOf("singular", "arithmetic", "unexpected")) {
            var fail = false
            var closes = 0
            val factory = persistentEngineFactory { request ->
                val delegate = RevisedSimplex(
                    request.model,
                    request.cancellation,
                    pricing = request.pricing,
                    basisSolverFactory = { matrix ->
                        val factors = KotlinBasisSolver(matrix)
                        object : BasisSolver by factors {
                            private fun singular(): Boolean {
                                if (!fail) return false
                                when (failure) {
                                    "arithmetic" -> throw BasisArithmeticException("injected preparation")
                                    "unexpected" -> error("injected preparation")
                                }
                                return true
                            }

                            override fun refactorize(basicIndex: IntArray): Boolean =
                                !singular() && factors.refactorize(basicIndex)

                            override fun refactorizeRepairing(
                                basicIndex: IntArray,
                                control: BasisRepairControl,
                            ): BasisRepair? =
                                if (singular()) null else factors.refactorizeRepairing(basicIndex, control)
                        }
                    },
                )
                object : PersistentLpSolver by delegate {
                    override fun close() {
                        closes++
                        delegate.close()
                    }
                }
            }
            LpScopedSolver(LpExactState(source), context = LpSolveContext(engineFactory = factory)).use { solver ->
                val original = assertNotNull(solver.solve())
                val before = solver.state
                fail = true
                val row = LpScopedRow(1, listOf(0 to one), zero, exactColumn())
                if (failure == "unexpected") {
                    assertFailsWith<IllegalStateException> { solver.append(row, true) }
                } else {
                    assertFalse(solver.append(row, true))
                }
                assertSame(before, solver.state)
                assertSame(original, solver.lastResult)
                assertEquals(1, closes)
            }
        }
    }

    @Test
    fun `failed compaction staging or reduced build should preserve tombstones and the live owner`() {
        val source = exactModel(
            listOf(exactColumn(0L, 1L), exactColumn()),
            matrix = listOf(exactEntries(1L)),
            rhs = longArrayOf(1L),
            costs = longArrayOf(1L, 0L),
        )
        for (failureOffset in listOf(1, 2)) {
            var builds = 0
            var failAt = -1
            val factory = persistentEngineFactory { request ->
                val delegate = RevisedSimplex(request.model, request.cancellation, pricing = request.pricing)
                object : PersistentLpSolver by delegate {
                    override fun prepareLogicals(token: ExecutionControl): Basis? =
                        if (++builds == failAt) null else delegate.prepareLogicals(token)
                }
            }
            LpScopedSolver(LpExactState(source), context = LpSolveContext(engineFactory = factory)).use { solver ->
                assertNotNull(solver.solve())
                assertTrue(solver.deactivate(0))
                val before = solver.state
                failAt = builds + failureOffset

                assertFalse(solver.compact())

                assertSame(before, solver.state)
                val attempted = builds
                assertEquals(listOf(BigFraction.ZERO), assertNotNull(solver.solve()).exactPrimal)
                assertEquals(attempted, builds)
                failAt = -1
                assertTrue(solver.compact())
                assertEquals(0, solver.state.model.m)
            }
        }
    }

    @Test
    fun `resource and adoption declines should be atomic and cancelled solves should withhold committed assertions`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val source = exactModel(listOf(exactColumn(0L, 1L)), costs = longArrayOf(1L))
        var reject = false
        val factory = rejectingEngineFactory { reject }
        LpScopedSolver(
            LpExactState(source),
            context = LpSolveContext(engineFactory = factory),
            maxRetainedRows = 0,
        ).use { solver ->
            val original = assertNotNull(solver.solve())
            val before = solver.state
            assertFalse(solver.append(LpScopedRow(0, emptyList(), zero, exactColumn()), false))
            assertSame(before, solver.state)
            reject = true
            assertFalse(solver.assertBound(0, false, ExactLpSide(one), 1))
            assertSame(before, solver.state)
            assertSame(original, solver.lastResult)
            reject = false
            assertTrue(solver.assertBound(0, false, ExactLpSide(one), 1))

            assertNull(solver.solve(token = ExecutionControl { true }))

            assertNull(solver.lastResult)
            assertEquals(1L, solver.state.assertions.single().witness)
            assertEquals(listOf(BigFraction.ONE), assertNotNull(solver.solve()).exactPrimal)
        }
    }
}
