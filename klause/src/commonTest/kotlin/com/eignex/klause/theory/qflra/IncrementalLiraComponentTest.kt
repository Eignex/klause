package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchExecutionControlAdapter
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IncrementalLiraComponentTest {
    @Test
    fun `strict real inequalities should find an exact interior witness and refute impossible gaps`() {
        IncrementalLiraComponent().use { satLira ->
            val x = satLira.addRealVariable()
            assertTrue(satLira.addRow(listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ZERO, strict = true))
            assertTrue(satLira.addRow(listOf(realTerm(x, 1)), LinearOp.LE, BigFraction.ONE, strict = true))

            val session = startedSession(0, satLira)
            val result = assertIs<SearchResult.Satisfied>(session.solve(0))
            val value = assertNotNull(result.model.valueOf(SearchExactRealValue(SourceRealId(x))))
            assertTrue(value > BigFraction.ZERO && value < BigFraction.ONE)
        }

        IncrementalLiraComponent().use { unsatLira ->
            val x = unsatLira.addRealVariable()
            val y = unsatLira.addRealVariable()
            val z = unsatLira.addRealVariable()
            assertTrue(
                unsatLira.addRow(listOf(realTerm(x, 1), realTerm(y, -1)), LinearOp.LE, BigFraction.ZERO, strict = true),
            )
            assertTrue(
                unsatLira.addRow(listOf(realTerm(y, 1), realTerm(z, -1)), LinearOp.LE, BigFraction.ZERO, strict = true),
            )
            assertTrue(
                unsatLira.addRow(listOf(realTerm(z, 1), realTerm(x, -1)), LinearOp.LE, BigFraction.ZERO, strict = true),
            )

            val session = SearchSession(listOf(unsatLira), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Conflict>(session.initialize())
        }
    }

    @Test
    fun `pure integer linear system should branch to integral witness and refute parity contradictions`() {
        IncrementalLiraComponent().use { satLira ->
            val x = satLira.addIntVariable(lower = bigIntOf(0))
            val y = satLira.addIntVariable(lower = bigIntOf(0))
            // 2x + 2y >= 3 and x + y <= 2 => x + y = 2.
            assertTrue(satLira.addRow(listOf(intTerm(x, 2), intTerm(y, 2)), LinearOp.GE, BigFraction.of(3L, 1L)))
            assertTrue(satLira.addRow(listOf(intTerm(x, 1), intTerm(y, 1)), LinearOp.LE, BigFraction.of(2L, 1L)))

            val session = startedSession(0, satLira)
            val result = assertIs<SearchResult.Satisfied>(session.solve(0))
            val xv = assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(y))))
            assertEquals(bigIntOf(2), xv + yv)
        }

        IncrementalLiraComponent().use { gcdUnsat ->
            val x = gcdUnsat.addIntVariable()
            val y = gcdUnsat.addIntVariable()
            assertTrue(gcdUnsat.addRow(listOf(intTerm(x, 2), intTerm(y, -2)), LinearOp.EQ, BigFraction.ONE))

            val session = SearchSession(listOf(gcdUnsat), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Conflict>(session.initialize())
        }

        IncrementalLiraComponent().use { unboundedParityUnsat ->
            // x - 2y = 0 and x + 2z = 1 has no integer solution despite being unbounded over reals.
            val x = unboundedParityUnsat.addIntVariable()
            val y = unboundedParityUnsat.addIntVariable()
            val z = unboundedParityUnsat.addIntVariable()
            assertTrue(
                unboundedParityUnsat.addRow(listOf(intTerm(x, 1), intTerm(y, -2)), LinearOp.EQ, BigFraction.ZERO),
            )
            assertTrue(unboundedParityUnsat.addRow(listOf(intTerm(x, 1), intTerm(z, 2)), LinearOp.EQ, BigFraction.ONE))

            val session = startedSession(0, unboundedParityUnsat)
            assertIs<SearchResult.Exhausted>(session.solve(0))
        }
    }

    @Test
    fun `dynamic variables and guarded rows added mid-search should persist across backtracking`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable()
            // Guarded row on bool 0: if true, x <= 0; if false, x >= 5.
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, true),
                    listOf(intTerm(x, 1)),
                    LinearOp.LE,
                    BigFraction.ZERO,
                    reified = false,
                ),
            )
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, false),
                    listOf(intTerm(x, 1)),
                    LinearOp.GE,
                    BigFraction.of(5L, 1L),
                    reified = false,
                ),
            )

            var addedY = -1
            val peer = object : SearchComponent {
                override fun propagate(context: SearchContext): ComponentResult {
                    // When bool 0 is decided, dynamically allocate a fresh real y and require y > x and y < 1.
                    if (addedY < 0 && context.decisionLevel > 0) {
                        addedY = lira.addRealVariable()
                        assertTrue(
                            lira.addRow(
                                listOf(realTerm(addedY, 1), intTerm(x, -1)),
                                LinearOp.GE,
                                BigFraction.ZERO,
                                strict = true,
                            ),
                        )
                        assertTrue(
                            lira.addRow(listOf(realTerm(addedY, 1)), LinearOp.LE, BigFraction.ONE, strict = true),
                        )
                    }
                    return ComponentResult.Consistent
                }
            }

            val session = startedSession(1, peer, lira)
            // SourceOrder tries bool 0 = false first (x >= 5), which conflicts with y > x and y < 1,
            // forcing backtracking to bool 0 = true (x <= 0), where the dynamically added variable y must persist!
            val result = assertIs<SearchResult.Satisfied>(session.solve(1))
            assertTrue(addedY >= 0)
            val xv = assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(result.model.valueOf(SearchExactRealValue(SourceRealId(addedY))))
            assertTrue(xv <= bigIntOf(0))
            assertTrue(yv > BigFraction.of(xv, bigIntOf(1)) && yv < BigFraction.ONE)
        }
    }

    @Test
    fun `equalityLiteral should enforce both equality and disequality with dynamic splitting`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(2))
            val y = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(2))
            val z = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(2))
            var eqXy = -1
            var eqYz = -1
            var eqXz = -1
            val driver = object : SearchComponent {
                override fun initialize(context: SearchContext): ComponentResult {
                    eqXy = assertNotNull(lira.equalityLiteral(context, listOf(intTerm(x, 1), intTerm(y, -1))))
                    eqYz = assertNotNull(lira.equalityLiteral(context, listOf(intTerm(y, 1), intTerm(z, -1))))
                    eqXz = assertNotNull(lira.equalityLiteral(context, listOf(intTerm(x, 1), intTerm(z, -1))))
                    // Assert x = y, y = z, and x != z => UNSAT.
                    val r1 = context.addLemma(SearchExplanation(intArrayOf(eqXy)))
                    if (r1 !is ComponentResult.Consistent) return r1
                    val r2 = context.addLemma(SearchExplanation(intArrayOf(eqYz)))
                    if (r2 !is ComponentResult.Consistent) return r2
                    return context.addLemma(SearchExplanation(intArrayOf(eqXz xor 1)))
                }
            }
            val session = startedSession(0, driver, lira)
            assertIs<SearchResult.Exhausted>(session.solve(0))
        }

        IncrementalLiraComponent().use { lira ->
            val x = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ONE)
            val y = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ONE)
            val driver = object : SearchComponent {
                override fun initialize(context: SearchContext): ComponentResult {
                    val eqXy = assertNotNull(lira.equalityLiteral(context, listOf(realTerm(x, 1), realTerm(y, -1))))
                    // Deduplication should return the exact same literal for a scaled equivalent equation.
                    val eqScaled = assertNotNull(lira.equalityLiteral(context, listOf(realTerm(x, 2), realTerm(y, -2))))
                    assertEquals(eqXy, eqScaled)
                    return context.addLemma(SearchExplanation(intArrayOf(eqXy xor 1)))
                }
            }
            val session = startedSession(0, driver, lira)
            val result = assertIs<SearchResult.Satisfied>(session.solve(0))
            val xv = assertNotNull(result.model.valueOf(SearchExactRealValue(SourceRealId(x))))
            val yv = assertNotNull(result.model.valueOf(SearchExactRealValue(SourceRealId(y))))
            assertNotEquals(xv, yv)
        }
    }

    @Test
    fun `late guarded row added at depth above its activation literal should stay enforced after backtracking`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable()
            var installedLate = false
            val peer = object : SearchComponent {
                override fun check(context: SearchContext): ComponentCheck {
                    if (!installedLate && context.decisionLevel >= 2 && context.boolValue(0) == false) {
                        installedLate = true
                        // bool 0 is false at level 1; install a guarded row requiring x >= 10 when bool 0 is false,
                        // and also x <= 5 unconditionally so this branch conflicts and backtracks to level 1.
                        assertTrue(
                            lira.addGuardedRow(
                                Lit.make(0, false),
                                listOf(intTerm(x, 1)),
                                LinearOp.GE,
                                BigFraction.of(10L, 1L),
                                reified = false,
                            ),
                        )
                        assertTrue(lira.addRow(listOf(intTerm(x, 1)), LinearOp.LE, BigFraction.of(5L, 1L)))
                        // Force a conflict at level 2 so search backtracks to level 1 with bool 0 still false.
                        return ComponentCheck.Infeasible(
                            SearchExplanation(intArrayOf(Lit.make(1, true))),
                        )
                    }
                    return ComponentCheck.Feasible
                }
            }
            val session = startedSession(2, peer, lira)
            // With bool 0 = false -> x >= 10 and x <= 5 (UNSAT), so bool 0 MUST flip to true!
            val result = assertIs<SearchResult.Satisfied>(session.solve(2))
            val xv = assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            assertTrue(xv <= bigIntOf(5))
            assertEquals(true, result.model.valueOf(com.eignex.klause.solver.search.SearchBoolValue(0)))
        }
    }

    @Test
    fun `single variable bounds with zero rows should produce an exact witness`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable(lower = bigIntOf(3), upper = bigIntOf(7))
            val r = lira.addRealVariable(lower = BigFraction.of(1L, 2L), upper = BigFraction.of(3L, 2L))
            val session = startedSession(0, lira)

            val result = assertIs<SearchResult.Satisfied>(session.solve(0))
            val xv = assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val rv = assertNotNull(result.model.valueOf(SearchExactRealValue(SourceRealId(r))))
            assertTrue(xv >= bigIntOf(3) && xv <= bigIntOf(7))
            assertTrue(rv >= BigFraction.of(1L, 2L) && rv <= BigFraction.of(3L, 2L))
        }
    }

    @Test
    fun `mixed integer and real strict inequalities should find an exact witness`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable(lower = bigIntOf(2), upper = bigIntOf(2))
            val y = lira.addRealVariable()
            assertTrue(
                lira.addRow(listOf(realTerm(y, 1), intTerm(x, -1)), LinearOp.GE, BigFraction.ZERO, strict = true),
            )
            assertTrue(
                lira.addRow(
                    listOf(realTerm(y, 1), intTerm(x, -1)),
                    LinearOp.LE,
                    BigFraction.of(1L, 2L),
                    strict = true,
                ),
            )

            val session = startedSession(0, lira)
            val result = assertIs<SearchResult.Satisfied>(session.solve(0))
            val xv = assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(result.model.valueOf(SearchExactRealValue(SourceRealId(y))))
            assertEquals(bigIntOf(2), xv)
            assertTrue(yv > BigFraction.of(2L, 1L) && yv < BigFraction.of(5L, 2L))
        }
    }

    @Test
    fun `dynamic row added by a later peer during leaf check should invalidate the cached leaf`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(0))
            var added = false
            val peer = object : SearchComponent {
                override fun check(context: SearchContext): ComponentCheck {
                    if (!added) {
                        added = true
                        assertTrue(lira.addRow(listOf(intTerm(x, 1)), LinearOp.GE, BigFraction.ONE))
                    }
                    return ComponentCheck.Feasible
                }
            }
            val session = startedSession(0, lira, peer)

            assertIs<SearchResult.Exhausted>(session.solve(0))
        }
    }

    @Test
    fun `incremental arithmetic should charge LP work against caller execution controls`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addRealVariable()
            val y = lira.addRealVariable()
            assertTrue(lira.addRow(listOf(realTerm(x, 1), realTerm(y, 1)), LinearOp.GE, BigFraction.ONE))
            assertTrue(lira.addRow(listOf(realTerm(x, 1), realTerm(y, -1)), LinearOp.LE, BigFraction.ZERO))

            var spent = 0L
            val control = ExecutionControl(accounting = WorkMeter { spent += it })
            val controls = SearchExecutionControlAdapter(control)
            val session = SearchSession(
                listOf(lira),
                cancellation = control,
                atoms = SearchAtomRegistry(0),
                executionControls = controls,
            )
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<SearchResult.Satisfied>(session.solve(0))
            assertTrue(spent > 0L)
        }
    }

    @Test
    fun `empty incremental arithmetic component should accept dynamic variables added mid-search`() {
        IncrementalLiraComponent().use { lira ->
            var added = -1
            val peer = object : SearchComponent {
                override fun check(context: SearchContext): ComponentCheck {
                    if (added < 0) {
                        added = lira.addIntVariable(lower = bigIntOf(4), upper = bigIntOf(4))
                    }
                    return ComponentCheck.Feasible
                }
            }
            val session = startedSession(1, lira, peer)

            val result = assertIs<SearchResult.Satisfied>(session.solve(1))
            assertTrue(added >= 0)
            assertEquals(bigIntOf(4), result.model.valueOf(SearchExactIntValue(SourceIntId(added))))
        }
    }

    @Test
    fun `pre-reduced guarded parity contradiction should force complement literal across backtracking`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(2))
            val y = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(2))
            // b0 <=> (2x - 2y = 1): impossible for integers, so b0 must be false while its complement holds.
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, true),
                    listOf(intTerm(x, 2), intTerm(y, -2)),
                    LinearOp.EQ,
                    BigFraction.ONE,
                    reified = true,
                ),
            )
            // b1 => (x + y >= 3) and !b1 => (x + y <= 1), exercising partial propagation and backtracking.
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(1, true),
                    listOf(intTerm(x, 1), intTerm(y, 1)),
                    LinearOp.GE,
                    BigFraction.of(3L, 1L),
                    reified = false,
                ),
            )

            val session = startedSession(2, lira)
            val result = assertIs<SearchResult.Satisfied>(session.solve(2))
            assertEquals(false, result.model.valueOf(com.eignex.klause.solver.search.SearchBoolValue(0)))
            val xv = assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(result.model.valueOf(SearchExactIntValue(SourceIntId(y))))
            assertTrue(xv >= bigIntOf(0) && xv <= bigIntOf(2))
            assertTrue(yv >= bigIntOf(0) && yv <= bigIntOf(2))
        }
    }

    @Test
    fun `retracting unrelated boolean levels should preserve retained point and recheck late guarded rows`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(10))
            val y = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(10))
            assertTrue(lira.addRow(listOf(intTerm(x, 1), intTerm(y, 1)), LinearOp.GE, BigFraction.of(5L, 1L)))

            val session = startedSession(3, lira)
            assertIs<ComponentResult.Consistent>(session.propagate())
            // Push unrelated Booleans at levels 1 and 2, adding a late guarded row at level 2.
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, true),
                    listOf(intTerm(x, 1)),
                    LinearOp.GE,
                    BigFraction.of(8L, 1L),
                    reified = true,
                ),
            )
            assertIs<ComponentResult.Consistent>(session.propagate())

            // Retract level 2 (unrelated Boolean 1) while level 1 (Boolean 0) stays active: late row must re-apply.
            session.popTo(1)
            assertIs<ComponentResult.Consistent>(session.propagate())
            assertIs<ComponentCheck.Feasible>(session.check())
            val xv = assertNotNull(lira.currentIntValue(x))
            assertTrue(xv >= bigIntOf(8), "Expected late guarded bound x >= 8 to hold after retract, got $xv")
        }
    }

    @Test
    fun `wide integer guarded bounds should remain sound on sat and unsat leaves`() {
        val base = BIG_ONE shl 256
        val offset = BigFraction.of(base, BIG_ONE)
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable(lower = base)
            val y = lira.addIntVariable(lower = bigIntOf(0))
            val numFlags = 8
            for (i in 0 until numFlags) {
                val rhs = offset + BigFraction.of(i.toLong() + 1L, 1L)
                assertTrue(
                    lira.addGuardedRow(
                        Lit.make(i, true),
                        listOf(intTerm(x, 1), intTerm(y, -1)),
                        LinearOp.GE,
                        rhs,
                        reified = false,
                    ),
                )
            }
            val session = startedSession(numFlags, lira)
            for (i in 0 until numFlags) {
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(i, true))))
            }
            val sat = assertIs<SearchResult.Satisfied>(session.solve(numFlags))
            val xv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(y))))
            assertTrue(xv >= base + bigIntOf(numFlags) + yv)

            session.popTo(0)
            assertTrue(
                lira.addRow(
                    listOf(intTerm(x, 1), intTerm(y, -1)),
                    LinearOp.LE,
                    offset + BigFraction.of(2L, 1L),
                ),
            )
            for (i in 0 until numFlags) {
                session.addLemma(SearchExplanation(intArrayOf(Lit.make(i, true))))
            }
            assertIs<SearchResult.Exhausted>(session.solve(numFlags))
        }
    }

    private fun intTerm(variable: Int, coeff: Long): SourceBoundTerm =
        SourceBoundTerm(SearchIntValue(variable), BigFraction.of(coeff, 1L))
}

internal fun realTerm(variable: Int, coeff: Long): SourceBoundTerm =
    SourceBoundTerm(SearchRealValue(variable), BigFraction.of(coeff, 1L))
