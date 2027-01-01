package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchBoolValue
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.realTerm
import com.eignex.klause.theory.euf.CongruenceClosureComponent
import com.eignex.klause.theory.euf.EqualitySharingComponent
import com.eignex.klause.theory.euf.separate
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IncrementalLiraComponentDifferenceTest {
    @Test
    fun `pure ufidl sat leaf with dynamic shared interface equalities should use potential model without simplex`() {
        IncrementalLiraComponent().use { lira ->
            val cc = CongruenceClosureComponent()
            val sharer = EqualitySharingComponent(cc, lira)

            val f = cc.addFunctionSymbol()
            val xTerm = cc.addConstant(sort = 1)
            val yTerm = cc.addConstant(sort = 1)
            val zTerm = cc.addConstant(sort = 1)
            val fx = cc.addApplication(f, intArrayOf(xTerm), sort = 2)
            val fy = cc.addApplication(f, intArrayOf(yTerm), sort = 2)
            val fz = cc.addApplication(f, intArrayOf(zTerm), sort = 2)

            // 0 <= x, y, z <= 2, f(x) != f(y), f(y) != f(z), f(x) != f(z), and guarded x - y <= 1.
            val x = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(2))
            val y = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(2))
            val z = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(2))
            sharer.shareIntTerm(xTerm, x)
            sharer.shareIntTerm(yTerm, y)
            sharer.shareIntTerm(zTerm, z)
            cc.separate(fx, fy)
            cc.separate(fy, fz)
            cc.separate(fx, fz)

            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, true),
                    listOf(intTerm(x, 1), intTerm(y, -1)),
                    LinearOp.LE,
                    BigFraction.ONE,
                    reified = true,
                ),
            )

            val session = differenceSession(1, lira, cc, lira, sharer)
            val sat = assertIs<SearchResult.Satisfied>(session.solve(1))

            assertFalse(lira.lpUsed)
            val xv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(y))))
            val zv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(z))))
            assertTrue(xv >= bigIntOf(0) && xv <= bigIntOf(2))
            assertTrue(yv >= bigIntOf(0) && yv <= bigIntOf(2))
            assertTrue(zv >= bigIntOf(0) && zv <= bigIntOf(2))
            assertNotEquals(xv, yv)
            assertNotEquals(yv, zv)
            assertNotEquals(xv, zv)
            val b0 = assertNotNull(sat.model.valueOf(SearchBoolValue(0)))
            if (b0) assertTrue(xv - yv <= bigIntOf(1)) else assertTrue(xv - yv > bigIntOf(1))
        }
    }

    @Test
    fun `pure ufidl unsat leaf with dynamic shared interface equalities should refute without simplex`() {
        IncrementalLiraComponent().use { lira ->
            val cc = CongruenceClosureComponent()
            val sharer = EqualitySharingComponent(cc, lira)

            val f = cc.addFunctionSymbol()
            val xTerm = cc.addConstant(sort = 1)
            val yTerm = cc.addConstant(sort = 1)
            val zTerm = cc.addConstant(sort = 1)
            val fx = cc.addApplication(f, intArrayOf(xTerm), sort = 2)
            val fy = cc.addApplication(f, intArrayOf(yTerm), sort = 2)
            val fz = cc.addApplication(f, intArrayOf(zTerm), sort = 2)

            // Three distinct integers inside [0, 1] is unsatisfiable over integers.
            val x = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(1))
            val y = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(1))
            val z = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(1))
            sharer.shareIntTerm(xTerm, x)
            sharer.shareIntTerm(yTerm, y)
            sharer.shareIntTerm(zTerm, z)
            cc.separate(fx, fy)
            cc.separate(fy, fz)
            cc.separate(fx, fz)

            val session = differenceSession(0, lira, cc, lira, sharer)
            assertIs<SearchResult.Exhausted>(session.solve(0))
            assertFalse(lira.lpUsed)
        }
    }

    @Test
    fun `dynamic shared interface equalities should preserve push pop and backtrack invariants`() {
        IncrementalLiraComponent().use { lira ->
            val cc = CongruenceClosureComponent()
            val sharer = EqualitySharingComponent(cc, lira)

            val f = cc.addFunctionSymbol()
            val a = cc.addConstant(sort = 1)
            val b = cc.addConstant(sort = 1)
            val fa = cc.addApplication(f, intArrayOf(a), sort = 2)
            val fb = cc.addApplication(f, intArrayOf(b), sort = 2)

            val x = lira.addIntVariable()
            val y = lira.addIntVariable()
            sharer.shareIntTerm(fa, x)
            sharer.shareIntTerm(fb, y)

            // b0 = false forces a = b (so EUF derives fa = fb -> dynamic x = y) and x < y (conflict!).
            // b0 = true allows a = b and x = y.
            assertTrue(cc.addEqualityLiteral(Lit.make(0, false), a, b, reified = false))
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, false),
                    listOf(intTerm(x, 1), intTerm(y, -1)),
                    LinearOp.LE,
                    BigFraction.ofLong(-1L),
                    reified = false,
                ),
            )
            assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b, reified = false))
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, true),
                    listOf(intTerm(x, 1), intTerm(y, -1)),
                    LinearOp.LE,
                    BigFraction.ZERO,
                    reified = false,
                ),
            )

            val session = differenceSession(1, lira, cc, lira, sharer)

            // Push conflicting branch, then pop and solve cleanly.
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, false))))
            session.popTo(0)
            assertTrue(lira.beginQuery(session, ExecutionControl.Never, useDifferences = true))

            val sat = assertIs<SearchResult.Satisfied>(session.solve(1))
            assertFalse(lira.lpUsed)
            assertEquals(true, sat.model.valueOf(SearchBoolValue(0)))
            val xv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(y))))
            assertEquals(xv, yv)
        }
    }

    @Test
    fun `late guarded difference row and mid-search new variable should stay enforced across backtracking`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable()
            var addedY = -1
            var installedLate = false
            val peer = object : SearchComponent {
                override fun check(context: SearchContext): ComponentCheck {
                    if (!installedLate && context.decisionLevel >= 2 && context.boolValue(0) == false) {
                        installedLate = true
                        addedY = lira.addIntVariable(lower = bigIntOf(10))
                        assertTrue(
                            lira.addGuardedRow(
                                Lit.make(0, false),
                                listOf(intTerm(x, 1), intTerm(addedY, -1)),
                                LinearOp.GE,
                                BigFraction.ZERO,
                                reified = false,
                            ),
                        )
                        assertTrue(
                            lira.addRow(listOf(intTerm(x, 1)), LinearOp.LE, BigFraction.ofLong(5L)),
                        )
                        return ComponentCheck.Infeasible(SearchExplanation(intArrayOf(Lit.make(1, true))))
                    }
                    return ComponentCheck.Feasible
                }
            }
            val session = differenceSession(2, lira, peer, lira)

            val sat = assertIs<SearchResult.Satisfied>(session.solve(2))
            assertFalse(lira.lpUsed)
            assertTrue(addedY >= 0)
            assertEquals(true, sat.model.valueOf(SearchBoolValue(0)))
            val xv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(addedY))))
            assertTrue(xv <= bigIntOf(5))
            assertTrue(yv >= bigIntOf(10))
        }
    }

    @Test
    fun `pure real difference system with strict bounds and disequalities should solve without simplex`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ONE)
            val y = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ONE)
            val z = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ONE)
            assertTrue(
                lira.addRow(listOf(realTerm(x, 1), realTerm(y, -1)), LinearOp.LE, BigFraction.ZERO, strict = true),
            )
            assertTrue(lira.addRow(listOf(realTerm(y, 1)), LinearOp.LE, BigFraction.ONE, strict = true))
            assertTrue(lira.addRow(listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ZERO, strict = true))

            val driver = object : SearchComponent {
                private var emitted = false
                override fun propagate(context: SearchContext): ComponentResult {
                    if (emitted) return ComponentResult.Consistent
                    emitted = true
                    val eqXz = assertNotNull(lira.equalityLiteral(context, listOf(realTerm(x, 1), realTerm(z, -1))))
                    val eqYz = assertNotNull(lira.equalityLiteral(context, listOf(realTerm(y, 1), realTerm(z, -1))))
                    val r1 = context.addLemma(SearchExplanation(intArrayOf(eqXz xor 1)))
                    if (r1 !is ComponentResult.Consistent) return r1
                    return context.addLemma(SearchExplanation(intArrayOf(eqYz xor 1)))
                }
            }

            val session = differenceSession(0, lira, driver, lira)
            val sat = assertIs<SearchResult.Satisfied>(session.solve(0))

            assertFalse(lira.lpUsed)
            val xv = assertNotNull(sat.model.valueOf(SearchExactRealValue(SourceRealId(x))))
            val yv = assertNotNull(sat.model.valueOf(SearchExactRealValue(SourceRealId(y))))
            val zv = assertNotNull(sat.model.valueOf(SearchExactRealValue(SourceRealId(z))))
            assertTrue(xv > BigFraction.ZERO && xv < yv && yv < BigFraction.ONE)
            assertTrue(zv >= BigFraction.ZERO && zv <= BigFraction.ONE)
            assertNotEquals(xv, zv)
            assertNotEquals(yv, zv)
        }
    }

    @Test
    fun `mixed linear and difference model should still trigger lp and exact recovery`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable(lower = bigIntOf(0))
            val y = lira.addIntVariable(lower = bigIntOf(0))
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, true),
                    listOf(intTerm(x, 1), intTerm(y, -1)),
                    LinearOp.LE,
                    BigFraction.ONE,
                    reified = true,
                ),
            )
            // 2x + 2y >= 3 and x + y <= 2 is non-difference and requires LP + exact integer branching.
            assertTrue(lira.addRow(listOf(intTerm(x, 2), intTerm(y, 2)), LinearOp.GE, BigFraction.of(3L, 1L)))
            assertTrue(lira.addRow(listOf(intTerm(x, 1), intTerm(y, 1)), LinearOp.LE, BigFraction.of(2L, 1L)))

            val session = differenceSession(1, lira, lira)
            val sat = assertIs<SearchResult.Satisfied>(session.solve(1))

            assertTrue(lira.lpUsed)
            val xv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(y))))
            assertEquals(bigIntOf(2), xv + yv)
            assertTrue(xv >= bigIntOf(0) && yv >= bigIntOf(0))
        }
    }

    @Test
    fun `pure difference transitioning to mixed mid-search should flush prior levels soundly into lp`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(5))
            val y = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(5))
            // b0 = false => x <= 1; b1 = false => y <= 1.
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, false),
                    listOf(intTerm(x, 1)),
                    LinearOp.LE,
                    BigFraction.ONE,
                    reified = false,
                ),
            )
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(1, false),
                    listOf(intTerm(y, 1)),
                    LinearOp.LE,
                    BigFraction.ONE,
                    reified = false,
                ),
            )

            var addedMixed = false
            val peer = object : SearchComponent {
                override fun check(context: SearchContext): ComponentCheck {
                    if (!addedMixed && context.decisionLevel >= 2) {
                        addedMixed = true
                        // Unconditional mixed constraint x + 2y >= 6 conflicts with x <= 1 and y <= 1.
                        assertTrue(
                            lira.addRow(
                                listOf(intTerm(x, 1), intTerm(y, 2)),
                                LinearOp.GE,
                                BigFraction.ofLong(6L),
                            ),
                        )
                    }
                    return ComponentCheck.Feasible
                }
            }

            val session = differenceSession(2, lira, peer, lira)
            val sat = assertIs<SearchResult.Satisfied>(session.solve(2))

            assertTrue(lira.lpUsed)
            val xv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(y))))
            val b0 = assertNotNull(sat.model.valueOf(SearchBoolValue(0)))
            val b1 = assertNotNull(sat.model.valueOf(SearchBoolValue(1)))
            assertTrue(xv + bigIntOf(2) * yv >= bigIntOf(6))
            if (!b0) assertTrue(xv <= bigIntOf(1))
            if (!b1) assertTrue(yv <= bigIntOf(1))
        }
    }

    @Test
    fun `guarded constant contradiction in pure difference model should refute without simplex`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(2))
            val y = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(2))
            // b0 <=> (2x - 2y = 1) reduces to a constant contradiction for b0 = true.
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(0, true),
                    listOf(intTerm(x, 2), intTerm(y, -2)),
                    LinearOp.EQ,
                    BigFraction.ONE,
                    reified = true,
                ),
            )
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(1, true),
                    listOf(intTerm(x, 1), intTerm(y, -1)),
                    LinearOp.LE,
                    BigFraction.ZERO,
                    reified = true,
                ),
            )

            val session = differenceSession(2, lira, lira)
            val sat = assertIs<SearchResult.Satisfied>(session.solve(2))

            assertFalse(lira.lpUsed)
            assertEquals(false, sat.model.valueOf(SearchBoolValue(0)))
            val xv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(x))))
            val yv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(y))))
            assertTrue(xv >= bigIntOf(0) && xv <= bigIntOf(2))
            assertTrue(yv >= bigIntOf(0) && yv <= bigIntOf(2))
        }
    }

    @Test
    fun `appending fractional real bound with new denominator should promote lane without truncation`() {
        IncrementalLiraComponent().use { lira ->
            val x = lira.addRealVariable()
            assertTrue(lira.addRow(listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ONE))

            var appended = false
            val driver = object : SearchComponent {
                override fun propagate(context: SearchContext): ComponentResult {
                    if (appended) return ComponentResult.Consistent
                    appended = true
                    // Existing lane has denominator 1; appending 3/2 and disequality 5/4 must promote cleanly.
                    assertTrue(lira.addRow(listOf(realTerm(x, 1)), LinearOp.LE, BigFraction.of(3L, 2L)))
                    val eqOne = assertNotNull(lira.equalityLiteral(context, listOf(realTerm(x, 1)), BigFraction.ONE))
                    val eqFiveQuarter = assertNotNull(
                        lira.equalityLiteral(context, listOf(realTerm(x, 1)), BigFraction.of(5L, 4L)),
                    )
                    val r1 = context.addLemma(SearchExplanation(intArrayOf(eqOne xor 1)))
                    if (r1 !is ComponentResult.Consistent) return r1
                    return context.addLemma(SearchExplanation(intArrayOf(eqFiveQuarter xor 1)))
                }
            }

            val session = differenceSession(0, lira, driver, lira)
            val sat = assertIs<SearchResult.Satisfied>(session.solve(0))

            assertFalse(lira.lpUsed)
            val xv = assertNotNull(sat.model.valueOf(SearchExactRealValue(SourceRealId(x))))
            assertTrue(xv > BigFraction.ONE && xv <= BigFraction.of(3L, 2L))
            assertNotEquals(BigFraction.of(5L, 4L), xv)
        }
    }

    @Test
    fun `mixed query skips open difference guard sweeps below root while still catching active conflicts`() {
        fun measureDecisionWork(openGuards: Int): Long = IncrementalLiraComponent().use { lira ->
            val u = lira.addIntVariable(lower = bigIntOf(0))
            val v = lira.addIntVariable(lower = bigIntOf(0))
            // Non-difference row puts the difference graph in mixed mode.
            assertTrue(lira.addRow(listOf(intTerm(u, 2), intTerm(v, 1)), LinearOp.GE, BigFraction.ZERO))

            val xs = IntArray(openGuards + 1) { lira.addIntVariable() }
            assertTrue(lira.addRow(listOf(intTerm(xs[0], 1)), LinearOp.LE, BigFraction.ZERO))
            assertTrue(lira.addRow(listOf(intTerm(xs[1], 1)), LinearOp.GE, BigFraction.ofLong(2L)))
            for (i in 0 until openGuards) {
                assertTrue(
                    lira.addGuardedRow(
                        Lit.make(i, true),
                        listOf(intTerm(xs[i + 1], 1), intTerm(xs[i], -1)),
                        LinearOp.LE,
                        BigFraction.MINUS_ONE,
                        reified = false,
                    ),
                )
            }
            val rootContradicted = openGuards
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(rootContradicted, true),
                    listOf(intTerm(xs[1], 1), intTerm(xs[0], -1)),
                    LinearOp.LE,
                    BigFraction.ONE,
                    reified = false,
                ),
            )
            val activeLow = openGuards + 1
            val activeHigh = openGuards + 2
            val unrelated = openGuards + 3
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(activeLow, true),
                    listOf(intTerm(xs[0], 1), intTerm(xs[1], -1)),
                    LinearOp.LE,
                    BigFraction.ofLong(-5L),
                    reified = false,
                ),
            )
            assertTrue(
                lira.addGuardedRow(
                    Lit.make(activeHigh, true),
                    listOf(intTerm(xs[1], 1), intTerm(xs[0], -1)),
                    LinearOp.LE,
                    BigFraction.ofLong(4L),
                    reified = false,
                ),
            )

            var work = 0L
            val metered = ExecutionControl(accounting = WorkMeter { work += it })
            val session = SearchSession(
                listOf(lira),
                cancellation = metered,
                atoms = SearchAtomRegistry(openGuards + 4),
            )
            assertTrue(lira.beginQuery(session, ExecutionControl.Never, useDifferences = true))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertEquals(false, session.boolValue(rootContradicted))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(unrelated, true))))
            session.popTo(0)

            work = 0L
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(unrelated, true))))
            val unrelatedWork = work

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(activeLow, true))))
            assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(activeHigh, true))))
            unrelatedWork
        }

        assertEquals(measureDecisionWork(openGuards = 8), measureDecisionWork(openGuards = 64))
    }

    private fun differenceSession(
        booleans: Int,
        lira: IncrementalLiraComponent,
        vararg components: SearchComponent,
    ): SearchSession {
        val session = SearchSession(components.asList(), atoms = SearchAtomRegistry(booleans))
        assertTrue(lira.beginQuery(session, ExecutionControl.Never, useDifferences = true))
        assertIs<ComponentResult.Consistent>(session.initialize())
        return session
    }

    private fun intTerm(variable: Int, coeff: Long): SourceBoundTerm =
        SourceBoundTerm(SearchIntValue(variable), BigFraction.of(coeff, 1L))
}
