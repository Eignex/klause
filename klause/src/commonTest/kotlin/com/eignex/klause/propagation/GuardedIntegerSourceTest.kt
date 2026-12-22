package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchConflictResolution
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchLearnedConflictResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.toLongExact
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class GuardedIntegerSourceTest {
    @Test
    fun `reified source discovery should preflight its width dependent scratch`() {
        val width = 32
        for (wide in listOf(false, true)) {
            val variables = IntArray(width) { it }
            val factor = if (wide) {
                Linear.reified(
                    Lit.make(0, true), variables, Array(width) { bigIntOf(1) shl 64 }, LinearOp.LE, bigIntOf(0),
                )
            } else {
                Linear.reified(Lit.make(0, true), IntArray(width) { 1 }, variables, LinearOp.LE, 0)
            }
            val state = PropagationState(Problem(1, width, Array(width) { IntDomain(0, 1) }, arrayOf(factor)),
                Assumptions.None)
            assertTrue(state.pinBool(0, true))
            state.arithmeticLearningLimits = ArithmeticLearningLimits(allocationBytes = 100)

            assertFailsWith<ArithmeticLearningDeclined> { GuardedIntegerSource(state).source(0) }
        }
    }

    @Test
    fun `wide source complementation should observe cancellation before exact arithmetic`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 1)), arrayOf(
            Linear.reified(Lit.make(0, true), intArrayOf(0), arrayOf(bigIntOf(1)), LinearOp.LE, bigIntOf(1) shl 8192),
        )), Assumptions.None)
        assertTrue(state.pinBool(0, false))
        state.finiteWork.cancellation = ExecutionControl { true }

        assertFailsWith<FinitePropagationInterrupted> { GuardedIntegerSource(state).source(0) }
    }

    @Test
    fun `compact exact integer sources should derive a mapped consumed row`() {
        val native = PropagationSession(Problem(0, 3,
            arrayOf(IntDomain(0, 6), IntDomain(0, 12), IntDomain(0, 24)), arrayOf(
                Linear.exact(IntArray(3) { Term.ofIntVar(it) },
                    listOf(BigFraction.ofLong(2), BigFraction.ONE, BigFraction.MINUS_ONE),
                    LinearOp.LE, BigFraction.ZERO),
                Linear.exact(IntArray(2) { Term.ofIntVar(it) },
                    listOf(BigFraction.ofLong(2), BigFraction.MINUS_ONE), LinearOp.LE, BigFraction.ZERO),
            )), pbLearning = false).apply { enableIntegerRowLearning() }
        val cp = CpSearchComponent(native, intArrayOf(4, 7, 9))
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtMost(9, 7)))
        assertIs<ComponentResult.Conflict>(shared.push(SearchDecision.IntAtLeast(4, 2)))
        val backjump = assertIs<SearchConflictResolution.Backjump>(cp.resolveConflict(shared)).conflict
        shared.popTo(backjump.decisionLevel)

        assertIs<SearchLearnedConflictResult.Resume>(backjump.apply(shared))

        assertEquals(1L, shared.intUpperBound(4))
        assertTrue((native.learnedLifecycle()["learningIntegerConsumed"] ?: 0L) > 0L)
    }

    @Test
    fun `implied exact integer rows should supply guarded sources only when active`() {
        for (positive in listOf(true, false)) {
            val guard = Lit.make(0, positive)
            val problem = Problem(1, 1, arrayOf(IntDomain(0, 6)), arrayOf(
                Linear.exact(
                    intArrayOf(Term.ofIntVar(0)), listOf(BigFraction.ONE),
                    LinearOp.LE, BigFraction.ofLong(3),
                    reification = Linear.Reification.IMPLIED, activatorLit = guard,
                ),
            ))

            val unassigned = PropagationState(problem, Assumptions.None)
            assertNull(GuardedIntegerSource(unassigned).source(0))

            val inactive = PropagationState(problem, Assumptions.None)
            assertTrue(inactive.pinBool(0, !positive))
            assertNull(GuardedIntegerSource(inactive).source(0))

            val active = PropagationState(problem, Assumptions.None)
            assertTrue(active.pinBool(0, positive))
            assertEquals(guard, assertNotNull(GuardedIntegerSource(active).source(0)).guard)
        }
    }

    @Test
    fun `implied integer rows should support guarded integer conflict learning`() {
        val guard = Lit.make(0, true)
        val native = PropagationSession(Problem(1, 2, Array(2) { IntDomain(0, 10) }, arrayOf(
            Linear.implied(guard, longArrayOf(2L, -1L), intArrayOf(0, 1), LinearOp.LE, 0L),
            Linear.implied(guard, longArrayOf(2L, 1L), intArrayOf(0, 1), LinearOp.LE, 7L),
        )), pbLearning = false).apply { enableIntegerRowLearning() }
        val cp = CpSearchComponent(native, intArrayOf(4, 7))
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(guard)))
        assertIs<ComponentResult.Conflict>(shared.push(SearchDecision.IntAtLeast(4, 2)))
        val backjump = assertIs<SearchConflictResolution.Backjump>(cp.resolveConflict(shared)).conflict
        shared.popTo(backjump.decisionLevel)

        assertIs<SearchLearnedConflictResult.Resume>(backjump.apply(shared))

        assertEquals(1L, shared.intUpperBound(4))
        assertTrue((native.learnedLifecycle()["learningIntegerConsumed"] ?: 0L) > 0L)
    }

    @Test
    fun `mixed real exact rows should decline integer source discovery`() {
        val state = PropagationState(Problem(
            1, 1, arrayOf(IntDomain(0, 6)), arrayOf(
                Linear.exact(
                    intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                    listOf(BigFraction.ONE, BigFraction.ONE),
                    LinearOp.LE, BigFraction.ofLong(3),
                    reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(0, true),
                ),
            ), numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0),
        ), Assumptions.None)
        assertTrue(state.pinBool(0, true))

        val source = GuardedIntegerSource(state).source(0)

        assertNull(source)
    }

    @Test
    fun `equivalent exact integer rows should supply guarded sources in either guard state`() {
        for (truth in listOf(false, true)) {
            val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 6)), arrayOf(
                Linear.exact(
                    intArrayOf(Term.ofIntVar(0)), listOf(BigFraction.ONE),
                    LinearOp.LE, BigFraction.ofLong(3),
                    reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(0, true),
                ),
            )), Assumptions.None)
            assertTrue(state.pinBool(0, truth))

            val source = GuardedIntegerSource(state).source(0)

            assertEquals(Lit.make(0, truth), assertNotNull(source).guard)
        }
    }

    @Test
    fun `a wide exact projection should supply a normalized integer source`() {
        val state = PropagationState(Problem(0, 1, arrayOf(IntDomain(0, 6)), arrayOf(
            Linear.exact(intArrayOf(Term.ofIntVar(0)), listOf(BigFraction.ofLong(Long.MIN_VALUE)),
                LinearOp.LE, BigFraction.ZERO),
        )), Assumptions.None)

        val source = GuardedIntegerSource(state).source(0)

        assertEquals(-1L, assertNotNull(assertNotNull(source).row(true)).coefficient(0).toLongExact())
    }

    @Test
    fun `a guard pinned after the historical boundary should withhold the source row`() {
        val state = PropagationState(Problem(1, 1, arrayOf(IntDomain(0, 6)), arrayOf(
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
        )), Assumptions.None)
        state.undoLogging = true
        val before = state.undo.size
        assertTrue(state.pinBool(0, true))

        assertNull(GuardedIntegerSource(state).source(0, before))
        assertEquals(Lit.make(0, true), assertNotNull(GuardedIntegerSource(state).source(0)).guard)
    }

    @Test
    fun `a clause over two valued domains should supply exactly its own solutions as a row`() {
        val problem = Problem(0, 3, arrayOf(IntDomain(0, 1), IntDomain(3, 4), IntDomain(-1, 0)), emptyArray())
        val state = PropagationState(problem, Assumptions.None)
        val clauses = listOf<Pair<IntArray, (Long, Long, Long) -> Boolean>>(
            intArrayOf(
                Lit.make(state.atomVarGe(0, 1), true),
                Lit.make(state.atomVarLe(1, 3), true),
                Lit.make(state.atomVarGe(2, 0), false),
            ) to { x, y, z -> x >= 1 || y <= 3 || z < 0 },
            intArrayOf(
                Lit.make(state.atomVarEq(2, 0), true),
                Lit.make(state.atomVarEq(0, 0), false),
            ) to { x, _, z -> z == 0L || x != 0L },
        )
        for ((literals, holds) in clauses) {
            state.addLearnedClause(Clause(literals), lbd = 2)
            val row = assertNotNull(assertNotNull(GuardedIntegerSource(state)
                .source(state.totalFactorCount - 1, forBoundReason = true)).row(useLo = true))

            for (x in 0L..1L) {
                for (y in 3L..4L) {
                    for (z in -1L..0L) {
                        val values = longArrayOf(x, y, z)
                        val activity = row.variables.indices.sumOf {
                            row.coefficients[it].toLongExact() * values[row.variables[it]]
                        }
                        assertEquals(holds(x, y, z), activity <= row.bound.toLongExact(), "x=$x y=$y z=$z")
                    }
                }
            }
        }
    }

    @Test
    fun `a clause with a Boolean literal or a wider domain should supply no row`() {
        val state = PropagationState(
            Problem(1, 2, arrayOf(IntDomain(0, 1), IntDomain(0, 2)), emptyArray()), Assumptions.None,
        )
        val binary = Lit.make(state.atomVarGe(0, 1), true)
        for (other in listOf(Lit.make(0, true), Lit.make(state.atomVarGe(1, 1), true))) {
            state.addLearnedClause(Clause(intArrayOf(binary, other)), lbd = 2)

            assertNull(GuardedIntegerSource(state).source(state.totalFactorCount - 1, forBoundReason = true))
        }
    }

    @Test
    fun `distinct signed guards should withhold arithmetic resolution`() {
        for (right in listOf(Lit.make(0, false), Lit.make(1, true))) {
            val left = assertNotNull(IntegerConflictRow.source(LinearPropagator(intArrayOf(), intArrayOf(0, 1),
                longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 3), true, Lit.make(0, true)))
            val other = assertNotNull(IntegerConflictRow.source(LinearPropagator(intArrayOf(), intArrayOf(1, 2),
                longArrayOf(-1, 1), intArrayOf(1, 2), LinearOp.LE, 3), true, right))

            assertNull(left.resolve(other, 1))
        }
    }

    @Test
    fun `a signed reified row should wake at a sibling endpoint after guard undo`() {
        for ((op, truth, sign) in listOf(Triple(LinearOp.LE, true, 1), Triple(LinearOp.GE, false, 1),
            Triple(LinearOp.GE, true, -1), Triple(LinearOp.LE, false, -1), Triple(LinearOp.EQ, true, 1),
            Triple(LinearOp.NE, false, 1), Triple(LinearOp.EQ, true, -1), Triple(LinearOp.NE, false, -1))) {
            val native = PropagationSession(Problem(1, 3,
                arrayOf(IntDomain(0, 6), IntDomain(0, 12), IntDomain(0, 24)), arrayOf(
                    Linear.reified(Lit.make(0, true), intArrayOf(2 * sign, sign, -sign), intArrayOf(0, 1, 2),
                        op, if (truth || op == LinearOp.NE) 0 else if (op == LinearOp.GE) 1 else -1),
                    Linear(intArrayOf(2, -1), intArrayOf(0, 1), LinearOp.LE, 0),
                )), pbLearning = false).apply { enableIntegerRowLearning() }
            val cp = CpSearchComponent(native, intArrayOf(4, 7, 9))
            val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(1))
            val guard = Lit.make(0, truth)
            assertIs<ComponentResult.Consistent>(shared.initialize())
            assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(guard)))
            assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtMost(9, 7)))
            assertIs<ComponentResult.Conflict>(shared.push(SearchDecision.IntAtLeast(4, 2)))
            val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedIntegerRow>(cp.lastConflict?.learnedClause)
            assertEquals(guard, learned.row.guard)
            assertEquals(4L, learned.row.coefficient(0).toLongExact())
            assertEquals(-1L, learned.row.coefficient(2).toLongExact())
            val backjump = assertIs<SearchConflictResolution.Backjump>(cp.resolveConflict(shared)).conflict
            shared.popTo(backjump.decisionLevel)
            assertIs<SearchLearnedConflictResult.Resume>(backjump.apply(shared))
            assertEquals(1L, native.intDomain(0).max)
            shared.popTo(0)
            val state = native.explanationState
            val retained = assertNotNull(state.learned.integerRows).single()
            native.forgetLearnedClauses { index, _ -> state.learned.store[index] === retained }
            assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtMost(9, 11)))
            assertEquals(6L, native.intDomain(0).max)

            assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(guard)))

            assertEquals(2L, native.intDomain(0).max)
            assertSame(retained, state.factorAt(state.intMaxReason[0]))
            assertTrue(assertNotNull(state.reasonOf(state.intMaxAntecedents[0])).contains(guard xor 1))
            shared.popTo(0)
            assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(guard xor 1)))
            assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtMost(9, 0)))
            assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtLeast(4, 2)))
            assertTrue(native.learnedConstraintSatisfied(learned))
            assertFalse(state.integerGuardTrueAt(guard))
        }
    }
}
