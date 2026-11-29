package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceFragment
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.RegisteredTheoryDecision
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.minus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RelativeIntegerBranchesTest {
    @Test
    fun `relative splits should retain both original coordinate outcomes across retraction`() {
        val open = Bits.full(2)
        val model = Problem(
            numBoolVars = 1,
            intBounds = IntBounds.fromModelBounds(LongArray(2), LongArray(2), open, open),
            factors = arrayOf(
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 1),
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.GE, 0),
            ),
        )
        val component = ExactLiraSearchComponent(model).also { it.useIntegerDifferenceStructure() }
        val session = SearchComponentSet(listOf(component))
            .session(atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(session.initialize())
        val alternatives = assertNotNull(component.nextBranch(session))
        assertEquals(2, alternatives.size)
        assertEquals(session.atomLiteral(alternatives[0])?.xor(1), session.atomLiteral(alternatives[1]))

        for ((index, difference) in listOf(0 to "1", 1 to "0")) {
            assertIs<ComponentResult.Consistent>(session.push(alternatives[index]))
            val result = assertIs<SearchRunEvent.Satisfied>(session.openRun(1).next())

            val point = assertNotNull(result.model.valueOf(component.assignmentKey))
            assertEquals(difference, (point.intValue(0) - point.intValue(1)).toString())
            session.popTo(0)
            assertEquals(
                session.atomLiteral(alternatives[0]),
                session.atomLiteral(assertNotNull(component.nextBranch(session))[0]),
            )
        }
        assertEquals(false, model.intBounds.hasLower(0))
        assertEquals(false, model.intBounds.hasUpper(1))
    }

    @Test
    fun `registered relative bounds should explain original comparison consequences`() {
        val open = Bits.full(2)
        val model = Problem(
            numBoolVars = 1,
            intBounds = IntBounds.fromModelBounds(LongArray(2), LongArray(2), open, open),
            factors = arrayOf(
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 1),
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.GE, 0),
                ReifiedLinear(0, intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            ),
        )
        val component = ExactLiraSearchComponent(model).also { it.useIntegerDifferenceStructure() }
        val session = SearchComponentSet(listOf(component))
            .session(atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(session.initialize())
        val branch = assertNotNull(component.nextBranch(session))[0]

        assertIs<ComponentResult.Consistent>(session.push(branch))

        assertEquals(false, session.boolValue(0))
        assertEquals(
            setOf(Lit.make(0, false), assertNotNull(session.atomLiteral(branch)).xor(1)),
            session.reasonFor(0)?.literals?.toSet(),
        )
    }

    @Test
    fun `unused registered relative names should impose no complementary bound at a leaf`() {
        val open = Bits.full(2)
        val model = Problem(
            numBoolVars = 1,
            intBounds = IntBounds.fromModelBounds(LongArray(2), LongArray(2), open, open),
            factors = arrayOf(
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 3),
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.GE, 0),
            ),
        )
        val component = ExactLiraSearchComponent(model).also { it.useIntegerDifferenceStructure() }
        val session = SearchComponentSet(listOf(component))
            .session(atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(session.initialize())
        val first = assertNotNull(component.nextBranch(session))[1]
        assertIs<ComponentResult.Consistent>(session.push(first))
        assertNotNull(component.nextBranch(session))
        session.popTo(0)
        assertIs<ComponentResult.Consistent>(session.push(assertNotNull(component.nextBranch(session))[0]))

        val result = assertIs<SearchRunEvent.Satisfied>(session.openRun(1).next())

        val point = assertNotNull(result.model.valueOf(component.assignmentKey))
        assertTrue((point.intValue(0) - point.intValue(1)).toString() in setOf("2", "3"))
    }

    @Test
    fun `declined relative atom capacity should retain an original source witness`() {
        val open = Bits.full(2)
        val model = Problem(
            numBoolVars = 1,
            intBounds = IntBounds.fromModelBounds(LongArray(2), LongArray(2), open, open),
            factors = arrayOf(
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 1),
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.GE, 0),
            ),
        )
        val component = ExactLiraSearchComponent(model).also { it.useIntegerDifferenceStructure() }
        val session = SearchComponentSet(listOf(component))
            .session(atoms = SearchAtomRegistry(1, maxAtoms = 0))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<SearchRunEvent.Satisfied>(session.openRun(1).next())
    }

    @Test
    fun `relative preparation should decline unsafe source bounds`() {
        val source = DifferenceFragment(
            listOf(
                DifferenceEdge(0, 1, Long.MAX_VALUE),
                DifferenceEdge(1, 0, 0),
            ),
        )

        assertNull(RelativeIntegerBranches.create(source, 1, ExecutionControl.Never))
    }

    @Test
    fun `a reverse registered atom should refine the active relative side`() {
        val source = DifferenceFragment(listOf(DifferenceEdge(0, 1, 3), DifferenceEdge(1, 0, 0)))
        val brancher = assertNotNull(RelativeIntegerBranches.create(source, 1, ExecutionControl.Never))
        val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(1))
        val terms = listOf(SourceBoundTerm(SearchIntValue(0), BigFraction.ONE.negated()),
            SourceBoundTerm(SearchIntValue(1), BigFraction.ONE))
        val lower = assertNotNull(SourceBoundAtom.side(terms, BigFraction.ofLong(2), upper = false))
        val upper = assertNotNull(SourceBoundAtom.side(terms, BigFraction.ONE, upper = true))
        val named = assertNotNull(session.registerAtom(lower, upper))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(named.negative)))

        val branch = assertNotNull(brancher.nextBranch(session, ExecutionControl.Never)).first()

        val decision = assertIs<RegisteredTheoryDecision>(assertIs<SearchDecision.Theory>(branch).decision)
        assertEquals(BigFraction.ZERO, assertIs<SourceBoundAtom>(decision.payload).threshold)
    }

    @Test
    fun `containing cancellation should withhold a relative branch`() {
        var stopped = false
        val source = DifferenceFragment(listOf(DifferenceEdge(0, 1, 1), DifferenceEdge(1, 0, 0)))
        val brancher = assertNotNull(RelativeIntegerBranches.create(source, 1, ExecutionControl.Never))
        val session = SearchSession(emptyList(), cancellation = ExecutionControl { stopped }, atoms =
            SearchAtomRegistry(1))
        stopped = true

        assertNull(brancher.nextBranch(session, session.executionControls.cancellation))
    }

    @Test
    fun `closing a relative opening should release its branch proposals`() {
        val source = DifferenceFragment(listOf(DifferenceEdge(0, 1, 1), DifferenceEdge(1, 0, 0)))
        val brancher = assertNotNull(RelativeIntegerBranches.create(source, 1, ExecutionControl.Never))
        val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(1))
        assertNotNull(brancher.nextBranch(session, ExecutionControl.Never))

        brancher.close()

        assertNull(brancher.nextBranch(session, ExecutionControl.Never))
    }
}
