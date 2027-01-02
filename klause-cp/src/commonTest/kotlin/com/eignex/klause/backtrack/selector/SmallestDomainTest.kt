package com.eignex.klause.backtrack.selector

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intColumns
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.collections.Bits
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals

class SmallestDomainTest {

    @Test
    fun `smallest domain should discriminate between wide domains past int saturation`() {
        val problem = intColumns(IntDomain(0, 6_000_000_000L), IntDomain(0, 5_000_000_000L))
        val session = PropagationSession(problem)
        assertEquals(VarRef.IntVar(1), SmallestDomain.pick(session, Random(1)))
        assertEquals(VarRef.IntVar(0), LargestDomain.pick(session, Random(1)))
    }

    @Test
    fun `first-fail should order a column whose span exceeds a Long`() {
        val problem = intColumns(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE), IntDomain(0, 9))
        val session = PropagationSession(problem)

        assertEquals(VarRef.IntVar(1), SmallestDomain.pick(session, Random(1)))
        assertEquals(VarRef.IntVar(0), LargestDomain.pick(session, Random(1)))
    }

    @Test
    fun `smallest domain should pick the earliest open variable when every domain saturates valueCount`() {
        val problem = intColumns(
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
        )
        val session = PropagationSession(problem)

        assertEquals(VarRef.IntVar(0), SmallestDomain.pick(session, Random(1)))
        assertEquals(VarRef.IntVar(0), LargestDomain.pick(session, Random(1)))
    }

    @Test
    fun `smallest domain should branch on saturated domains instead of accepting an undecided leaf`() {
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 1)),
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
        )

        val result = BacktrackSolver(problem.bake()).solve(
            BacktrackParams(randomSeed = 0L, variableSelector = SmallestDomain, valueSelector = IndomainMin),
        )

        val sat = assertIs<SolveResult.Sat>(result)
        assertNotEquals(sat.assignment.intValue(0), sat.assignment.intValue(1))
    }

    @Test
    fun `first-fail comparison selector should branch on smallest open comparison literal before higher-id binary`() {
        val problem = intProblem(
            arrayOf(IntDomain(25, 118), IntDomain(0, 1)),
            ComparisonClause(intArrayOf(1, 0), arrayOf(LinearOp.LE, LinearOp.EQ), longArrayOf(0L, 96L)),
            ComparisonClause(intArrayOf(1, 0), arrayOf(LinearOp.LE, LinearOp.EQ), longArrayOf(0L, 25L)),
        )
        val firstDecisions = ArrayList<SearchDecision>()
        val observer = object : SearchBranchAttemptObserver {
            override fun onAttempt(decision: SearchDecision, context: SearchContext) = Unit

            override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                if (firstDecisions.isEmpty()) firstDecisions.add(decision)
            }
        }

        val sat = assertIs<SolveResult.Sat>(
            BacktrackSolver(problem.bake()).solve(
                BacktrackParams(
                    randomSeed = 0L,
                    variableSelector = FirstFailComparisonClauses(),
                    valueSelector = IndomainMin,
                    branchObserver = observer,
                ),
            ),
        )

        assertEquals(SearchDecision.IntAtMost(0, 25L), firstDecisions.single())
        assertEquals(25L, sat.assignment.intValue(0))
    }

    @Test
    fun `first-fail selector should defer expanded equality indicators while item variable is open`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 3)),
            Linear.reified(Lit.make(1, true), longArrayOf(1L), intArrayOf(0), LinearOp.EQ, 0L),
            PseudoBoolean(longArrayOf(1L), intArrayOf(Lit.make(1, true)), PbOp.LE, 1L),
            numBoolVars = 2,
        )
        val deferred = Bits(2).apply { set(1) }
        val selector = FirstFailComparisonClauses(deferred)
        val session = PropagationSession(problem)
        selector.onSessionCreated(session)

        assertEquals(VarRef.Bool(0), selector.pick(session, Random(0)))
        session.pinBool(0, false)
        assertEquals(VarRef.IntVar(0), selector.pick(session, Random(0)))
    }
}
