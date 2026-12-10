package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.Impact
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.SmallestDomain
import com.eignex.klause.backtrack.selector.boundsMidpoint
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SearchTest {
    @Test
    fun `pooled point replay keeps precedence over alternative ordering`() {
        for (replay in listOf(false, true)) {
            val params = BacktrackParams(variableSelector = InputOrder, valueSelector = IndomainMin)
            val brancher = BacktrackBrancher(PropagationSession(problemOf(IntDomain(0, 10))), params,
                sink = null, restart = RestartSchedule.from(params), branching = object : BacktrackBranching {
                    override fun orderAlternatives(
                        session: PropagationSession,
                        variable: VarRef,
                        alternatives: List<SearchDecision>,
                    ): List<SearchDecision> = alternatives.reversed()
                })
            if (replay) brancher.importPooledSolution(Sample(booleanArrayOf(), longArrayOf(7L)), replay = true)

            val alternatives = brancher.nextBranch(SearchSession(emptyList()))

            val expected = if (replay) SearchDecision.IntAtMost(0, 7L) else SearchDecision.IntAtLeast(0, 1L)
            assertEquals(expected, alternatives?.first())
        }
    }

    private fun problemOf(vararg domains: IntDomain): Problem = Problem(
        numBoolVars = 0,
        numIntVars = domains.size,
        intDomains = arrayOf(*domains),
        factors = arrayOf<Factor>(),
    )

    @Test
    fun `branch observers receive accepted decisions at their committed depth`() {
        val attempts = ArrayList<SearchDecision>()
        val commits = ArrayList<Pair<SearchDecision, Int>>()
        val params = BacktrackParams(variableSelector = InputOrder, valueSelector = IndomainMin,
            componentFactory = { listOf(object : SearchComponent {}) },
            branchObserver = object : SearchBranchAttemptObserver {
                override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                    attempts.add(decision)
                }
                override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                    commits.add(decision to decisionLevel)
                }
            })

        val result = BacktrackSolver(problemOf(IntDomain(0, 1), IntDomain(0, 1)).bake()).solve(params)

        assertIs<SolveResult.Sat>(result)
        assertEquals(listOf<SearchDecision>(SearchDecision.IntAtMost(0, 0), SearchDecision.IntAtMost(1, 0)), attempts)
        assertEquals(attempts.mapIndexed { index, decision -> decision to index + 1 }, commits)
    }

    @Test
    fun `refuted branch attempts supply no commit callback`() {
        val attempts = ArrayList<SearchDecision>()
        val commits = ArrayList<SearchDecision>()
        val params = BacktrackParams(variableSelector = InputOrder, valueSelector = IndomainMin,
            componentFactory = {
                listOf(object : SearchComponent {
                    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                        if (context.decisionLevel > 0) ComponentResult.Conflict() else ComponentResult.Consistent
                })
            },
            branchObserver = object : SearchBranchAttemptObserver {
                override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                    attempts.add(decision)
                }
                override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                    commits.add(decision)
                }
            })

        val result = BacktrackSolver(problemOf(IntDomain(0, 1)).bake()).solve(params)

        assertIs<SolveResult.Unsat>(result)
        assertTrue(attempts.isNotEmpty())
        assertTrue(commits.isEmpty())
    }

    @Test
    fun `an interrupted branch assertion supplies no commit callback`() {
        var cancelled = false
        val commits = ArrayList<SearchDecision>()
        val params = BacktrackParams(variableSelector = InputOrder, valueSelector = IndomainMin,
            componentFactory = {
                listOf(object : SearchComponent {
                    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                        if (cancelled) ComponentResult.Indeterminate else ComponentResult.Consistent
                })
            },
            cancellation = ExecutionControl { cancelled }, branchObserver = object : SearchBranchAttemptObserver {
                override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                    cancelled = true
                }
                override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                    commits.add(decision)
                }
            })

        val result = BacktrackSolver(problemOf(IntDomain(0, 1)).bake()).solve(params)

        assertIs<SolveResult.Unknown>(result)
        assertTrue(cancelled)
        assertTrue(commits.isEmpty())
    }

    @Test
    fun `a cooperative pause should observe sharing without ending the search`() {
        val events = mutableListOf<String>()
        val exchange = object : ClauseExchange {
            override fun onRestart(session: PropagationSession) = Unit
            override fun onSearchEnd(session: PropagationSession) {
                events += "end"
            }
            override fun onSearchPause(session: PropagationSession) {
                events += "pause"
            }
        }

        CpSatisfactionTraversal(
            problemOf(IntDomain(0, 1)).bake(),
            BacktrackParams(clauseExchange = exchange),
            sink = null,
            solveContext = LpSolveContext.Production,
            slice = TraversalSlice(pauses = { true }, beforeBranch = { true }),
        ).use { it.next() }

        assertEquals(listOf("pause"), events)
    }

    @Test
    fun `a non-enumerable domain decision should split at the bounds midpoint`() {
        val wideHi = 3_000_000_000L
        val session = PropagationSession(problemOf(IntDomain(0, wideHi)))
        assertNull(session.intDomain(0).spanOrNull())
        val mid = boundsMidpoint(session.intDomain(0))
        // A wide domain must bisect, or it peels one value per level (O(span) depth).
        val out = splitIntAlternatives(session, VarRef.IntVar(0), preferred = 0L).first()
        assertEquals(SearchDecision.IntAtMost(0, mid), out)
        assertTrue(mid in 1L until wideHi)
    }

    @Test
    fun `a node whose every value is refuted should backtrack instead of surfacing as a model`() {
        // Each probe of v0 forces v1 = v2 and fails, so Impact offers no value.
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 1) },
            factors = arrayOf<Factor>(
                AllDifferent(intArrayOf(0, 1), domainMin = 0, domainSize = 2),
                AllDifferent(intArrayOf(1, 2), domainMin = 0, domainSize = 2),
                AllDifferent(intArrayOf(0, 2), domainMin = 0, domainSize = 2),
            ),
        )
        val result = BacktrackSolver(problem.bake()).solve(
            BacktrackParams(variableSelector = SmallestDomain, valueSelector = Impact(), randomSeed = 0L),
        )
        assertIs<SolveResult.Unsat>(result, "an odd cycle of disequalities over two values is infeasible")
    }

    @Test
    fun `a value probe that sees the deadline should ask the run to poll before it commits`() {
        val session = PropagationSession(problemOf(IntDomain(0, 3)), ExecutionControl { true })
        val params = BacktrackParams(variableSelector = SmallestDomain, valueSelector = Impact(), randomSeed = 0L)
        val brancher = BacktrackBrancher(session, params, sink = null, restart = RestartSchedule.from(params))
        val context = SearchSession(emptyList())

        val alternatives = brancher.nextBranch(context)

        assertTrue(!alternatives.isNullOrEmpty())
        assertTrue(context.consumeCancellationPollRequest())
        assertTrue(!session.probeCancelled)
    }

    @Test
    fun `an enumerable domain should split at the preferred value`() {
        val session = PropagationSession(problemOf(IntDomain(0, 10)))
        assertNotNull(session.intDomain(0).spanOrNull())
        val out = splitIntAlternatives(session, VarRef.IntVar(0), preferred = 0L).first()
        assertEquals(SearchDecision.IntAtMost(0, 0L), out)
    }

    @Test
    fun `random optimization should split a linked positive extent toward its lower end`() {
        val attempts = ArrayList<SearchDecision>()
        val params = BacktrackCatalog.byLabel("satOptimized").build(3L, null).copy(
            variableSelector = InputOrder, lpConfig = null,
            maxDecisions = 4, branchObserver = object : SearchBranchAttemptObserver {
                override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                    attempts.add(decision)
                }
            })
        val objective = LinearObjective(intCoefficients = longArrayOf(0, 1))

        BacktrackSolver(positiveLinkedEndProblem().bake()).minimize(objective, params)

        assertEquals(SearchDecision.IntAtMost(0, 7), attempts.first())
    }

    @Test
    fun `LP value ordering should take precedence over a compact linked end`() {
        val params = BacktrackCatalog.byLabel("satOptimized").build(3L, null).copy(variableSelector = InputOrder)
        val brancher = BacktrackBrancher(PropagationSession(positiveLinkedEndProblem()), params,
            sink = null, restart = RestartSchedule.from(params), preferCompactDiffnEnds = true,
            branching = object : BacktrackBranching {
                override fun orderValues(variable: VarRef, values: Sequence<Long>): Sequence<Long> =
                    sequenceOf(11L) + values
            })

        val alternatives = brancher.nextBranch(SearchSession(emptyList()))

        assertEquals(listOf(SearchDecision.IntAtMost(0, 11), SearchDecision.IntAtLeast(0, 12)), alternatives)
    }

    @Test
    fun `a replayed linked end should keep precedence over the compact fallback`() {
        val params = BacktrackCatalog.byLabel("satOptimized").build(3L, null).copy(variableSelector = InputOrder)
        val brancher = BacktrackBrancher(PropagationSession(positiveLinkedEndProblem()), params,
            sink = null, restart = RestartSchedule.from(params), preferCompactDiffnEnds = true)
        brancher.importPooledSolution(Sample(booleanArrayOf(), longArrayOf(10, 6, 30, 4, 2, 0)), replay = true)

        val alternatives = brancher.nextBranch(SearchSession(emptyList()))

        assertEquals(listOf(SearchDecision.IntAtMost(0, 10), SearchDecision.IntAtLeast(0, 11)), alternatives)
    }

    @Test
    fun `compact end ordering should follow a live non strict width through undo`() {
        val session = PropagationSession(positiveLinkedEndProblem(minimumWidth = 0))
        assertIs<PropagationResult.Implied>(session.seed(Assumptions.None))
        val params = BacktrackCatalog.byLabel("satOptimized").build(3L, null).copy(variableSelector = InputOrder)
        fun first(): SearchDecision? = BacktrackBrancher(session, params,
            sink = null, restart = RestartSchedule.from(params), preferCompactDiffnEnds = true)
            .nextBranch(SearchSession(emptyList()))?.firstOrNull()
        val withoutPositiveWidth = assertIs<SearchDecision.IntAtMost>(first()).upper
        assertTrue(withoutPositiveWidth > 7)

        assertIs<PropagationResult.Implied>(session.pinIntAtLeast(3, 2))
        val withPositiveWidth = first()
        session.popLast()

        assertEquals(SearchDecision.IntAtMost(0, 7), withPositiveWidth)
        assertEquals(SearchDecision.IntAtMost(0, withoutPositiveWidth), first())
    }

    @Test
    fun `compact linked end ordering should keep each value across midpoint holes`() {
        val domain = checkNotNull(IntDomain(2, 12).excludeValues(longArrayOf(3, 4, 5, 6, 7, 8, 10, 11)))
        val session = PropagationSession(positiveLinkedEndProblem(endDomain = domain))
        val values = BacktrackCatalog.byLabel("satOptimized").build(3L, null).valueSelector

        val ordered = values.values(session, VarRef.IntVar(0), Random(3L)).toList()

        assertEquals(2L, ordered.first())
        assertEquals(listOf(2L, 9L, 12L), ordered.sorted())
    }

    private fun positiveLinkedEndProblem(
        minimumWidth: Long = 2,
        endDomain: IntDomain = IntDomain(2, 12),
    ): Problem = Problem(0, 6, arrayOf(
        endDomain, IntDomain(0, 10), IntDomain(30, 30), IntDomain(minimumWidth, 4),
        IntDomain(2, 2), IntDomain(0, 0),
    ), arrayOf(
        Diffn(intArrayOf(1, 2), intArrayOf(5, 5), longArrayOf(), longArrayOf(1, 1),
            nonStrict = true, widthVars = intArrayOf(3, 4)),
        Linear(intArrayOf(1, 1, -1), intArrayOf(1, 3, 0), LinearOp.EQ, 0),
    ))

    @Test
    fun `a replayed point should lead an integer value order the selector would not choose`() {
        val brancher = minFirstBrancher(problemOf(IntDomain(0, 10)))
        brancher.importPooledSolution(Sample(booleanArrayOf(), longArrayOf(7L)), replay = true)

        val first = brancher.nextBranch(SearchSession(emptyList()))?.first()

        assertEquals(SearchDecision.IntAtMost(0, 7L), first)
    }

    @Test
    fun `a replayed point should lead a Boolean value order the selector would not choose`() {
        val brancher = minFirstBrancher(Problem(1, 0, emptyArray(), emptyArray()))
        brancher.importPooledSolution(Sample(booleanArrayOf(true), longArrayOf()), replay = true)

        val first = brancher.nextBranch(SearchSession(emptyList()))?.first()

        assertEquals(SearchDecision.Bool(Lit.make(0, true)), first)
    }

    @Test
    fun `a conflict on a hinted decision should end point replay`() {
        val brancher = minFirstBrancher(problemOf(IntDomain(0, 10)))
        brancher.importPooledSolution(Sample(booleanArrayOf(), longArrayOf(7L)), replay = true)
        val hinted = brancher.nextBranch(SearchSession(emptyList()))?.first()

        brancher.onConflict(hinted)

        assertEquals(SearchDecision.IntAtMost(0, 0L), brancher.nextBranch(SearchSession(emptyList()))?.first())
    }

    @Test
    fun `a prune without a decision should end point replay`() {
        val brancher = minFirstBrancher(problemOf(IntDomain(0, 10)))
        brancher.importPooledSolution(Sample(booleanArrayOf(), longArrayOf(7L)), replay = true)

        brancher.onConflict(null)

        assertEquals(SearchDecision.IntAtMost(0, 0L), brancher.nextBranch(SearchSession(emptyList()))?.first())
    }

    @Test
    fun `a conflict on an unhinted decision should keep point replay`() {
        val brancher = minFirstBrancher(problemOf(IntDomain(0, 10)))
        brancher.importPooledSolution(Sample(booleanArrayOf(), longArrayOf(7L)), replay = true)

        brancher.onConflict(SearchDecision.IntAtMost(0, 2L))

        assertEquals(SearchDecision.IntAtMost(0, 7L), brancher.nextBranch(SearchSession(emptyList()))?.first())
    }

    @Test
    fun `point replay should survive a restart`() {
        val brancher = minFirstBrancher(problemOf(IntDomain(0, 10)))
        brancher.importPooledSolution(Sample(booleanArrayOf(), longArrayOf(7L)), replay = true)

        brancher.onRestart(0L)

        assertEquals(SearchDecision.IntAtMost(0, 7L), brancher.nextBranch(SearchSession(emptyList()))?.first())
    }

    @Test
    fun `a found solution should end point replay`() {
        val brancher = minFirstBrancher(problemOf(IntDomain(0, 10)))
        brancher.importPooledSolution(Sample(booleanArrayOf(), longArrayOf(7L)), replay = true)

        brancher.onSolution(Sample(booleanArrayOf(), longArrayOf(3L)))

        assertEquals(SearchDecision.IntAtMost(0, 0L), brancher.nextBranch(SearchSession(emptyList()))?.first())
    }

    private fun minFirstBrancher(problem: Problem): BacktrackBrancher {
        val params = BacktrackParams(variableSelector = InputOrder, valueSelector = IndomainMin, randomSeed = 0L)
        return BacktrackBrancher(PropagationSession(problem), params, sink = null,
            restart = RestartSchedule.from(params))
    }
}
