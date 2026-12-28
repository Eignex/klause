package com.eignex.klause.meta.coreguided

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.selector.DomWdeg
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.RegressionVariableSelector
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CoreGuidedSearchSessionTest {
    @Test
    fun `the next objective query consumes an incidental clause after extension`() {
        val source = repeatedQueryProblem()
        val objective = LinearObjective(longArrayOf(0, 0, 0, 1, 2))
        val params = inputOrderParams().copy(nativeSat = false)
        val retained = CoreGuidedSearch(source, objective, params, LpSolveContext.Production, stratify = false)
        val control = CoreGuidedSearch(source, objective, params,
            LpSolveContext.Production, stratify = false, retainQueryLearning = false)

        val withLearning = retained.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }
        val withoutLearning = control.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(1.0, assertIs<MinimizeResult.Optimal>(withLearning).objective)
        assertEquals(1.0, assertIs<MinimizeResult.Optimal>(withoutLearning).objective)
        assertTrue(retained.stats.search.nodes.sum < control.stats.search.nodes.sum)
    }

    @Test
    fun `retained clauses keep the premise of a released objective pin`() {
        val source = repeatedQueryProblem(conditional = true)
        val objective = LinearObjective(longArrayOf(0, 0, 0, 1, 2))
        val search = CoreGuidedSearch(
            source, objective, inputOrderParams().copy(nativeSat = false), LpSolveContext.Production, stratify = false,
        )

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimum = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(1.0, optimum.objective)
        assertFalse(optimum.sample.boolValue(0))
        assertTrue(optimum.sample.boolValue(3))
        assertTrue(checkNotNull(search.stats.search.learning["coreQueryLearningRetained"]) > 0L)
    }

    @Test
    fun `a retained clause resolves an earlier threshold after another extension`() {
        val factors = buildList<Factor> {
            add(Clause(intArrayOf(Lit.make(3, true), Lit.make(4, true))))
            for (signs in 0..3) {
                for (term in 3..4) {
                    add(Clause(intArrayOf(Lit.make(0, true), Lit.make(term, true),
                        Lit.make(1, signs and 1 == 0), Lit.make(2, signs and 2 == 0))))
                    add(Clause(intArrayOf(Lit.make(5, true), Lit.make(term, true),
                        Lit.make(6, signs and 1 == 0), Lit.make(7, signs and 2 == 0))))
                }
            }
        }
        val source = Problem(8, 0, emptyArray(), factors).bake()
        val objective = LinearObjective(longArrayOf(0, 0, 0, 10, 10, 1))
        val rootValues = mutableListOf<Boolean?>()
        val selector = object : VariableSelector by InputOrder {
            override fun fresh(): VariableSelector = this

            override fun onSessionCreated(session: PropagationSession) {
                rootValues += session.boolValue(0)
            }
        }
        val search = CoreGuidedSearch(source, objective, inputOrderParams(selector).copy(nativeSat = false),
            LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        assertEquals(11.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertEquals(listOf(null, null, true), rootValues)
    }

    @Test
    fun `cancellation between queries preserves reusable clauses and caller pins`() {
        val source = repeatedQueryProblem()
        val objective = LinearObjective(longArrayOf(0, 0, 0, 1, 2, 0, 0, 1))
        var stopped = false
        val params = inputOrderParams().copy(
            nativeSat = false,
            assumptions = Assumptions(bools = mapOf(7 to false)), objectiveLowerBoundSink = { stopped = true },
        )
        val search = CoreGuidedSearch(source, objective, params, LpSolveContext.Production, stratify = false)
        val cancellation = ExecutionControl { stopped }

        val paused = search.runSlice(cancellation, Long.MAX_VALUE, -1L) {}
        val beforeResume = search.work
        stopped = false
        val result = search.use { it.runSlice(cancellation, Long.MAX_VALUE, -1L) {} }

        assertNull(paused)
        val optimum = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(1.0, optimum.objective)
        assertFalse(optimum.sample.boolValue(7))
        assertTrue(search.work >= beforeResume)
        assertTrue(checkNotNull(search.stats.search.learning["coreQueryLearningConsumed"]) > 0L)
    }

    @Test
    fun `persistent native session survives totalizer extensions and retains learned clauses`() {
        val source = repeatedQueryProblem()
        val objective = LinearObjective(longArrayOf(0, 0, 0, 1, 2))
        var sessionsOpened = 0
        val selector = object : VariableSelector by InputOrder {
            override fun fresh(): VariableSelector = this
            override fun onSessionCreated(session: PropagationSession) {
                sessionsOpened++
            }
        }
        val persistent = CoreGuidedSearch(
            source, objective, inputOrderParams(selector), LpSolveContext.Production, stratify = false,
        )
        val control = CoreGuidedSearch(
            source, objective, inputOrderParams().copy(nativeSat = false), LpSolveContext.Production,
            stratify = false, retainQueryLearning = false,
        )

        val persistentResult = persistent.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }
        val controlResult = control.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimum = assertIs<MinimizeResult.Optimal>(persistentResult)
        assertEquals(1.0, optimum.objective)
        assertEquals(1.0, assertIs<MinimizeResult.Optimal>(controlResult).objective)
        assertEquals(1, sessionsOpened)
        assertTrue(persistent.stats.search.nodes.sum < control.stats.search.nodes.sum)
    }

    @Test
    fun `persistent native session grows across page boundaries and totalizer tails to exact optimum`() {
        // 8 cliques of 6 variables where at least 3 variables per clique must be true (exact optimum = 24),
        // allocating > 260 totalizer auxiliary Booleans across watch and column page boundaries under a tight cap.
        val cliques = 8
        val cliqueSize = 6
        val numVars = cliques * cliqueSize
        val clauses = ArrayList<Factor>()
        for (c in 0 until cliques) {
            val base = c * cliqueSize
            for (i in 0 until cliqueSize) {
                for (j in i + 1 until cliqueSize) {
                    for (k in j + 1 until cliqueSize) {
                        for (l in k + 1 until cliqueSize) {
                            clauses.add(Clause(intArrayOf(
                                Lit.make(base + i, true),
                                Lit.make(base + j, true),
                                Lit.make(base + k, true),
                                Lit.make(base + l, true),
                            )))
                        }
                    }
                }
            }
        }
        val problem = Problem(numVars, 0, emptyArray(), clauses).bake()
        val objective = LinearObjective(LongArray(numVars) { 1L })
        var sessionsOpened = 0
        val defaultSelector = BacktrackParams(randomSeed = 0L).variableSelector
        val countingSelector = object : VariableSelector by defaultSelector {
            override fun fresh(): VariableSelector = this
            override fun onSessionCreated(session: PropagationSession) {
                sessionsOpened++
                defaultSelector.onSessionCreated(session)
            }
        }
        val params = BacktrackParams(
            randomSeed = 0L,
            variableSelector = countingSelector,
            maxLearnedClauses = 8,
            phaseSaving = true,
            targetPhasing = true,
        )
        val search = CoreGuidedSearch(problem, objective, params, LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimum = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(24L, objective.evaluateLong(optimum.sample))
        assertEquals(BigFraction.ofLong(24L), search.lowerBound)
        assertEquals(1, sessionsOpened)
    }

    @Test
    fun `persistent native session preserves caller pins across incremental totalizer additions`() {
        val clauses = arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true))),
        )
        val problem = Problem(4, 0, emptyArray(), clauses).bake()
        val objective = LinearObjective(longArrayOf(1, 2, 3, 4))
        var sessionsOpened = 0
        val selector = object : VariableSelector by InputOrder {
            override fun fresh(): VariableSelector = this
            override fun onSessionCreated(session: PropagationSession) {
                sessionsOpened++
            }
        }
        val params = BacktrackParams(
            randomSeed = 0L,
            variableSelector = selector,
            assumptions = Assumptions(bools = mapOf(0 to false)),
        )
        val search = CoreGuidedSearch(problem, objective, params, LpSolveContext.Production, stratify = false)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimum = assertIs<MinimizeResult.Optimal>(result)
        assertFalse(optimum.sample.boolValue(0))
        assertEquals(5L, objective.evaluateLong(optimum.sample))
        assertEquals(1, sessionsOpened)
    }

    @Test
    fun `persistent core search should grow regression selector across totalizers`() =
        assertPersistentCoreSearchGrowsSelector(RegressionVariableSelector.linUcb())

    @Test
    fun `persistent core search should grow domwdeg selector across totalizers`() =
        assertPersistentCoreSearchGrowsSelector(DomWdeg())

    private fun assertPersistentCoreSearchGrowsSelector(selector: VariableSelector) {
        val clauses = buildList {
            for (i in 0 until 6) {
                add(Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 1) % 6, true))))
                add(Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 2) % 6, true))))
            }
        }
        val problem = boolProblem(6, *clauses.toTypedArray()).bake()
        val objective = LinearObjective(LongArray(6) { 1L })
        val params = BacktrackParams(randomSeed = 0L, variableSelector = selector)
        val search = CoreGuidedSearch(problem, objective, params, LpSolveContext.Production)

        val optimal = assertIs<MinimizeResult.Optimal>(
            search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
        )

        assertEquals(4L, objective.evaluateLong(optimal.sample))
    }

    @Test
    fun `boolean core search with explicit integer row learning should rebuild cleanly to optimum`() {
        val clauses = buildList {
            for (i in 0 until 5) {
                add(Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 1) % 5, true))))
            }
        }
        val problem = boolProblem(5, *clauses.toTypedArray()).bake()
        val objective = LinearObjective(LongArray(5) { 1L })
        val params = BacktrackParams(randomSeed = 0L, integerRowLearning = true)
        val search = CoreGuidedSearch(problem, objective, params, LpSolveContext.Production)

        val optimal = assertIs<MinimizeResult.Optimal>(
            search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
        )

        assertEquals(3L, objective.evaluateLong(optimal.sample))
    }

    @Test
    fun `persistent core search with root probing enabled should handle incremental aux variables`() {
        val clauses = buildList {
            for (i in 0 until 6) {
                add(Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 1) % 6, true))))
                add(Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 2) % 6, true))))
            }
        }
        val problem = boolProblem(6, *clauses.toTypedArray()).bake()
        val objective = LinearObjective(LongArray(6) { 1L })
        val params = BacktrackParams(
            randomSeed = 0L,
            rootSimplification = true,
            rootProbeBatch = 16,
            inprocessingInterval = 1L,
        )
        val search = CoreGuidedSearch(problem, objective, params, LpSolveContext.Production)

        val optimal = assertIs<MinimizeResult.Optimal>(
            search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} },
        )

        assertEquals(4L, objective.evaluateLong(optimal.sample))
    }
}
