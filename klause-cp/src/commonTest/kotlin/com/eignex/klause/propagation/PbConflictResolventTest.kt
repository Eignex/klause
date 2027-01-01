package com.eignex.klause.propagation

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.factor.bool.PseudoBooleanPropagator
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.search.AssumptionSearchResult
import com.eignex.klause.solver.search.BooleanBranching
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchDecisionBudget
import com.eignex.klause.solver.search.SearchRestartPolicy
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchRunObserver
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class PbConflictResolventTest {
    // Branches the first five Booleans in index order, the first one true first and the rest false first.
    private val trueThenFalseBranching = BooleanBranching { context ->
        (0 until 5).firstOrNull { context.boolValue(it) == null }?.let { variable ->
            val first = variable == 0
            listOf(SearchDecision.Bool(Lit.make(variable, first)), SearchDecision.Bool(Lit.make(variable, !first)))
        }
    }

    private fun assertLearnedPbReason(native: PropagationSession, variable: Int) {
        val state = native.explanationState
        val reason = state.boolReason[variable]
        assertTrue(reason in state.baseFactorCount until state.totalFactorCount)
        val factor = state.factorAt(reason)
        assertTrue(factor is PseudoBooleanPropagator || factor is LearnedExactPbPropagator)
    }

    @Test
    fun `an exhausted arithmetic allowance should preserve clause analysis`() {
        for (limits in listOf(ArithmeticLearningLimits(work = 0), ArithmeticLearningLimits(allocationBytes = 0))) {
            val row = Cardinality(intArrayOf(Lit.make(0, false), Lit.make(1, false)), min = 1, max = 2)
            val state = PropagationState(Problem(2, 0, emptyArray(), arrayOf(row)), Assumptions.None, pbLearning = true)
            state.arithmeticLearningLimits = limits
            state.currentLevel = 1
            assertTrue(state.pinBool(0, true))
            assertTrue(state.pinBool(1, true))

            val result = state.conflictAnalyzer.analyze(0)

            assertIs<ConflictAnalyzer.AnalysisResult.Learned>(result)
            assertTrue(!state.runCancelled)
            assertTrue(state.pbDeclinesResource > 0L)
        }
    }

    @Test
    fun `guarded counting rows should be consumed without strengthening inactive siblings`() {
        for (scale in listOf(bigIntOf(1), bigIntOf(Long.MAX_VALUE) + bigIntOf(1))) {
            for (truth in listOf(false, true)) {
                val bound = scale * bigIntOf(2) - bigIntOf(if (truth) 0 else 1)
                val native = PropagationSession(Problem(6, 0, emptyArray(), arrayOf(
                    ReifiedPseudoBoolean(5, Array(4) { scale }, intArrayOf(Lit.make(0, false),
                        Lit.make(2, true), Lit.make(3, true), Lit.make(4, true)),
                        if (truth) PbOp.GE else PbOp.LE, bound),
                    Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
                    Clause(intArrayOf(Lit.make(1, true), Lit.make(3, false))),
                )), pbLearning = true)
                val shared = startedSession(
                    6, CpSearchComponent(native), decisions = listOf(SearchDecision.Bool(Lit.make(5, truth))),
                )

                assertIs<SearchResult.Satisfied>(shared.solve(6, booleanBranching = trueThenFalseBranching))

                shared.popTo(0)
                assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(Lit.make(5, truth))))
                assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(Lit.make(0, true))))
                assertLearnedPbReason(native, 1)
                shared.popTo(0)
                assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(Lit.make(5, !truth))))
                assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(Lit.make(0, true))))
                assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(Lit.make(1, false))))
            }
        }
    }

    @Test
    fun `wide original sources should produce arithmetic learning in ordinary traversal`() {
        val weight = bigIntOf(Long.MAX_VALUE) + bigIntOf(1)
        val native = PropagationSession(Problem(5, 0, emptyArray(), arrayOf(
            PseudoBoolean(Array(4) { weight }, intArrayOf(Lit.make(0, false), Lit.make(2, true),
                Lit.make(3, true), Lit.make(4, true)), PbOp.GE, weight * bigIntOf(2)),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(3, false))),
        )), pbLearning = true)
        val shared = startedSession(5, CpSearchComponent(native))

        assertIs<SearchResult.Satisfied>(shared.solve(5, booleanBranching = trueThenFalseBranching))

        shared.popTo(0)
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(Lit.make(0, true))))
        assertLearnedPbReason(native, 1)
    }

    @Test
    fun `cancellation should withhold the learned result`() {
        val state = PropagationState(Problem(2, 1, arrayOf(IntDomain(0, 10)), emptyArray()),
            Assumptions.None, pbLearning = true)
        state.currentLevel = 1
        state.pinBool(0, true)
        state.pinBool(1, true)
        state.finiteWork.cancellation = ExecutionControl { true }

        val result = state.conflictAnalyzer.analyzeConflictClause(intArrayOf(Lit.make(0, false), Lit.make(1, false)))

        assertIs<ConflictAnalyzer.AnalysisResult.NotApplicable>(result)
        assertTrue(state.runCancelled)
    }

    @Test
    fun `the same counting conflict should store and consume PB through shared traversal`() {
        for (mode in 0..3) {
            val booleanCount = if (mode == 3) 6 else 5
            val factors = buildList<Factor> {
                add(Cardinality(intArrayOf(Lit.make(0, false), Lit.make(2, true),
                    Lit.make(3, true), Lit.make(4, true)), min = 2, max = 4))
                add(Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))))
                add(Clause(intArrayOf(Lit.make(1, true), Lit.make(3, false))))
                if (mode >= 2) add(Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 5))
            }
            val native = PropagationSession(
                Problem(booleanCount, if (mode == 0) 0 else 1,
                    if (mode == 0) emptyArray() else arrayOf(IntDomain(0, 10)), factors.toTypedArray()),
                pbLearning = true,
            )
            if (mode == 3) assertIs<PropagationResult.Implied>(native.seed(Assumptions.None.withBool(5, true)))
            val cp = CpSearchComponent(native)
            cp.rebase()
            val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(booleanCount))
            var consumed = false
            var restarted = false
            val restart = object : SearchRestartPolicy {
                override fun shouldRestart(decisionsThisRun: Long): Boolean = mode == 3 && consumed && !restarted
                override fun onRestart() {
                    restarted = true
                }
            }
            val observer = object : SearchRunObserver {
                override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                    val state = native.explanationState
                    for (variable in 0 until 5) {
                        val fid = state.boolReason[variable]
                        if (fid >= state.baseFactorCount && fid < state.totalFactorCount &&
                            state.factorAt(fid) is PseudoBooleanPropagator
                        ) consumed = true
                    }
                }
            }

            assertIs<ComponentResult.Consistent>(shared.initialize())
            assertIs<SearchResult.Satisfied>(shared.solve(booleanCount, SearchSolveParams(restart = restart),
                booleanBranching = trueThenFalseBranching, observer = observer))

            val learned = native.explanationState.learned
            assertTrue((0 until learned.size).any { learned[it] is PseudoBooleanPropagator }, "mode=$mode")
            assertTrue(consumed, "mode=$mode")
            if (mode == 3) {
                assertTrue(restarted)
                shared.popTo(0)
                assertEquals(true, native.boolValue(5))
            }
        }
    }

    @Test
    fun `an atom introduced only by a pivot reason should retain clause fallback`() {
        for (late in listOf(false, true)) {
            val state = PropagationState(Problem(3, 1, arrayOf(IntDomain(0, 10)), emptyArray()),
                Assumptions.None, pbLearning = true)
            state.undoLogging = true
            val atom = if (late) -1 else state.atomVarGe(0, 5)
            assertTrue(state.setIntMinAsDecision(0, 5))
            val bound = if (late) state.atomVarGe(0, 5) else atom
            val premise = Lit.make(bound, false)
            state.currentLevel = 2
            assertTrue(state.pinBool(0, true))
            assertTrue(state.pinBool(1, true, intArrayOf(premise)))
            assertTrue(state.pinBool(2, true, intArrayOf(Lit.make(0, false))))

            val learned = state.conflictAnalyzer.analyzeConflictClause(
                intArrayOf(Lit.make(1, false), Lit.make(2, false)),
            )

            assertIs<ConflictAnalyzer.AnalysisResult.Learned>(learned)
            assertTrue(learned.literals.contains(premise))
        }
    }

    @Test
    fun `a mixed feasible witness should satisfy the connected source relation`() {
        val native = PropagationSession(Problem(2, 1, arrayOf(IntDomain(0, 10)), arrayOf(
            Cardinality.exactlyOne(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 5),
        )), pbLearning = true)
        val shared = startedSession(2, CpSearchComponent(native))

        assertIs<SearchResult.Satisfied>(shared.solve(2))

        assertEquals(native.boolValue(0), native.intDomain(0).min <= 5)
        assertEquals(native.intDomain(0).min, native.intDomain(0).max)
    }

    @Test
    fun `a seed atom should not enter Boolean assertion indexing`() {
        val native = PropagationSession(Problem(1, 2, arrayOf(IntDomain(0, 10), IntDomain(0, 10)), arrayOf(
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 6),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.LE, 3),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
        )), pbLearning = true)

        val conflict = assertIs<PropagationResult.Unsat>(native.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(conflict.learnedClause)
        assertEquals(listOf(Lit.make(0, false)), learned.literals.toList())
    }

    @Test
    fun `a learned PB row should keep more than sixteen terms`() {
        val width = 20
        val factors = buildList<Factor> {
            add(Cardinality(intArrayOf(Lit.make(0, false), Lit.make(2, true), Lit.make(3, true), Lit.make(4, true)) +
                IntArray(width) { Lit.make(it + 5, true) }, min = 2, max = width + 4))
            add(Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))))
            add(Clause(intArrayOf(Lit.make(1, true), Lit.make(3, false))))
            repeat(width) { add(Clause(intArrayOf(Lit.make(0, false), Lit.make(it + 5, false)))) }
        }
        val native = PropagationSession(Problem(width + 5, 0, emptyArray(), factors.toTypedArray()), pbLearning = true)
        assertIs<PropagationResult.Implied>(native.pinBool(0, true))

        val conflict = assertIs<PropagationResult.Unsat>(native.pinBool(1, false))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertEquals(width + 3, learned.literals.size)
    }

    @Test
    fun `a PB derivation should resolve more than sixteen reasons`() {
        val width = 20
        val factors = buildList<Factor> {
            add(Cardinality(intArrayOf(Lit.make(0, false), Lit.make(2, true)) +
                IntArray(width) { Lit.make(it + 3, true) }, min = 2, max = width + 2))
            repeat(width) { add(Clause(intArrayOf(Lit.make(1, true), Lit.make(it + 3, false)))) }
        }
        val native = PropagationSession(Problem(width + 3, 0, emptyArray(), factors.toTypedArray()), pbLearning = true)
        assertIs<PropagationResult.Implied>(native.pinBool(0, true))

        val conflict = assertIs<PropagationResult.Unsat>(native.pinBool(1, false))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertEquals(3, learned.literals.size)
    }

    @Test
    fun `cancellation during a PB derivation should withhold the row and keep the session usable`() {
        val width = 64
        val factors = buildList<Factor> {
            add(Cardinality(intArrayOf(Lit.make(0, false), Lit.make(2, true)) +
                IntArray(width) { Lit.make(it + 3, true) }, min = 2, max = width + 2))
            repeat(width) { add(Clause(intArrayOf(Lit.make(1, true), Lit.make(it + 3, false)))) }
        }
        val native = PropagationSession(Problem(width + 3, 0, emptyArray(), factors.toTypedArray()), pbLearning = true)
        var armed = false
        var polls = 0
        val cp = CpSearchComponent(native)
        val shared = SearchSession(listOf(cp), atoms = SearchAtomRegistry(width + 3),
            cancellation = ExecutionControl { armed && ++polls >= 10 })
        assertIs<ComponentResult.Consistent>(shared.initialize())
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(Lit.make(0, true))))
        armed = true

        assertIs<ComponentResult.Conflict>(shared.push(SearchDecision.Bool(Lit.make(1, false))))

        assertIs<ConflictAnalyzer.AnalysisResult.NotApplicable>(cp.lastConflict?.learnedClause)
        shared.popTo(1)
        armed = false
        assertIs<ComponentResult.Conflict>(shared.push(SearchDecision.Bool(Lit.make(1, false))))
        assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(cp.lastConflict?.learnedClause)
    }

    @Test
    fun `a retained PB row should supply an arithmetic premise to a later conflict`() {
        for (scale in listOf(bigIntOf(1), bigIntOf(Long.MAX_VALUE) + bigIntOf(1))) {
            val native = PropagationSession(Problem(5, 0, emptyArray(), arrayOf(
                Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
                Clause(intArrayOf(Lit.make(1, true), Lit.make(3, false))),
            )), pbLearning = true)
            assertIs<PropagationResult.Implied>(native.addLearnedPb(Array(4) { scale }, intArrayOf(Lit.make(0, false),
                Lit.make(2, true), Lit.make(3, true), Lit.make(4, true)), scale * bigIntOf(2), 3))
            assertIs<PropagationResult.Implied>(native.pinBool(0, true))
            val conflict = assertIs<PropagationResult.Unsat>(native.pinBool(1, false))
            val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
            native.popToLevel(learned.backjumpLevel)

            assertIs<PropagationResult.Implied>(native.addLearnedPb(learned.weights, learned.literals,
                learned.degree, learned.lbd))

            assertEquals(true, native.boolValue(1))
        }
    }

    @Test
    fun `a peer published premise should decline mixed PB admission`() {
        val native = PropagationSession(Problem(5, 1, arrayOf(IntDomain(0, 10)), arrayOf(
            Cardinality(intArrayOf(Lit.make(0, false), Lit.make(2, true), Lit.make(3, true), Lit.make(4, true)),
                min = 2, max = 4),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(3, false))),
        )), pbLearning = true)
        val peer = object : SearchComponent {
            override fun initialize(context: SearchContext): ComponentResult =
                context.publish(SearchDecision.Bool(Lit.make(0, true)))
        }
        val cp = CpSearchComponent(native)
        val shared = startedSession(5, peer, cp)
        assertIs<ComponentResult.Conflict>(shared.push(SearchDecision.Bool(Lit.make(1, false))))
        assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(cp.lastConflict?.learnedClause)

        assertFalse(cp.prefersNativeConflictAnalysis)
    }

    @Test
    fun `a single component session should prefer native conflict analysis when integer columns exist`() {
        for (domain in listOf(IntDomain(0, 0), IntDomain(0, 10))) {
            val native = PropagationSession(Problem(3, 1, arrayOf(domain), arrayOf(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false))),
            )), pbLearning = false)
            val cp = CpSearchComponent(native)
            val shared = startedSession(3, cp, decisions = listOf(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Conflict>(shared.push(SearchDecision.Bool(Lit.make(1, true))))

            assertTrue(cp.prefersNativeConflictAnalysis)
        }
    }

    @Test
    fun `a Boolean objective cutoff should supply a PB row during conflict analysis`() {
        val native = PropagationSession(Problem(5, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(3, true))),
        )), nativeSat = false, pbLearning = true)
        native.holdObjectiveCutoff(longArrayOf(1, 0, 1, 1, 1), LongArray(0))
        assertIs<PropagationResult.Implied>(native.tightenObjectiveCutoff(bigIntOf(2)))
        assertIs<PropagationResult.Implied>(native.pinBool(0, true))

        val conflict = assertIs<PropagationResult.Unsat>(native.pinBool(1, false))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertEquals(1, learned.backjumpLevel)
        native.popToLevel(learned.backjumpLevel)
        assertIs<PropagationResult.Implied>(native.addLearnedPb(
            learned.weights, learned.literals, learned.degree, learned.lbd,
        ))
        assertEquals(true, native.boolValue(1))
    }

    @Test
    fun `a general lane dense Boolean cutoff conflict should weaken excess non-falsified terms`() {
        val totalVars = 80
        val session = PropagationSession(
            Problem(
                totalVars, 0, emptyArray(),
                arrayOf(
                    Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
                    Clause(intArrayOf(Lit.make(0, false), Lit.make(3, true))),
                ),
            ),
            nativeSat = false,
            pbLearning = true,
        )
        val weights = LongArray(totalVars) { if (it == 0) 0L else 1L }
        session.holdObjectiveCutoff(weights, LongArray(0))
        assertIs<PropagationResult.Implied>(session.tightenObjectiveCutoff(bigIntOf(2)))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))
        for (v in 10 until 50) assertIs<PropagationResult.Implied>(session.pinBool(v, false))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertEquals(1, learned.backjumpLevel)
        assertTrue(learned.literals.size <= 4, "expected compact PB row, got ${learned.literals.size}")
        session.popToLevel(learned.backjumpLevel)
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(learned.weights, learned.literals, learned.degree, learned.lbd),
        )
        assertEquals(false, session.boolValue(0))
    }

    @Test
    fun `a level-zero PB contradiction derived during search should report contradiction`() {
        val session = PropagationSession(Problem(3, 0, emptyArray(), arrayOf(
            Cardinality(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, true)), min = 2, max = 3),
            Cardinality(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false)), min = 2, max = 3),
        )), pbLearning = true)

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(conflict.learnedClause)
        assertTrue(learned.isContradiction)
        assertTrue(learned.asserting)
        assertEquals(0, learned.backjumpLevel)
    }

    @Test
    fun `a multi-literal lower-level PB conflict should backjump instead of declining`() {
        val session = PropagationSession(Problem(7, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            PseudoBoolean(
                longArrayOf(2, 3, 3, 3, 1),
                intArrayOf(Lit.make(0, false), Lit.make(2, false), Lit.make(3, true), Lit.make(4, true),
                    Lit.make(5, true)),
                PbOp.GE,
                6L,
            ),
            PseudoBoolean(
                longArrayOf(2, 3, 3, 3, 1),
                intArrayOf(Lit.make(1, false), Lit.make(2, true), Lit.make(3, false), Lit.make(4, false),
                    Lit.make(6, true)),
                PbOp.GE,
                6L,
            ),
        )), pbLearning = true)
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(2, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertTrue(learned.asserting)
        assertEquals(1, learned.backjumpLevel)
        session.popToLevel(learned.backjumpLevel)
        assertIs<PropagationResult.Unsat>(
            session.addLearnedPb(learned.weights, learned.literals, learned.degree, learned.lbd),
        )
    }

    @Test
    fun `PB resolution should stop as soon as the resolvent becomes asserting`() {
        // Level 1: p=true (var 0), q=true (var 1). Level 2: d=true (var 2) forces a=false (var 3), b=false (var 4),
        // c=false (var 5); var 6 is unassigned. Cancelling c then b produces 2*a + 4*!d + 2*!q + z >= 4, already
        // asserting !d at level 1 while both a and d remain live at level 2, so p is not pulled in.
        val session = PropagationSession(Problem(7, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(2, false), Lit.make(0, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(1, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(5, false))),
            PseudoBoolean(
                longArrayOf(2, 2, 2, 1),
                intArrayOf(Lit.make(3, true), Lit.make(4, true), Lit.make(5, true), Lit.make(6, true)),
                PbOp.GE,
                4L,
            ),
        )), pbLearning = true)
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        assertIs<PropagationResult.Implied>(session.pinBool(1, true))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(2, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertTrue(learned.asserting)
        assertEquals(2, learned.backjumpLevel)
        assertFalse(learned.literals.any { Lit.variable(it) == 0 }, "over-resolved into var 0")
        session.popToLevel(learned.backjumpLevel)
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(learned.weights, learned.literals, learned.degree, learned.lbd),
        )
        assertEquals(false, session.boolValue(2))
    }

    @Test
    fun `PB learning under an assumption should prove the optimum instead of repeating one conflict`() {
        val problem = Problem(5, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(3, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
        ))
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 0L, 1L, 1L, -2L))
        var polls = 0
        val params = BacktrackParams(
            randomSeed = 2L,
            pbLearning = true,
            assumptions = Assumptions(bools = mapOf(4 to true)),
            nodeBudget = NodeBudget(500L),
            cancellation = ExecutionControl { ++polls > 10_000 },
        )

        val result = BacktrackSolver(problem.bake()).minimize(objective, params)

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(0.0, optimal.objective)
        assertTrue(optimal.sample.boolValue(4))
    }

    @Test
    fun `PB learning under a conditioned assumption query should resolve above the assumption floor`() {
        val problem = Problem(5, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(3, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
            PseudoBoolean(
                longArrayOf(1L, 1L, 1L, 2L),
                intArrayOf(Lit.make(0, false), Lit.make(2, false), Lit.make(3, false), Lit.make(4, true)),
                PbOp.GE,
                4L,
            ),
        ))
        val native = PropagationSession(problem, pbLearning = true)
        val cp = CpSearchComponent(native)
        val session = SearchSession(listOf(cp))
        assertIs<ComponentResult.Consistent>(session.initialize())
        var remainingDecisions = 64L

        val result = session.solveWithAssumptions(
            assumptions = intArrayOf(Lit.make(4, true)),
            numBoolVars = 5,
            params = SearchSolveParams(),
            booleanBranching = trueThenFalseBranching,
            decisionBudget = SearchDecisionBudget { --remainingDecisions >= 0L },
        )

        assertIs<AssumptionSearchResult.Unsatisfiable>(result)
        assertTrue(remainingDecisions > 0L)
    }

    @Test
    fun `wide PB learning under an assumption should require assertion at or above the assumption floor`() {
        val scale = bigIntOf(1L shl 60) * bigIntOf(1L shl 4)
        val two = scale + scale
        val four = two + two
        val session = PropagationSession(Problem(5, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(3, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
        )), pbLearning = true)
        assertIs<PropagationResult.Implied>(session.addLearnedPb(
            arrayOf(scale, scale, scale, two),
            intArrayOf(Lit.make(0, false), Lit.make(2, false), Lit.make(3, false), Lit.make(4, true)),
            four,
            lbd = 1,
            permanent = true,
        ))
        assertIs<PropagationResult.Implied>(session.pinBool(4, true))
        session.explanationState.assertionFloor = 1

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(0, true))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        assertTrue(learned.asserting)
        assertEquals(1, learned.backjumpLevel)
        session.popToLevel(learned.backjumpLevel)
        assertIs<PropagationResult.Unsat>(
            session.addLearnedPb(learned.weights, learned.literals, learned.degree, learned.lbd),
        )
    }
}
