package com.eignex.klause.solver.search

import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SearchRunTest {
    @Test
    fun `cancellation before blocking a retry model should preserve pending coverage`() {
        var checks = 0
        var cancelled = false
        val session = initializedSession(freeBooleans(1), leafCheck {
            if (++checks <= 2) ComponentCheck.Indeterminate else ComponentCheck.Feasible
        }, cancellation = ExecutionControl { cancelled })
        val run = session.openRun(1, modelContinuation = SearchModelContinuation.BlockAtRoot,
            lifecycle = object : SearchRunLifecycle {
                override fun onCancellation(context: SearchContext): SearchRunDisposition =
                    SearchRunDisposition.Exhausted
            })
        assertIs<SearchRunEvent.Satisfied>(run.next())
        cancelled = true

        val result = run.next()

        assertIs<SearchRunEvent.Indeterminate.Component>(result)
        assertEquals(3, checks)
    }

    @Test
    fun `resolved retries should block models shared by overlapping retained prefixes`() {
        var declined = 0
        var requestRestart = false
        var restarted = false
        var blocked = 0
        val cp = freeBooleans(2)
        val checker = leafCheck { context ->
            if (context.boolValue(0) == false && context.boolValue(1) == false) {
                return@leafCheck if (++declined <= 2) ComponentCheck.Indeterminate else ComponentCheck.Feasible
            }
            requestRestart = true
            ComponentCheck.Infeasible()
        }
        val restart = object : SearchRestartPolicy {
            override fun shouldRestart(decisionsThisRun: Long): Boolean = requestRestart && !restarted
            override fun onRestart() {
                restarted = true
            }
        }
        val branching = object : BooleanBranching {
            override fun alternatives(context: SearchContext): List<SearchDecision>? {
                val order = if (restarted) listOf(1, 0) else listOf(0, 1)
                val variable = order.firstOrNull { context.boolValue(it) == null } ?: return null
                return listOf(SearchDecision.Bool(Lit.make(variable, false)),
                    SearchDecision.Bool(Lit.make(variable, true)))
            }
        }
        val session = initializedSession(cp, checker)
        val run = session.openRun(2, SearchSolveParams(maxDecisions = 32L, restart = restart),
            booleanBranching = branching, modelContinuation = SearchModelContinuation.BlockAtRoot,
            lifecycle = object : SearchRunLifecycle {
                override fun onModelBlocked(context: SearchContext): SearchRunDisposition {
                    blocked++
                    return SearchRunDisposition.Continue
                }
            })

        val model = assertIs<SearchRunEvent.Satisfied>(run.next()).model
        val terminal = run.next()

        assertEquals(false, model.valueOf(SearchBoolValue(0)))
        assertEquals(false, model.valueOf(SearchBoolValue(1)))
        assertIs<SearchRunEvent.Exhausted>(terminal)
        assertEquals(3, declined)
        assertEquals(1, blocked)
    }

    @Test
    fun `rejected replay accounting should not publish a decision commit`() {
        var recorded = 0
        var commits = 0
        val controls = SearchExecutionControlAdapter(accounting = object : SearchExecutionAccounting {
            override fun recordDecision(decision: SearchDecision): Boolean = ++recorded <= 2
        })
        val session = initializedSession(leafCheck { ComponentCheck.Indeterminate }, executionControls = controls)
        val run = session.openRun(1, observer = object : SearchRunObserver {
            override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                commits++
            }
        })

        val result = run.next()

        assertIs<SearchRunEvent.Indeterminate.Budget>(result)
        assertEquals(2, commits)
        assertEquals(3, recorded)
    }

    @Test
    fun `a resolved retry should preserve the stop cause of an unresolved sibling`() {
        var checks = 0
        val session = initializedSession(leafCheck { context ->
            if (++checks <= 2 || context.boolValue(0) == false) {
                context.executionControls.reportStop(SearchStopCause.OperationAllowance)
                return@leafCheck ComponentCheck.Indeterminate
            }
            ComponentCheck.Feasible
        })
        val run = session.openRun(1)

        assertIs<SearchRunEvent.Satisfied>(run.next())
        val result = run.next()

        assertIs<SearchRunEvent.Indeterminate.Component>(result)
        assertEquals(SearchStopCause.OperationAllowance, session.executionControls.stopCause)
    }

    @Test
    fun `leaf retries should preserve the conditioned root`() {
        var checks = 0
        val session = initializedSession(leafCheck { context ->
            assertEquals(true, context.boolValue(0))
            if (++checks <= 2) ComponentCheck.Indeterminate else ComponentCheck.Infeasible()
        })
        session.push(SearchDecision.Bool(0))

        val result = session.openConditionedRun(2).next()

        assertIs<SearchRunEvent.Exhausted>(result)
        assertEquals(4, checks)
        assertEquals(true, session.boolValue(0))
        assertEquals(1, session.decisionLevel)
    }

    @Test
    fun `retry checks should spend the containing check allowance`() {
        var checks = 0
        val session = initializedSession(leafCheck { context ->
            if (!context.consumeCheck()) return@leafCheck ComponentCheck.Indeterminate
            checks++
            ComponentCheck.Indeterminate
        }, maxChecks = 2L)

        val result = session.openRun(1).next()

        assertIs<SearchRunEvent.Indeterminate>(result)
        assertEquals(2, checks)
        assertEquals(SearchStopCause.CheckAllowance, session.executionControls.stopCause)
    }

    @Test
    fun `cancellation during replay should preserve unresolved coverage despite lifecycle exhaustion`() {
        var checks = 0
        var cancelled = false
        val session = initializedSession(object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (checks == 2) {
                    cancelled = true
                    return ComponentResult.Indeterminate
                }
                return ComponentResult.Consistent
            }

            override fun check(context: SearchContext): ComponentCheck {
                checks++
                return ComponentCheck.Indeterminate
            }
        }, cancellation = ExecutionControl { cancelled })
        val run = session.openRun(1, lifecycle = object : SearchRunLifecycle {
            override fun onCancellation(context: SearchContext): SearchRunDisposition = SearchRunDisposition.Exhausted
        })

        val result = run.next()

        assertIs<SearchRunEvent.Indeterminate.Component>(result)
        assertEquals(2, checks)
    }

    @Test
    fun `undecided leaves should be retried after their siblings`() {
        val visited = ArrayList<Boolean>()
        val session = initializedSession(leafCheck { context ->
            val value = checkNotNull(context.boolValue(0))
            visited += value
            if (visited.size <= 2) {
                context.executionControls.reportStop(SearchStopCause.OperationAllowance)
                ComponentCheck.Indeterminate
            } else ComponentCheck.Feasible
        })
        val run = session.openRun(1)

        val first = assertIs<SearchRunEvent.Satisfied>(run.next()).model
        val second = assertIs<SearchRunEvent.Satisfied>(run.next()).model
        val terminal = run.next()

        assertEquals(listOf(false, true, false, true), visited)
        assertEquals(false, first.valueOf(SearchBoolValue(0)))
        assertEquals(true, second.valueOf(SearchBoolValue(0)))
        assertIs<SearchRunEvent.Exhausted>(terminal)
        assertNull(session.executionControls.stopCause)
    }

    @Test
    fun `permanent declines should end after one retry pass`() {
        var checks = 0
        val session = initializedSession(leafCheck {
            checks++
            ComponentCheck.Indeterminate
        })
        val run = session.openRun(1)

        val result = run.next()

        assertIs<SearchRunEvent.Indeterminate.Component>(result)
        assertSame(result, run.next())
        assertEquals(4, checks)
    }

    @Test
    fun `retry replay should spend the remaining decision allowance`() {
        var checks = 0
        val session = initializedSession(leafCheck {
            checks++
            ComponentCheck.Indeterminate
        })

        val result = session.openRun(1, SearchSolveParams(maxDecisions = 2L)).next()

        assertIs<SearchRunEvent.Indeterminate.Budget>(result)
        assertEquals(2, checks)
        assertEquals(SearchStopCause.DecisionAllowance, session.executionControls.stopCause)
    }

    @Test
    fun `retry replay should resume an interrupted assertion without repeating completed leaves`() {
        var checks = 0
        var cancelled = false
        var interrupted = false
        var commits = 0
        val session = initializedSession(object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (checks == 2 && !interrupted) {
                    interrupted = true
                    cancelled = true
                    return ComponentResult.Indeterminate
                }
                return ComponentResult.Consistent
            }

            override fun check(context: SearchContext): ComponentCheck =
                if (++checks <= 2) ComponentCheck.Indeterminate else ComponentCheck.Infeasible()
        }, cancellation = ExecutionControl { cancelled })
        val run = session.openRun(1,
            observer = object : SearchRunObserver {
                override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                    commits++
                }
            },
            lifecycle = pauseOnCancellation)

        assertIs<SearchRunEvent.Paused>(run.next())
        cancelled = false
        val result = run.next()

        assertIs<SearchRunEvent.Exhausted>(result)
        assertEquals(4, checks)
        assertEquals(4, commits)
    }

    @Test
    fun `reset should discard retained leaf retries`() {
        var decline = true
        var checks = 0
        val session = initializedSession(leafCheck {
            checks++
            if (decline) ComponentCheck.Indeterminate else ComponentCheck.Infeasible()
        })
        val run = session.openRun(1)
        run.pauseBeforeDecision = { decline && checks == 2 }
        assertIs<SearchRunEvent.Paused>(run.next())
        session.popTo(0)
        run.reset()
        decline = false

        val result = run.next()

        assertIs<SearchRunEvent.Exhausted>(result)
        assertEquals(4, checks)
    }

    @Test
    fun `a deferred incumbent should be surfaced without blocking its unresolved assignment`() {
        var checks = 0
        var models = 0
        val session = initializedSession(freeBooleans(0), leafCheck {
            checks++
            ComponentCheck.Feasible
        })
        val run = session.openRun(0, modelContinuation = SearchModelContinuation.BlockAtRoot,
            modelPolicy = decideModels {
                if (++models == 1) SearchModelDisposition.Retry(surface = true) else SearchModelDisposition.Continue
            })

        assertIs<SearchRunEvent.Satisfied>(run.next())
        val result = run.next()

        assertIs<SearchRunEvent.Exhausted>(result)
        assertEquals(2, checks)
        assertEquals(2, models)
    }

    @Test
    fun `a retained Boolean root should enumerate its region and reset to the whole source`() {
        val session = initializedSession()
        val run = session.openRun(2, modelContinuation = SearchModelContinuation.Chronological)
        var pause = true
        run.pauseBeforeDecision = { pause && session.decisionLevel >= 1 }
        assertIs<SearchRunEvent.Paused>(run.next())

        assertTrue(run.retainBooleanRoot(Lit.make(0, false)))
        pause = false
        repeat(2) {
            val model = assertIs<SearchRunEvent.Satisfied>(run.next()).model
            assertEquals(false, model.valueOf(SearchBoolValue(0)))
            assertEquals(it == 1, model.valueOf(SearchBoolValue(1)))
        }
        assertIs<SearchRunEvent.Exhausted>(run.next())
        session.popTo(0)
        run.reset()

        repeat(4) {
            val model = assertIs<SearchRunEvent.Satisfied>(run.next()).model
            assertEquals(it >= 2, model.valueOf(SearchBoolValue(0)))
            assertEquals(it % 2 == 1, model.valueOf(SearchBoolValue(1)))
        }
        assertIs<SearchRunEvent.Exhausted>(run.next())
    }

    @Test
    fun `a mismatched retained Boolean root should leave the whole traversal intact`() {
        val session = initializedSession()
        val run = session.openRun(2, modelContinuation = SearchModelContinuation.Chronological)
        var pause = true
        run.pauseBeforeDecision = { pause && session.decisionLevel >= 1 }
        assertIs<SearchRunEvent.Paused>(run.next())

        assertFalse(run.retainBooleanRoot(Lit.make(0, true)))
        pause = false

        repeat(4) {
            val model = assertIs<SearchRunEvent.Satisfied>(run.next()).model
            assertEquals(it >= 2, model.valueOf(SearchBoolValue(0)))
            assertEquals(it % 2 == 1, model.valueOf(SearchBoolValue(1)))
        }
        assertIs<SearchRunEvent.Exhausted>(run.next())
    }

    @Test
    fun `restarts and learned conflicts should preserve a retained Boolean root`() {
        var restarted = false
        val restartListener = object : SearchComponent {
            override fun onRestart(context: SearchContext) {
                restarted = true
            }
        }
        val session = initializedSession(leafCheck { context ->
            if (context.boolValue(1) == false) {
                ComponentCheck.Infeasible(SearchExplanation(intArrayOf(Lit.make(1, true))))
            } else ComponentCheck.Feasible
        }, restartListener)
        var pause = true
        val run = session.openRun(2, SearchSolveParams(maxDecisions = 4, restart = SearchRestart.Every(1)),
            modelContinuation = SearchModelContinuation.Chronological,
            nodePolicy = beforeBranch { context ->
                if (pause && context.decisionLevel >= 1) return@beforeBranch SearchNodeDisposition.Pause
                SearchNodeDisposition.Expand
            })
        assertIs<SearchRunEvent.Paused>(run.next())

        assertTrue(run.retainBooleanRoot(Lit.make(0, false)))
        pause = false
        val model = assertIs<SearchRunEvent.Satisfied>(run.next()).model

        assertEquals(false, model.valueOf(SearchBoolValue(0)))
        assertEquals(true, model.valueOf(SearchBoolValue(1)))
        assertTrue(restarted)
        assertIs<SearchRunEvent.Exhausted>(run.next())
    }

    @Test
    fun `a nonasserting consequence in a learned cascade should keep the siblings of the refuted level`() {
        var issued = false
        val session = initializedSession(leafCheck { context ->
            if (context.boolValue(0) == false) {
                ComponentCheck.Infeasible(SearchExplanation(intArrayOf(Lit.make(0, true))))
            } else ComponentCheck.Feasible
        })
        val run = session.openRun(3, nodePolicy = beforeBranch { context ->
            if (issued || context.decisionLevel != 2) return@beforeBranch SearchNodeDisposition.Expand
            issued = true
            SearchNodeDisposition.Backjump(
                CascadeStep(1, asserting = true, next = CascadeStep(0, asserting = false)),
            )
        })

        val models = generateSequence { (run.next() as? SearchRunEvent.Satisfied)?.model }.toList()

        assertEquals(4, models.size)
        assertTrue(models.all { it.valueOf(SearchBoolValue(0)) == true })
    }

    @Test
    fun `root reset should retire an exhausted fragment budget`() {
        var remaining = 1
        var prune = false
        val session = initializedSession()
        val run = session.openRun(1, decisionBudget = SearchDecisionBudget { remaining-- > 0 },
            nodePolicy = beforeBranch { if (prune) SearchNodeDisposition.Prune else SearchNodeDisposition.Expand })
        assertIs<SearchRunEvent.Satisfied>(run.next())
        assertEquals(SearchRunEvent.Indeterminate.Budget, run.next())
        session.popTo(0)
        prune = true

        run.reset()
        val completed = run.next()

        assertEquals(SearchRunEvent.Exhausted, completed)
        assertNull(session.executionControls.stopCause)
    }

    @Test
    fun `a learned backjump should preserve nested conditions`() {
        for (selection in listOf(
            SearchBranchSelection.Default,
            SearchBranchSelection.Priority(
                listOf(SearchBranchKind.Arithmetic, SearchBranchKind.Finite, SearchBranchKind.Boolean),
            ),
        )) {
            val session = initializedSession(leafCheck { context ->
                if (context.boolValue(0) == true && context.boolValue(1) == false) {
                    ComponentCheck.Infeasible(SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(1, true))))
                } else {
                    ComponentCheck.Feasible
                }
            })
            session.push(SearchDecision.Bool(Lit.make(0, true)))
            session.push(SearchDecision.Bool(Lit.make(2, true)))
            val run = session.openConditionedRun(3, branchSelection = selection)

            val result = assertIs<SearchRunEvent.Satisfied>(run.next())

            assertEquals(true, result.model.valueOf(SearchBoolValue(0)))
            assertEquals(true, result.model.valueOf(SearchBoolValue(1)))
            assertEquals(true, result.model.valueOf(SearchBoolValue(2)))
        }
    }

    @Test
    fun `an alternative made true by owed work during an earlier conflict should still be searched`() {
        val brancher = object : SearchBrancher {
            override fun nextBranch(context: SearchContext): List<SearchDecision>? =
                if (context.decisionLevel == 0) {
                    listOf(
                        SearchDecision.Bool(Lit.make(0, true)),
                        SearchDecision.Bool(Lit.make(1, true)),
                        SearchDecision.Bool(Lit.make(2, true)),
                    )
                } else {
                    null
                }
        }
        val component = object : SearchComponent {
            var owed: SearchContext? = null
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (decision == SearchDecision.Bool(Lit.make(0, true))) {
                    owed = context
                    return ComponentResult.Conflict()
                }
                if (decision == SearchDecision.Bool(Lit.make(1, true))) return ComponentResult.Conflict()
                return ComponentResult.Consistent
            }

            override fun retract(decisionLevel: Int) {
                owed?.requestPropagation()
            }

            override fun propagate(context: SearchContext): ComponentResult {
                if (owed == null) return ComponentResult.Consistent
                owed = null
                return context.publish(Lit.make(2, true))
            }

            override fun check(context: SearchContext): ComponentCheck =
                if (context.boolValue(2) == true) ComponentCheck.Feasible else ComponentCheck.Infeasible()
        }
        val session = SearchSession(listOf(component), branchers = listOf(brancher))
        assertIs<ComponentResult.Consistent>(session.initialize())

        val result = session.openRun(0, booleanBranching = BooleanBranching.None).next()

        val satisfied = assertIs<SearchRunEvent.Satisfied>(result)
        assertEquals(true, satisfied.model.valueOf(SearchBoolValue(2)))
    }

    @Test
    fun `a true alternative covered by a completed sibling should be skipped`() {
        val brancher = object : SearchBrancher {
            override fun nextBranch(context: SearchContext): List<SearchDecision>? =
                if (context.decisionLevel == 0) {
                    listOf(
                        SearchDecision.IntAtMost(0, 2L),
                        SearchDecision.IntEqual(0, 2L),
                    )
                } else {
                    null
                }
        }
        val component = object : SearchComponent {
            override fun initialize(context: SearchContext): ComponentResult =
                context.publish(SearchDecision.IntEqual(0, 2L))
        }
        val session = SearchSession(listOf(component), branchers = listOf(brancher))
        assertIs<ComponentResult.Consistent>(session.initialize())
        val run = session.openRun(0, booleanBranching = BooleanBranching.None)

        assertIs<SearchRunEvent.Satisfied>(run.next())
        assertEquals(SearchRunEvent.Exhausted, run.next())
    }

    @Test
    fun `primitive Boolean splits should dispatch without boxing on observer accounting or component callbacks`() {
        val atoms = SearchAtomRegistry(sourceBooleanCount = 0)
        var boxedCalls = 0
        var unboxedAsserts = 0
        var unboxedCommits = 0
        var unboxedConflicts = 0
        var unboxedRecorded = 0
        val component = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                boxedCalls++
                return ComponentResult.Consistent
            }

            override fun assertBoolean(literal: Int, context: SearchContext): ComponentResult {
                unboxedAsserts++
                // Reject literal 0 (x0 = true) immediately so both conflict and commit paths are exercised.
                return if (literal == 0) ComponentResult.Conflict() else ComponentResult.Consistent
            }
        }
        val controls = SearchExecutionControlAdapter(
            accounting = object : SearchExecutionAccounting {
                override fun recordDecision(decision: SearchDecision): Boolean {
                    boxedCalls++
                    return true
                }

                override fun recordBooleanDecision(literal: Int): Boolean {
                    unboxedRecorded++
                    return true
                }
            },
        )
        val session = SearchSession(listOf(component), atoms = atoms, executionControls = controls)
        assertIs<ComponentResult.Consistent>(session.initialize())
        val x0 = checkNotNull(session.allocateBoolean())
        val x1 = checkNotNull(session.allocateBoolean())
        val x2 = checkNotNull(session.allocateBoolean())
        // Permanent lemma forces branching on x0 = true first (immediate conflict), then x0 = false, then x1, x2.
        assertIs<ComponentResult.Consistent>(
            session.addLemma(SearchExplanation(intArrayOf(Lit.make(x0, true), Lit.make(x1, true)))),
        )
        assertIs<ComponentResult.Consistent>(
            session.addLemma(SearchExplanation(intArrayOf(Lit.make(x1, false), Lit.make(x2, true)))),
        )
        val observer = object : SearchRunObserver {
            override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                boxedCalls++
            }

            override fun onCommitBoolean(literal: Int, decisionLevel: Int) {
                unboxedCommits++
            }

            override fun onConflict(decision: SearchDecision?) {
                if (decision != null) boxedCalls++
            }

            override fun onConflictBoolean(literal: Int) {
                unboxedConflicts++
            }
        }

        val run = session.openRun(0, booleanBranching = BooleanBranching.None, observer = observer)
        val satisfied = assertIs<SearchRunEvent.Satisfied>(run.next())

        assertEquals(0, boxedCalls)
        assertTrue(unboxedAsserts >= 2)
        assertTrue(unboxedCommits >= 1)
        assertEquals(1, unboxedConflicts)
        assertEquals(unboxedCommits, unboxedRecorded)
        assertEquals(false, satisfied.model.valueOf(SearchBoolValue(x0)))
        assertEquals(true, satisfied.model.valueOf(SearchBoolValue(x1)))
    }

    @Test
    fun `retainBooleanRoot should retain a primitive Boolean split frame`() {
        val session = initializedSession(freeBooleans(2))
        var pausedOnce = false
        val run = session.openRun(2)
        run.pauseBeforeDecision = {
            val shouldPause = !pausedOnce && session.decisionLevel == 1
            if (shouldPause) pausedOnce = true
            shouldPause
        }

        assertEquals(SearchRunEvent.Paused, run.next())
        assertTrue(run.retainBooleanRoot(Lit.make(0, false)))

        val first = assertIs<SearchRunEvent.Satisfied>(run.next()).model
        val second = assertIs<SearchRunEvent.Satisfied>(run.next()).model
        assertEquals(SearchRunEvent.Exhausted, run.next())
        assertEquals(false, first.valueOf(SearchBoolValue(0)))
        assertEquals(false, second.valueOf(SearchBoolValue(0)))
    }

    @Test
    fun `permanent lemma over registered theory atom should still branch through theory decisions`() {
        val atoms = SearchAtomRegistry(sourceBooleanCount = 0)
        val seenTheory = ArrayList<SearchTheoryDecision>()
        val component = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                if (decision is SearchDecision.Theory) {
                    val registered = decision.decision as? RegisteredTheoryDecision
                    if (registered != null) seenTheory += registered.payload
                }
                return ComponentResult.Consistent
            }
        }
        val session = SearchSession(listOf(component), atoms = atoms)
        assertIs<ComponentResult.Consistent>(session.initialize())
        val plain = checkNotNull(session.allocateBoolean())
        val atom = checkNotNull(session.registerAtom(TestTheoryTag("pos"), TestTheoryTag("neg")))
        assertIs<ComponentResult.Consistent>(
            session.addLemma(SearchExplanation(intArrayOf(atom.positive.literal, Lit.make(plain, true)))),
        )

        val run = session.openRun(0, booleanBranching = BooleanBranching.None)
        val satisfied = assertIs<SearchRunEvent.Satisfied>(run.next())

        assertTrue(TestTheoryTag("pos") in seenTheory)
        assertEquals(true, satisfied.model.valueOf(SearchBoolValue(atom.positive.literal ushr 1)))
    }
}

private data class TestTheoryTag(val name: String) : SearchTheoryDecision

// Applying this step refutes its level; the next step, if any, is the consequence that refutation yields.
private class CascadeStep(
    override val decisionLevel: Int,
    override val asserting: Boolean,
    private val next: SearchLearnedConflict? = null,
) : SearchLearnedConflict {
    override val lbd: Int = 1
    override val guardLiterals: IntArray = IntArray(0)
    override val decisionLevels: IntArray = intArrayOf(decisionLevel)

    override fun apply(session: SearchSession): SearchLearnedConflictResult =
        next?.let { SearchLearnedConflictResult.Backjump(it) } ?: SearchLearnedConflictResult.Chronological
}
