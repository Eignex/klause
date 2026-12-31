package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.boolProblem
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.boolReasonClause
import com.eignex.klause.propagation.forEachBinaryPartner
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.onAssertion
import com.eignex.klause.stats.SearchStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RootInprocessingTest {
    @Test
    fun `source simplification should install a permanent binary with stable coordinates`() {
        for (native in listOf(false, true)) {
            val problem = rootProblem(intArrayOf(1), intArrayOf(0, 2, 4))
            val session = PropagationSession(problem.bake(), nativeSat = native)
            assertEquals(native, session.usesNativeSat)

            RootSimplificationPass().run(session, BacktrackParams(randomSeed = 0L), null)
            session.forgetLearnedClauses { _, _ -> false }
            val partners = session.binaryPartners(2)
            session.pinBool(1, false)

            assertEquals(listOf(4), partners)
            assertEquals(true, session.boolValue(2))
            assertEquals(setOf(2, 4), assertNotNull(session.boolReasonClause(2)).toSet())
            assertEquals(4, session.problem.numBoolVars)
            assertTrue(session.learnedClausePermanent(0))
            assertEquals(listOf(0, 2, 4), (problem.factors[1] as Clause).literals.toList())
        }
    }

    @Test
    fun `a root slice should advance within its configured clause limit`() {
        for (native in listOf(false, true)) {
            val session = rootSession(native, intArrayOf(1), intArrayOf(0, 2, 4))
            val pass = RootSimplificationPass()
            val params = BacktrackParams(randomSeed = 0L, rootSimplifyBatch = 1)

            pass.run(session, params, null)
            assertEquals(0, session.learnedClauseCount)
            pass.run(session, params, null)

            assertEquals(1, session.learnedClauseCount)
            assertEquals(setOf(2, 4), session.learnedClauseLiterals(0).toSet())
        }
    }

    @Test
    fun `a changed root should refresh source binaries after learned compaction`() {
        for ((native, prepared) in listOf(false to false, true to false, false to true, true to true)) {
            val source = rootProblem(intArrayOf(1), intArrayOf(2, 4, 6)).bake()
            val session = projectedSession(source, native, prepared)
            session.addLearnedClause(Clause(intArrayOf(2, 6)), 2)
            val pass = RootSimplificationPass()
            pass.run(session, BacktrackParams(randomSeed = 0L), null)
            session.forgetLearnedClauses { _, _ -> false }
            assertEquals(0, session.learnedClauseCount)
            session.addRootDerivedClause(Clause(intArrayOf(3)), 1, 0, false)

            pass.run(session, BacktrackParams(randomSeed = 0L), null)

            assertEquals(listOf(6), session.binaryPartners(4))
        }
    }

    @Test
    fun `physical compaction should invalidate a pending learned candidate`() {
        for (native in listOf(false, true)) {
            val session = rootSession(native, intArrayOf(1))
            session.addLearnedClause(Clause(intArrayOf(1, 2)), 2)
            session.addLearnedClause(Clause(intArrayOf(0, 4, 6)), 3)
            val pass = RootSimplificationPass()
            val stats = SearchStatsSink()
            val loop = Inprocessing(listOf(pass), cadence = 1, stats = stats)
            repeat(64) {
                if ((stats.snapshot().learning["inprocessRootCandidates"] ?: 0L) < 2L) {
                    loop.onRestart(session, BacktrackParams(randomSeed = 0L, inprocessingRootWork = 1L))
                }
            }
            assertEquals(2, session.learnedClauseCount)
            session.forgetLearnedClauses { index, _ -> index == 1 }
            assertEquals(1, session.learnedClauseCount)

            repeat(8) { loop.onRestart(session, BacktrackParams(randomSeed = 0L)) }

            assertEquals(listOf(6), session.binaryPartners(4))
            assertEquals(1, session.activeLearnedClauseCount)
        }
    }

    @Test
    fun `new root facts should extend the source neighborhood after an earlier slice`() {
        for ((native, prepared) in listOf(false to false, false to true, true to true)) {
            val source = Problem(6, 0, emptyArray(), Array<Factor>(130) { index ->
                Clause(when (index) {
                    0 -> intArrayOf(10)
                    129 -> intArrayOf(4, 0, 2)
                    else -> intArrayOf(6, 8)
                })
            }).bake()
            val session = projectedSession(source, native, prepared)
            val pass = RootSimplificationPass()
            val params = BacktrackParams(randomSeed = 0L, rootSimplifyBatch = 4, inprocessingRootWork = 64L)
            pass.run(session, params, null)
            session.addRootDerivedClause(Clause(intArrayOf(5)), 1, 0, false)

            pass.run(session, params, null)

            assertEquals(listOf(2), session.binaryPartners(0))
        }
    }

    @Test
    fun `source priority should retain learned clause maintenance within one slice`() {
        for (native in listOf(false, true)) {
            val source = rootProblem(intArrayOf(1), intArrayOf(4, 6), intArrayOf(0, 2, 4)).bake()
            val session = projectedSession(source, native, prepared = true)
            session.addLearnedClause(Clause(intArrayOf(0, 2, 6)), 3)

            RootSimplificationPass().run(session, BacktrackParams(randomSeed = 0L), null)

            assertEquals(setOf(4, 6), session.binaryPartners(2).toSet())
        }
    }

    @Test
    fun `new unconditional root facts should revisit earlier source clauses`() {
        for (native in listOf(false, true)) {
            val session = rootSession(native, intArrayOf(0, 2, 4))
            val pass = RootSimplificationPass()
            pass.run(session, BacktrackParams(randomSeed = 0L), null)
            session.addRootDerivedClause(Clause(intArrayOf(1)), 1, 0, false)

            pass.run(session, BacktrackParams(randomSeed = 0L), null)
            session.pinBool(1, false)

            assertEquals(true, session.boolValue(2))
            assertEquals(setOf(2, 4), assertNotNull(session.boolReasonClause(2)).toSet())
        }
    }

    @Test
    fun `root refresh should preserve imported origin through compaction`() {
        for (native in listOf(false, true)) {
            val session = rootSession(native, intArrayOf(1))
            session.tryImportClause(SharedClause(intArrayOf(0, 2, 4), longArrayOf(), 3), origin = 7)

            val loop = Inprocessing(listOf(RootSimplificationPass()), cadence = 1)
            repeat(8) { loop.onRestart(session, BacktrackParams(randomSeed = 0L)) }
            session.forgetLearnedClauses { _, _ -> true }
            session.pinBool(1, false)
            var credited = 0L
            session.drainImportUses { origin, uses -> if (origin == 7) credited += uses }

            assertEquals(true, session.boolValue(2))
            assertEquals(1, session.learnedClauseCount)
            assertEquals(7, session.learnedClauseOrigin(0))
            assertTrue(credited > 0L)
        }
    }

    @Test
    fun `a retained active reason should not starve later root candidates`() {
        for ((native, work) in listOf(false to Long.MAX_VALUE, true to Long.MAX_VALUE,
            false to 256L, true to 256L)) {
            val session = rootSession(native, intArrayOf(1))
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
            session.addLearnedClause(Clause(intArrayOf(0, 4, 6)), 3)
            val pass = RootSimplificationPass()
            val params = BacktrackParams(randomSeed = 0L, rootSimplifyBatch = 2, inprocessingRootWork = work)
            val stats = SearchStatsSink()
            val loop = Inprocessing(listOf(pass), cadence = 1, stats = stats)

            repeat(100) { loop.onRestart(session, params) }

            assertTrue(session.isLearnedClause(0))
            assertFalse(session.isLearnedClause(1))
            assertTrue((0 until session.learnedClauseCount).any {
                session.isLearnedClause(it) && session.learnedClauseLiterals(it).toSet() == setOf(4, 6)
            }, "native=$native work=$work learning=${stats.snapshot().learning}")
        }
    }

    @Test
    fun `an unfundable learned selection should yield without replacement admission`() {
        for (native in listOf(false, true)) {
            for (grant in listOf(1L, 10L)) {
                val session = rootSession(native, intArrayOf(1))
                session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
                session.addLearnedClause(Clause(intArrayOf(0, 4, 6)), 3)
                val loop = Inprocessing(listOf(RootSimplificationPass()), cadence = 1)
                val params = BacktrackParams(randomSeed = 0L, inprocessingRootWork = grant)

                repeat(64) { loop.onRestart(session, params) }

                assertTrue(session.binaryPartners(4).isEmpty())
                assertEquals(2, session.learnedClauseCount)
                assertFalse(session.hasLearnedRetirementContinuation)
                assertEquals(0, session.decisionLevel)
            }
        }
    }

    @Test
    fun `a satisfied root clause should retain its live historical reason`() {
        for (native in listOf(false, true)) {
            val session = rootSession(native, intArrayOf(1))
            session.addLearnedClause(Clause(intArrayOf(0, 2)), 2)
            val reason = assertNotNull(session.boolReasonClause(1)).toList()

            val loop = Inprocessing(listOf(RootSimplificationPass()), cadence = 1)
            repeat(4) { loop.onRestart(session, BacktrackParams(randomSeed = 0L)) }
            session.forgetLearnedClauses { _, _ -> false }

            assertEquals(reason, assertNotNull(session.boolReasonClause(1)).toList())
            assertEquals(1, session.learnedClauseCount)
        }
    }

    @Test
    fun `a duplicate probe tail should retain another consequence through resumed admission`() {
        for ((native, interrupt) in listOf(false to false, false to true, true to false, true to true)) {
            val session = PropagationSession(Problem(5, 0, emptyArray(), arrayOf<Factor>(
                Clause(intArrayOf(1, 2)), Clause(intArrayOf(1, 4)),
                Clause(intArrayOf(3, 5, 6)), Clause(intArrayOf(3, 5, 8)),
            )).bake(), nativeSat = native)
            val implications = RootProbeImplications()
            val params = BacktrackParams(randomSeed = 0L)
            val stats = SearchStatsSink()
            var other = -1

            repeat(2) { attempt ->
                val interrupted = attempt == 1 && interrupt
                val cancellation = ExecutionControl {
                    interrupted &&
                        (stats.snapshot().learning["inprocessProbeImplicationFallbacks"] ?: 0L) > 0L
                }
                val current = params.copy(cancellation = cancellation)
                val budget = InprocessingBudget(session, current, stats, InprocessingKind.Probe, 4096L)
                assertTrue(implications.reserve(current, budget))
                val pins = session.explanationState.boolPinOrder.size
                assertIs<PropagationResult.Implied>(session.probeRootLiteral(0))
                implications.capture(session, 0, pins, budget)
                session.popLast()
                assertEquals(!interrupted, implications.advance(session, current, budget))
                if (interrupted) {
                    assertTrue(implications.hasContinuation)
                    assertTrue(implications.advance(session, params,
                        InprocessingBudget(session, params, stats, InprocessingKind.Probe, 4096L)))
                }
                if (attempt == 0) {
                    val derived = session.learnedClauseLiterals(0).single { Lit.variable(it) != 0 }
                    other = if (Lit.variable(derived) == 3) 4 else 3
                    session.forgetLearnedClauses { _, _ -> false }
                    assertEquals(0, session.learnedClauseCount)
                }
            }
            session.pinBool(other, false)

            assertEquals(false, session.boolValue(0))
            assertEquals(setOf(1, Lit.make(other, true)), assertNotNull(session.boolReasonClause(0)).toSet())
        }
    }

    @Test
    fun `a shortened source neighborhood should reach a failed literal within one funded probe`() {
        for (native in listOf(false, true)) {
            val source = Problem(9, 0, emptyArray(), arrayOf<Factor>(
                Clause(intArrayOf(17)), Clause(intArrayOf(14, 2)), Clause(intArrayOf(14, 3)),
                Clause(intArrayOf(14, 12, 16)),
            ))
            val session = PropagationSession(source.bake(), nativeSat = native)
            RootSimplificationPass().run(session, BacktrackParams(randomSeed = 0L), null)

            RootProbingPass().run(session, BacktrackParams(randomSeed = 0L, rootProbeBatch = 1), null)

            assertEquals(true, session.boolValue(7))
            assertEquals(0, session.decisionLevel)
        }
    }

    @Test
    fun `a root slice should refresh binaries using facts proved by its funded probe`() {
        for (native in listOf(false, true)) {
            val session = rootSession(native, intArrayOf(0, 2), intArrayOf(0, 3), intArrayOf(1, 4, 6))
            val params = BacktrackParams(randomSeed = 0L, rootSimplification = true, rootProbeBatch = 2)
            val loop = assertNotNull(Inprocessing.from(params))

            loop.onRestart(session, params)
            session.pinBool(2, false)

            assertEquals(true, session.boolValue(3))
            assertEquals(setOf(4, 6), assertNotNull(session.boolReasonClause(3)).toSet())
        }
    }

    @Test
    fun `assumption and scoped roots should not produce unconditional units`() {
        for (native in listOf(false, true)) {
            val problem = rootProblem(intArrayOf(1, 2, 4), intArrayOf(1, 2, 5))
            val seeded = PropagationSession(problem.bake(), nativeSat = native)
            seeded.seed(Assumptions(bools = mapOf(0 to true)))
            val scoped = PropagationSession(problem.bake(), nativeSat = native)
            scoped.addLearnedClause(Clause(intArrayOf(0)), 1, permanent = true)
            for (session in listOf(seeded, scoped)) {
                val count = session.learnedClauseCount
                RootProbingPass().run(session, BacktrackParams(randomSeed = 0L, rootProbeBatch = 8), null)
                RootSimplificationPass().run(session, BacktrackParams(randomSeed = 0L), null)
                assertEquals(count, session.learnedClauseCount)
                assertNull(session.boolValue(1))
            }
            assertNull(Inprocessing.from(BacktrackParams(randomSeed = 0L, rootSimplification = true, rootProbeBatch = 8,
                assumptions = Assumptions(bools = mapOf(0 to true)))))
        }
    }

    @Test
    fun `a pass reset should preserve unfinished source retirement`() {
        for (native in listOf(false, true)) {
            val session = rootSession(native, intArrayOf(0, 2, 4), intArrayOf(1))
            val pass = RootSimplificationPass()
            pass.run(session, BacktrackParams(randomSeed = 0L, inprocessingRootWork = 11L), null)
            assertEquals(1, session.learnedClauseCount)

            pass.reset()
            pass.run(session, BacktrackParams(randomSeed = 0L), null)
            session.pinBool(1, false)

            assertEquals(1, session.learnedClauseCount)
            assertEquals(true, session.boolValue(2))
        }
    }

    private fun projectedSession(source: Problem, native: Boolean, prepared: Boolean): PropagationSession {
        val projection = if (prepared) {
            PropagationProblem.preparation(source).asSequence().filterNotNull().last()
        } else PropagationProblem(source)
        return PropagationSession(projection, nativeSat = native)
    }

    private fun PropagationSession.binaryPartners(literal: Int): List<Int> =
        buildList { explanationState.forEachBinaryPartner(literal) { add(it) } }

    private val gated = BacktrackParams(
        randomSeed = 0L,
        rootProbeBatch = 1, rootProbeImplications = false, rootProbeGeneralGate = true,
    )

    @Test
    fun `General admission should finish its initial global batch before restricting probes`() {
        for (native in listOf(false, true)) {
            val (openFirst, openSecond) = twoBatchWork(native, gate = false)
            val (gatedFirst, gatedSecond) = twoBatchWork(native, gate = true)

            assertEquals(openFirst, gatedFirst)
            if (native) assertEquals(openSecond, gatedSecond) else assertTrue(gatedSecond < openSecond)
        }
    }

    private fun twoBatchWork(native: Boolean, gate: Boolean): List<Long> {
        val session = rootSession(native, intArrayOf(0, 2, 4))
        val pass = RootProbingPass()
        val params = BacktrackParams(randomSeed = 0L, rootProbeBatch = 2,
            rootProbeImplications = false, rootProbeGeneralGate = gate)
        return List(2) {
            val before = session.work
            pass.run(session, params, null)
            assertEquals(0, session.decisionLevel)
            assertEquals(0, session.learnedClauseCount)
            session.work - before
        }
    }

    @Test
    fun `two empty General polarities should leave a later learned literal reachable`() {
        val session = generalSession()
        val pass = RootProbingPass()
        pass.run(session, gated, null)
        session.addLearnedClause(Clause(intArrayOf(0, 2, 4, 6)), 4)

        repeat(5) { pass.run(session, gated, null) }

        assertEquals(false, session.boolValue(1))
        assertEquals(0, session.decisionLevel)
    }

    @Test
    fun `General admission should preserve useful initial probing without binary hints`() {
        val source = Problem(3, 0, emptyArray(), arrayOf<Factor>(
            PseudoBoolean(longArrayOf(1, 1, 1), intArrayOf(0, 2, 4), PbOp.LE, 1),
            PseudoBoolean(longArrayOf(1, 1, 1), intArrayOf(1, 2, 4), PbOp.GE, 2),
        ))
        val session = PropagationSession(source.bake(), nativeSat = false)

        RootProbingPass().run(session, gated, null)

        assertEquals(false, session.boolValue(0))
        assertEquals(0, session.decisionLevel)
    }

    @Test
    fun `General admission should preserve probing with source binaries or root facts`() {
        for ((clauses, implied) in listOf(
            arrayOf(intArrayOf(0, 2), intArrayOf(0, 3)) to 0,
            arrayOf(intArrayOf(1), intArrayOf(0, 2, 4), intArrayOf(0, 2, 5)) to 1,
        )) {
            val session = rootSession(false, *clauses)
            val pass = RootProbingPass()

            repeat(2) { pass.run(session, gated, null) }

            assertEquals(true, session.boolValue(implied))
            assertEquals(0, session.decisionLevel)
        }
    }

    @Test
    fun `General admission should preserve integer endpoint probing`() {
        for (gate in listOf(false, true)) {
            val session = failedLowerBoundSession()

            RootProbingPass().run(session, BacktrackParams(
                randomSeed = 0L,
                rootProbeBatch = 4, rootProbeGeneralGate = gate,
            ), null)

            assertEquals(1L, session.intDomain(0).min)
            assertEquals(0, session.decisionLevel)
        }
    }

    @Test
    fun `General admission should publish a retained implication`() {
        val source = boolProblem(3, PseudoBoolean(longArrayOf(1, 1, 1), intArrayOf(0, 2, 4), PbOp.LE, 1))
        val session = PropagationSession(source.bake(), nativeSat = false)
        val pass = RootProbingPass()
        val params = BacktrackParams(randomSeed = 0L, rootProbeBatch = 1, inprocessingProbeWork = 256L)
        pass.run(session, params, null, containingWork = 87L)
        assertTrue(pass.hasContinuation(session))
        assertEquals(0, session.learnedClauseCount)

        pass.continueAtRoot(session, params.copy(rootProbeGeneralGate = true), null, containingWork = 1024L)

        assertFalse(pass.hasContinuation(session))
        assertEquals(1, session.learnedClauseCount)
        assertEquals(0, session.decisionLevel)
        for (variable in 0..2) assertNull(session.boolValue(variable))
    }

    private fun generalSession(): PropagationSession = PropagationSession(Problem(4, 0, emptyArray(), arrayOf<Factor>(
        PseudoBoolean(longArrayOf(1, 1, 1), intArrayOf(2, 4, 6), PbOp.LE, 1),
        PseudoBoolean(longArrayOf(1, 1, 1), intArrayOf(3, 4, 6), PbOp.GE, 2),
    )).bake(), nativeSat = false)

    private fun searchProblem(): Problem = Problem(6, 0, emptyArray(), arrayOf<Factor>(
        Clause(intArrayOf(9)),
        Clause(intArrayOf(0, 2, 8)),
        Clause(intArrayOf(4, 6)),
        Clause(intArrayOf(4, 7)),
        Clause(intArrayOf(2, 6, 10, 8)),
        Clause(intArrayOf(2, 6, 11, 8)),
    ))

    private fun searchParams(native: Boolean, exchange: ClauseExchange? = null): BacktrackParams = BacktrackParams(
        nativeSat = native, variableSelector = InputOrder, valueSelector = IndomainMax, randomSeed = 1L,
        lubyRestartBase = 1L, rootSimplification = true, rootProbeBatch = 10, clauseExchange = exchange,
    )

    @Test
    fun `real restarts should consume probing units and refreshed imported binaries`() {
        for (native in listOf(false, true)) {
            var retained: PropagationSession? = null
            var rootValue: Boolean? = null
            var importedUses = 0L
            val exchange = object : ClauseExchange {
                override fun onRestart(session: PropagationSession) {
                    if (retained == null) {
                        session.tryImportClause(SharedClause(intArrayOf(2, 6, 8), longArrayOf(), 3), 6)
                    }
                    retained = session
                }
                override fun onSearchClose(session: PropagationSession) {
                    rootValue = session.boolValue(2)
                    session.drainImportUses { origin, uses -> if (origin == 6) importedUses += uses }
                }
            }

            val result = BacktrackSolver(searchProblem().bake()).solve(searchParams(native, exchange))

            assertIs<SolveResult.Sat>(result)
            assertNotNull(retained)
            assertEquals(true, rootValue)
            assertTrue(importedUses > 0L)
        }
    }

    @Test
    fun `restart should propagate an imported unit before branching`() {
        val source = Problem(0, 4, Array(4) { IntDomain(0, 1) }, listOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, -1), intArrayOf(2, 3), LinearOp.LE, 0),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.LE, 1),
        )).bake()
        var recipient: PropagationSession? = null
        var upperAtImport: Long? = null
        var upperBeforeBranch: Long? = null
        var sharedUpperBeforeBranch: Long? = null
        var nativeLevelBeforeBranch: Int? = null
        var pauseAtImport = true
        val exchange = object : ClauseExchange {
            override fun onRestart(session: PropagationSession) {
                if (recipient != null) return
                upperAtImport = session.intDomain(2).max
                session.tryImportClause(SharedClause(intArrayOf(), longArrayOf(2L, 0L, 1L, 1L), lbd = 1), 6)
                recipient = session
            }
        }
        val params = BacktrackParams(randomSeed = 0L, variableSelector = InputOrder, valueSelector = IndomainMax,
            lubyRestartBase = 1L, rootSimplification = false, relaxation = LpBacktrackConfig(lpConfig = LpConfig.OFF),
            maxDecisions = 32L,
            clauseExchange = exchange, branchObserver = object : SearchBranchAttemptObserver {
                override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                    val session = recipient ?: return
                    if (upperBeforeBranch != null) return
                    upperBeforeBranch = session.intDomain(2).max
                    sharedUpperBeforeBranch = context.intUpperBound(2)
                    nativeLevelBeforeBranch = session.explanationState.intMaxLevel[2]
                }
            })

        BacktrackSolver(source).resumable(LinearObjective(intCoefficients = longArrayOf(1, 2, 1, 1)), params).use {
            val stopAtImport = ExecutionControl { pauseAtImport && recipient != null }
            assertNull(it.runSlice(stopAtImport, Long.MAX_VALUE, -1L) {})
            assertNull(upperBeforeBranch)
            pauseAtImport = false
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
        }

        assertEquals(1L, upperAtImport)
        assertEquals(0L, upperBeforeBranch)
        assertEquals(0L, sharedUpperBeforeBranch)
        assertEquals(0, nativeLevelBeforeBranch)
    }

    @Test
    fun `suspension should preserve the root deductions and logical search result`() {
        for (native in listOf(false, true)) {
            var rootValue: Boolean? = null
            val exchange = object : ClauseExchange {
                override fun onRestart(session: PropagationSession) = Unit
                override fun onSearchClose(session: PropagationSession) {
                    rootValue = session.boolValue(2)
                }
            }
            val search = BacktrackSolver(searchProblem().bake()).resumableSolve(searchParams(native, exchange))
            val result = search.use {
                assertNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 0L))
                finish(it)
            }

            assertIs<SolveResult.Sat>(result)
            assertEquals(true, rootValue)
        }
    }

    @Test
    fun `a probing unit should reach peers without a private decision level`() {
        for (native in listOf(false, true)) {
            var retained: PropagationSession? = null
            var observedLevel = -1
            val exchange = object : ClauseExchange {
                override fun onSearchStart(session: PropagationSession) {
                    retained = session
                }
                override fun onRestart(session: PropagationSession) = Unit
            }
            val peer = onAssertion { decision, context ->
                if (decision == SearchDecision.Bool(4) && context.decisionLevel == 0) {
                    observedLevel = assertNotNull(retained).decisionLevel
                }
                ComponentResult.Consistent
            }
            val params = searchParams(native, exchange).copy(componentFactory = { listOf(peer) })

            val result = BacktrackSolver(searchProblem().bake()).solve(params)

            assertIs<SolveResult.Sat>(result)
            assertEquals(0, observedLevel)
        }
    }

    @Test
    fun `selected retirement should wait until its root premise reaches a peer`() {
        for (native in listOf(false, true)) {
            val exchange = RetiringImport(native)
            var activeAtPublication: Boolean? = null
            val peer = onAssertion { decision, context ->
                if (decision == SearchDecision.Bool(0) && context.decisionLevel == 0) {
                    assertEquals(0, exchange.session.decisionLevel)
                    activeAtPublication = exchange.isActive
                }
                ComponentResult.Consistent
            }

            val result = BacktrackSolver(retiringSource()).solve(retiringParams(exchange, peer))

            assertIs<SolveResult.Sat>(result)
            assertEquals(true, activeAtPublication)
            assertTrue(exchange.retiredOnClose)
            assertTrue(result.assignment.bools[0])
        }
    }

    @Test
    fun `a paused peer publication should retain selected ownership until resumed`() {
        for (native in listOf(false, true)) {
            val exchange = RetiringImport(native)
            var block = true
            var deliveries = 0
            val peer = onAssertion { decision, context ->
                if (decision == SearchDecision.Bool(0) && context.decisionLevel == 0) {
                    deliveries++
                    assertTrue(exchange.isActive)
                    if (block) {
                        return@onAssertion ComponentResult.Indeterminate
                    }
                }
                ComponentResult.Consistent
            }
            val search = BacktrackSolver(retiringSource()).resumableSolve(retiringParams(exchange, peer))

            val result = search.use {
                assertNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, Long.MAX_VALUE))
                assertTrue(exchange.isActive)
                assertEquals(0, exchange.session.decisionLevel)
                block = false
                finish(it)
            }

            assertIs<SolveResult.Sat>(result)
            assertTrue(deliveries >= 2)
            assertTrue(exchange.retiredOnClose)
            assertTrue(result.assignment.bools[0])
        }
    }

    @Test
    fun `a completed probing contradiction should close the real root`() {
        for (native in listOf(false, true)) {
            val unsat = Problem(5, 0, emptyArray(), arrayOf<Factor>(
                Clause(intArrayOf(0, 2)), Clause(intArrayOf(4, 6)), Clause(intArrayOf(5, 6)),
                Clause(intArrayOf(7, 8)), Clause(intArrayOf(7, 9)),
            ))
            var retained: PropagationSession? = null
            val exchange = object : ClauseExchange {
                override fun onRestart(session: PropagationSession) {
                    retained = session
                }
            }

            val result = BacktrackSolver(unsat.bake()).solve(searchParams(native, exchange))

            assertIs<SolveResult.Unsat>(result)
            assertTrue(assertNotNull(retained).isUnsatAtRoot)
        }
    }

    private fun finish(search: ResumableSolve): SolveResult {
        repeat(100) {
            search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L)?.let { return it }
        }
        error("small root inprocessing fixture did not finish")
    }

    private class RetiringImport(val native: Boolean) : ClauseExchange {
        lateinit var session: PropagationSession
            private set
        private var target = -1
        var retiredOnClose = false
            private set
        val isActive: Boolean get() = session.isLearnedClause(target)

        override fun onSearchStart(session: PropagationSession) {
            assertEquals(native, session.usesNativeSat)
            this.session = session
            target = session.learnedClauseCount
            session.tryImportClause(SharedClause(intArrayOf(0, 4), longArrayOf(), 2), origin = 7)
        }

        override fun onRestart(session: PropagationSession) = Unit

        override fun onSearchClose(session: PropagationSession) {
            retiredOnClose = !session.isLearnedClause(target)
        }
    }

    private fun retiringSource() = Problem(4, 0, emptyArray(), arrayOf<Factor>(
        Clause(intArrayOf(0, 2)), Clause(intArrayOf(0, 3)), Clause(intArrayOf(4, 6)),
    )).bake()

    private fun retiringParams(exchange: RetiringImport, peer: SearchComponent) =
        searchParams(exchange.native, exchange).copy(lubyRestartBase = null, rootProbeBatch = 2,
            inprocessingInterval = 1L, inprocessingWork = 4096L, inprocessingRootWork = 256L,
            inprocessingProbeWork = 512L, componentFactory = { listOf(peer) })
}

internal fun rootProblem(vararg clauses: IntArray): Problem = Problem(4, 0, emptyArray(),
    Array<Factor>(clauses.size) { Clause(clauses[it]) })

internal fun rootSession(native: Boolean, vararg clauses: IntArray): PropagationSession {
    val session = PropagationSession(rootProblem(*clauses).bake(), nativeSat = native)
    assertEquals(native, session.usesNativeSat)
    return session
}

internal fun failedLowerBoundSession(numBoolVars: Int = 0): PropagationSession = PropagationSession(
    Problem(numBoolVars, 2, arrayOf(IntDomain(0, 2), IntDomain(0, 2)), arrayOf<Factor>(
        Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
        Linear(intArrayOf(-1, 1), intArrayOf(0, 1), LinearOp.LE, 0),
    )).bake(),
)
