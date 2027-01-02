package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.Session
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.executionScope
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame

class PortfolioInvocationTest {
    private val source = Problem(0, 0, emptyArray(), emptyArray())
    private val plan = source.testPlanView()
    private val evidence = PortfolioEvidence(ModelIdentity.of(source), CandidateVerifier.trusting())

    private fun boundFactory(create: (PortfolioWorkerSlot) -> PortfolioWorker) = PortfolioArmFactory(
        plan, 0, ArmFamily.Backtrack,
        binding = { SourceWorkerBinding(EngineInvocation(plan, ModelIdentity.of(source))) },
        create = create,
    )

    private fun undecidedWorker(onSolve: () -> Unit = {}) = PortfolioWorker.ofSolve("source", 0) { _, _ ->
        onSolve()
        SolveResult.Unknown(TerminationReason.BudgetExhausted)
    }

    private fun singleSliceWorker(onSolve: () -> Unit): PortfolioWorker {
        val handle = object : ResumableSolve {
            override val isDone: Boolean get() = true
            override val stats: SolveStats get() = SolveStats.EMPTY
            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult {
                onSolve()
                return SolveResult.Unknown(TerminationReason.BudgetExhausted)
            }
        }
        return PortfolioWorker.ofSolve("source", 0, resumable = { handle }) { _, _ -> error("resumable required") }
    }

    private fun descriptorFactory(
        runtime: EngineInvocation,
        armId: Int,
        solves: Boolean = true,
        deferParallel: Boolean = false,
        materialized: MutableList<Int>,
        closed: MutableList<Int>? = null,
    ) = PortfolioArmFactory(
        plan, armId, ArmFamily.Backtrack,
        binding = { SourceWorkerBinding(runtime, sharingInvocation = runtime) },
        descriptor = PortfolioWorkerDescriptor(
            label = "arm-$armId", armId = armId, family = ArmFamily.Backtrack,
            withInstructions = false, deferParallelMaterialization = deferParallel, evidenceModel = runtime.model,
        ),
    ) { slot ->
        materialized += armId
        if (closed != null) slot.own(AutoCloseable { closed += armId })
        PortfolioWorker.ofSolve("arm-$armId", armId) { _, _ ->
            if (solves) SolveResult.Unsat() else SolveResult.Unknown(TerminationReason.BudgetExhausted)
        }
    }

    @Test
    fun `workers should share an owned execution scope and release it on completion`() {
        val ownedScopes = arrayOfNulls<ExecutionScope>(2)
        val results = Array(2) { IntArray(3) }
        val ownedFactory = boundFactory { slot ->
            singleSliceWorker {
                ownedScopes[slot.index] = slot.executionScope
                slot.executionScope.forkJoin(3) { results[slot.index][it]++ }
            }
        }
        val owned =
            PortfolioInvocation(plan, listOf(ownedFactory), PortfolioInvocationControls(parallelism = 2), evidence)
        owned.use { it.solve(ExecutionControl.Never) }
        assertEquals(2, assertNotNull(ownedScopes[0]).parallelism)
        assertSame(ownedScopes[0], ownedScopes[1])
        for (row in results) assertContentEquals(intArrayOf(1, 1, 1), row)
        assertNull(owned.resources.execution.active)
    }

    @Test
    fun `workers should share a borrowed execution scope without closing the parent`() {
        executionScope(2) { parent ->
            val borrowedScopes = arrayOfNulls<ExecutionScope>(2)
            val borrowedFactory = boundFactory { slot ->
                singleSliceWorker {
                    borrowedScopes[slot.index] =
                        slot.executionScope
                }
            }
            val borrowed = PortfolioInvocation(
                plan,
                listOf(borrowedFactory),
                PortfolioInvocationControls(parallelism = 2, executionScope = parent),
                evidence,
            )
            borrowed.use { it.solve(ExecutionControl.Never) }
            for (s in borrowedScopes) assertSame(parent, s)
            val after = BooleanArray(2)
            parent.forkJoin(2) { after[it] = true }
            assertContentEquals(booleanArrayOf(true, true), after)
            assertNull(borrowed.resources.execution.active)
        }
    }

    @Test
    fun `nested worker failure should release the execution scope and slot resources`() {
        val failure = IllegalStateException("nested")
        val closed = BooleanArray(2)
        val failFactory = boundFactory { slot ->
            slot.own(AutoCloseable { closed[slot.index] = true })
            singleSliceWorker { slot.executionScope.forkJoin(2) { if (it == 1) throw failure } }
        }
        val failing =
            PortfolioInvocation(plan, listOf(failFactory), PortfolioInvocationControls(parallelism = 2), evidence)
        assertSame(failure, assertFailsWith<IllegalStateException> { failing.use { it.solve(ExecutionControl.Never) } })
        assertContentEquals(booleanArrayOf(true, true), closed)
        assertNull(failing.resources.execution.active)
    }

    @Test
    fun `parallel construction should seed private slots and close them once`() {
        val seeds = mutableListOf<Long>()
        val closed = mutableListOf<Int>()
        val factory = boundFactory { slot ->
            seeds += slot.seed
            slot.own(AutoCloseable { closed += slot.index })
            undecidedWorker()
        }
        val invocation = PortfolioInvocation(
            plan, listOf(factory), PortfolioInvocationControls(parallelism = 4, seed = 17), evidence,
        )
        invocation.close()
        invocation.close()
        assertEquals(listOf(17L, 18L, 19L, 20L), seeds)
        assertEquals(listOf(3, 2, 1, 0), closed)
        assertEquals(4, invocation.resources.lanes)
    }

    @Test
    fun `foreign plan failure during construction should roll back prior slots`() {
        val foreign = Problem(0, 0, emptyArray(), emptyArray()).testPlanView()
        var rolledBack = 0
        val first = boundFactory { slot ->
            slot.own(AutoCloseable { rolledBack++ })
            undecidedWorker()
        }
        val second = PortfolioArmFactory(foreign, 1, ArmFamily.LocalSearch) { error("foreign plan") }
        assertFailsWith<IllegalArgumentException> {
            PortfolioInvocation(plan, listOf(first, second), PortfolioInvocationControls(), evidence)
        }
        assertEquals(1, rolledBack)
    }

    @Test
    fun `containing cancellation should guard worker entry`() {
        var entered = false
        val cancelInv = PortfolioInvocation(
            plan, listOf(boundFactory { undecidedWorker { entered = true } }),
            PortfolioInvocationControls(cancellation = ExecutionControl { true }), evidence,
        )
        assertIs<SolveResult.Unknown>(cancelInv.use { it.solve(ExecutionControl.Never) })
        assertFalse(entered)
    }

    @Test
    fun `model only metadata should be rejected before policy admission`() {
        var admitted = false
        val incomplete = PortfolioArmFactory(plan, 0, ArmFamily.Backtrack) {
            PortfolioWorker.ofSolve("incomplete", 0) { _, _ -> SolveResult.Unsat() }
                .bindEvidence(ModelIdentity.of(source))
        }
        assertFailsWith<IllegalArgumentException> {
            PortfolioInvocation(plan, listOf(incomplete), PortfolioInvocationControls(), evidence) {
                admitted = true
                PortfolioInvocationPolicy()
            }
        }
        assertFalse(admitted)
    }

    @Test
    fun `failed replica binding should unwind workers before source owners`() {
        val runtime = EngineInvocation(plan, ModelIdentity.of(source))
        val foreign = EngineInvocation(source.testPlanView(), runtime.model)
        val closed = mutableListOf<String>()
        val replicaFactory = PortfolioArmFactory(plan, 0, ArmFamily.Backtrack, binding = {
            SourceWorkerBinding(if (it.label == "1") foreign else runtime)
        }) { slot ->
            slot.own(AutoCloseable { closed += "source${slot.index}" })
            val delegate = BacktrackSolver(source.bake()).session()
            val session = object : Session<BacktrackParams> by delegate {
                override fun close() {
                    closed += "worker${slot.index}"
                    delegate.close()
                }
            }
            PortfolioWorker.of(slot.index.toString(), 0, session, BacktrackParams(randomSeed = 0L))
        }
        assertFailsWith<IllegalArgumentException> {
            PortfolioInvocation(plan, listOf(replicaFactory), PortfolioInvocationControls(parallelism = 2), evidence)
        }
        assertEquals(listOf("worker1", "worker0", "source1", "source0"), closed)
    }

    @Test
    fun `failed binding unwind should keep primary failure and close source owners`() {
        val primary = IllegalArgumentException("invalid binding")
        var sourceClosed = false
        val delegate = BacktrackSolver(source.bake()).session()
        val throwingSession = object : Session<BacktrackParams> by delegate {
            override fun close() {
                delegate.close()
                throw primary
            }
        }
        val throwingFactory = PortfolioArmFactory(plan, 0, ArmFamily.Backtrack, binding = { throw primary }) { slot ->
            slot.own(AutoCloseable { sourceClosed = true })
            PortfolioWorker.of("failure", 0, throwingSession, BacktrackParams(randomSeed = 0L))
        }
        assertSame(primary, assertFailsWith<IllegalArgumentException> {
            PortfolioInvocation(plan, listOf(throwingFactory), PortfolioInvocationControls(), evidence)
        })
        assertEquals(true, sourceClosed)
    }

    @Test
    fun `sequential invocation should materialize descriptors lazily until solved`() {
        val runtime = EngineInvocation(plan, ModelIdentity.of(source))
        val boundEvidence = PortfolioEvidence(runtime.model, CandidateVerifier.trusting()).bindInvocation(runtime)

        for (firstSolves in listOf(true, false)) {
            val materialized = mutableListOf<Int>()
            val closed = mutableListOf<Int>()
            val inv = PortfolioInvocation(
                plan,
                listOf(
                    descriptorFactory(runtime, 0, solves = firstSolves, materialized = materialized, closed = closed),
                    descriptorFactory(runtime, 1, solves = !firstSolves, materialized = materialized, closed = closed),
                    descriptorFactory(runtime, 2, solves = false, materialized = materialized, closed = closed),
                ),
                PortfolioInvocationControls(parallelism = 1),
                boundEvidence,
            )
            assertEquals(emptyList(), materialized)
            assertIs<SolveResult.Unsat>(inv.use { it.solve(ExecutionControl.Never) })
            val expected = if (firstSolves) listOf(0) else listOf(0, 1)
            assertEquals(expected, materialized)
            assertEquals(expected.reversed(), closed)
        }
    }

    @Test
    fun `parallel invocation should defer materialization only for marked descriptors`() {
        val runtime = EngineInvocation(plan, ModelIdentity.of(source))
        val boundEvidence = PortfolioEvidence(runtime.model, CandidateVerifier.trusting()).bindInvocation(runtime)
        val parallelMat = mutableListOf<Int>()
        val parallelInv = PortfolioInvocation(
            plan,
            listOf(
                descriptorFactory(runtime, 0, deferParallel = false, materialized = parallelMat),
                descriptorFactory(runtime, 1, deferParallel = true, materialized = parallelMat),
            ),
            PortfolioInvocationControls(parallelism = 2),
            boundEvidence,
        )
        parallelInv.use { assertEquals(listOf(0), parallelMat) }
    }

    @Test
    fun `native witness verifier should require a native witness certificate`() {
        val modelSource = boolProblem(1, Clause(intArrayOf(Lit.make(0, true))))
        val identity = ModelIdentity.of(modelSource)
        val binding = EngineInvocation(modelSource.testPlanView(), identity)
        val verifier = nativeWitnessVerifier(binding, ExecutionControl.Never)
        val sample = Sample(booleanArrayOf(true), LongArray(0))

        assertIs<Verification.Indeterminate>(verifier.verify(Candidate(sample, null)))

        sample.witnessCertificate =
            EvidenceCertificate.published(CompletedEnginePublication.Witness(binding, sample, null))
        assertIs<Verification.Accepted<*, *>>(verifier.verify(Candidate(sample, null)))
    }
}
