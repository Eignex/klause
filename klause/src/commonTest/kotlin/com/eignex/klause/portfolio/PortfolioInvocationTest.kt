package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.Session
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.plan.prepareExecutionPlan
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
    private val plan = source.prepareExecutionPlan()
    private val evidence = PortfolioEvidence(ModelIdentity.of(source), CandidateVerifier.trusting())

    // A backtrack arm whose workers each run in an invocation of their own.
    private fun boundFactory(create: (PortfolioWorkerSlot) -> PortfolioWorker) = PortfolioArmFactory(
        plan,
        0,
        ArmFamily.Backtrack,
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
        return PortfolioWorker.ofSolve("source", 0, resumable = { handle }) { _, _ ->
            error("Expected a resumable worker")
        }
    }

    @Test
    fun `ordinary portfolio workers join nested tasks on the same bounded scope`() {
        val scopes = arrayOfNulls<ExecutionScope>(2)
        val results = Array(2) { IntArray(3) }
        val factory = boundFactory { slot ->
            singleSliceWorker {
                val scope = slot.executionScope
                scopes[slot.index] = scope
                scope.forkJoin(3) { results[slot.index][it]++ }
            }
        }
        val controls = PortfolioInvocationControls(parallelism = 2)
        val invocation = PortfolioInvocation(plan, listOf(factory), controls, evidence)

        invocation.use { it.solve(ExecutionControl.Never) }

        assertEquals(2, assertNotNull(scopes[0]).parallelism)
        assertSame(scopes[0], scopes[1])
        for (row in results) assertContentEquals(intArrayOf(1, 1, 1), row)
        assertNull(invocation.resources.execution.active)
    }

    @Test
    fun `a borrowed scope remains available after the portfolio returns`() {
        executionScope(2) { parent ->
            val scopes = arrayOfNulls<ExecutionScope>(2)
            val factory = boundFactory { slot ->
                singleSliceWorker { scopes[slot.index] = slot.executionScope }
            }
            val controls = PortfolioInvocationControls(parallelism = 2, executionScope = parent)
            val invocation = PortfolioInvocation(plan, listOf(factory), controls, evidence)

            invocation.use { it.solve(ExecutionControl.Never) }

            for (scope in scopes) assertSame(parent, scope)
            val results = BooleanArray(2)
            parent.forkJoin(2) { results[it] = true }
            assertContentEquals(booleanArrayOf(true, true), results)
            assertNull(invocation.resources.execution.active)
        }
    }

    @Test
    fun `a failed nested task releases the scope and closes worker resources`() {
        val failure = IllegalStateException("nested")
        val closed = BooleanArray(2)
        val factory = boundFactory { slot ->
            slot.own(AutoCloseable { closed[slot.index] = true })
            singleSliceWorker { slot.executionScope.forkJoin(2) { if (it == 1) throw failure } }
        }
        val controls = PortfolioInvocationControls(parallelism = 2)
        val invocation = PortfolioInvocation(plan, listOf(factory), controls, evidence)

        val thrown = assertFailsWith<IllegalStateException> {
            invocation.use { it.solve(ExecutionControl.Never) }
        }

        assertSame(failure, thrown)
        assertContentEquals(booleanArrayOf(true, true), closed)
        assertNull(invocation.resources.execution.active)
    }

    @Test
    fun `parallel construction should create seeded private slots and close them once`() {
        val seeds = mutableListOf<Long>()
        val closed = mutableListOf<Int>()
        val factory = boundFactory { slot ->
            seeds += slot.seed
            slot.own(AutoCloseable { closed += slot.index })
            undecidedWorker()
        }
        val invocation = PortfolioInvocation(plan, listOf(factory),
            PortfolioInvocationControls(parallelism = 4, seed = 17), evidence)

        invocation.close()
        invocation.close()

        assertEquals(listOf(17L, 18L, 19L, 20L), seeds)
        assertEquals(listOf(3, 2, 1, 0), closed)
        assertEquals(4, invocation.resources.lanes)
    }

    @Test
    fun `construction failure should close private source state allocated by earlier slots`() {
        val foreign = Problem(0, 0, emptyArray(), emptyArray()).prepareExecutionPlan()
        var closed = 0
        val first = boundFactory { slot ->
            slot.own(AutoCloseable { closed++ })
            undecidedWorker()
        }
        val second = PortfolioArmFactory(foreign, 1, ArmFamily.LocalSearch) {
            error("foreign plan cannot allocate private state")
        }

        assertFailsWith<IllegalArgumentException> {
            PortfolioInvocation(plan, listOf(first, second), PortfolioInvocationControls(), evidence)
        }

        assertEquals(1, closed)
    }

    @Test
    fun `containing cancellation should prevent entry into an admitted worker`() {
        var entered = false
        val factory = boundFactory { undecidedWorker { entered = true } }
        val invocation = PortfolioInvocation(plan, listOf(factory),
            PortfolioInvocationControls(cancellation = ExecutionControl { true }), evidence)

        val result = invocation.use { it.solve(ExecutionControl.Never) }

        assertIs<SolveResult.Unknown>(result)
        assertFalse(entered)
    }

    @Test
    fun `parallel replicas should install complete bindings before policy admission`() {
        val runtime = EngineInvocation(plan, ModelIdentity.of(source))
        val bindings = mutableListOf<SourceWorkerBinding>()
        val factory = PortfolioArmFactory(
            plan,
            0,
            ArmFamily.Backtrack,
            binding = { SourceWorkerBinding(runtime, sharingInvocation = runtime) },
        ) {
            PortfolioWorker.ofSolve("replica", 0) { _, _ -> SolveResult.Unsat() }
        }

        PortfolioInvocation(plan, listOf(factory), PortfolioInvocationControls(parallelism = 3), evidence) { workers ->
            for (worker in workers) {
                val binding = assertNotNull(worker.sourceBinding)
                assertSame(runtime, binding.invocation)
                assertSame(runtime, binding.sharingInvocation)
                bindings += binding
            }
            PortfolioInvocationPolicy()
        }.close()

        assertEquals(3, bindings.size)
        assertEquals(3, bindings.toSet().size)
    }

    @Test
    fun `source scheduling should reject model only worker metadata before policy admission`() {
        var admitted = false
        val factory = PortfolioArmFactory(plan, 0, ArmFamily.Backtrack) {
            PortfolioWorker.ofSolve("incomplete", 0) { _, _ -> SolveResult.Unsat() }
                .bindEvidence(ModelIdentity.of(source))
        }

        assertFailsWith<IllegalArgumentException> {
            PortfolioInvocation(plan, listOf(factory), PortfolioInvocationControls(), evidence) {
                admitted = true
                PortfolioInvocationPolicy()
            }
        }

        assertFalse(admitted)
    }

    @Test
    fun `failed replica binding should close workers before reversing private source owners`() {
        val runtime = EngineInvocation(plan, ModelIdentity.of(source))
        val foreign = EngineInvocation(source.prepareExecutionPlan(), runtime.model)
        val closed = mutableListOf<String>()
        val factory = PortfolioArmFactory(plan, 0, ArmFamily.Backtrack, binding = {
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
            PortfolioInvocation(plan, listOf(factory), PortfolioInvocationControls(parallelism = 2), evidence)
        }

        assertEquals(listOf("worker1", "worker0", "source1", "source0"), closed)
    }

    @Test
    fun `binding failure should stay primary when worker close throws the same failure`() {
        val primary = IllegalArgumentException("invalid binding")
        var sourceClosed = false
        val delegate = BacktrackSolver(source.bake()).session()
        val session = object : Session<BacktrackParams> by delegate {
            override fun close() {
                delegate.close()
                throw primary
            }
        }
        val factory = PortfolioArmFactory(plan, 0, ArmFamily.Backtrack, binding = { throw primary }) { slot ->
            slot.own(AutoCloseable { sourceClosed = true })
            PortfolioWorker.of("failure", 0, session, BacktrackParams(randomSeed = 0L))
        }

        val failure = assertFailsWith<IllegalArgumentException> {
            PortfolioInvocation(plan, listOf(factory), PortfolioInvocationControls(), evidence)
        }

        assertSame(primary, failure)
        assertEquals(true, sourceClosed)
    }

    @Test
    fun `sequential invocation should lazily materialize workers only when scheduled`() {
        val materialized = mutableListOf<Int>()
        val closed = mutableListOf<Int>()
        val runtime = EngineInvocation(plan, ModelIdentity.of(source))
        val boundEvidence = PortfolioEvidence(runtime.model, CandidateVerifier.trusting()).bindInvocation(runtime)
        fun lazyFactory(armId: Int, solves: Boolean) = PortfolioArmFactory(
            plan,
            armId,
            ArmFamily.Backtrack,
            binding = { SourceWorkerBinding(runtime, sharingInvocation = runtime) },
            descriptor = PortfolioWorkerDescriptor(
                label = "arm-$armId",
                armId = armId,
                family = ArmFamily.Backtrack,
                withInstructions = false,
                evidenceModel = runtime.model,
            ),
        ) { slot ->
            materialized += armId
            slot.own(AutoCloseable { closed += armId })
            PortfolioWorker.ofSolve("arm-$armId", armId) { _, _ ->
                if (solves) SolveResult.Unsat() else SolveResult.Unknown(TerminationReason.BudgetExhausted)
            }
        }
        val invocation = PortfolioInvocation(
            plan,
            listOf(lazyFactory(0, solves = true), lazyFactory(1, solves = false), lazyFactory(2, solves = false)),
            PortfolioInvocationControls(parallelism = 1),
            boundEvidence,
        )
        assertEquals(emptyList(), materialized)

        val result = invocation.use { it.solve(ExecutionControl.Never) }

        assertIs<SolveResult.Unsat>(result)
        assertEquals(listOf(0), materialized)
        assertEquals(listOf(0), closed)
    }

    @Test
    fun `sequential invocation should materialize a fallback seat after seat zero yields`() {
        val materialized = mutableListOf<Int>()
        val runtime = EngineInvocation(plan, ModelIdentity.of(source))
        val boundEvidence = PortfolioEvidence(runtime.model, CandidateVerifier.trusting()).bindInvocation(runtime)
        fun lazyFactory(armId: Int, solves: Boolean) = PortfolioArmFactory(
            plan,
            armId,
            ArmFamily.Backtrack,
            binding = { SourceWorkerBinding(runtime, sharingInvocation = runtime) },
            descriptor = PortfolioWorkerDescriptor(
                label = "arm-$armId",
                armId = armId,
                family = ArmFamily.Backtrack,
                withInstructions = false,
                evidenceModel = runtime.model,
            ),
        ) {
            materialized += armId
            PortfolioWorker.ofSolve("arm-$armId", armId) { _, _ ->
                if (solves) SolveResult.Unsat() else SolveResult.Unknown(TerminationReason.BudgetExhausted)
            }
        }
        val invocation = PortfolioInvocation(
            plan,
            listOf(lazyFactory(0, solves = false), lazyFactory(1, solves = true), lazyFactory(2, solves = false)),
            PortfolioInvocationControls(parallelism = 1),
            boundEvidence,
        )

        val result = invocation.use { it.solve(ExecutionControl.Never) }

        assertIs<SolveResult.Unsat>(result)
        assertEquals(listOf(0, 1), materialized)
    }

    @Test
    fun `parallel invocation should only defer descriptors that opt into parallel materialization`() {
        val materialized = mutableListOf<Int>()
        val runtime = EngineInvocation(plan, ModelIdentity.of(source))
        val boundEvidence = PortfolioEvidence(runtime.model, CandidateVerifier.trusting()).bindInvocation(runtime)
        fun factory(armId: Int, deferParallel: Boolean) = PortfolioArmFactory(
            plan,
            armId,
            ArmFamily.Backtrack,
            binding = { SourceWorkerBinding(runtime, sharingInvocation = runtime) },
            descriptor = PortfolioWorkerDescriptor(
                label = "arm-$armId",
                armId = armId,
                family = ArmFamily.Backtrack,
                withInstructions = false,
                deferParallelMaterialization = deferParallel,
                evidenceModel = runtime.model,
            ),
        ) {
            materialized += armId
            PortfolioWorker.ofSolve("arm-$armId", armId) { _, _ -> SolveResult.Unsat() }
        }
        val invocation = PortfolioInvocation(
            plan,
            listOf(factory(0, deferParallel = false), factory(1, deferParallel = true)),
            PortfolioInvocationControls(parallelism = 2),
            boundEvidence,
        )

        try {
            assertEquals(listOf(0), materialized)
        } finally {
            invocation.close()
        }
    }
}
