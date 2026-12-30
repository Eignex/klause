package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

internal enum class EngineConstruction { GENERAL, COMPONENT, TABLEAU, PERSISTENT }

internal data class EngineConstructionCall(
    val kind: EngineConstruction,
    val iterationLimit: Int = 0,
    val workLimit: Long = 0L,
    val refactorUpdateLimit: Int = 0,
    val trackDegeneracy: Boolean = false,
    val tieSeed: Long = 0L,
)

internal class RecordingLpEngineFactory(delegate: LpEngineFactory = ProductionLpEngineFactory) :
    DecoratedLpEngineFactory(delegate) {
    val calls = ArrayList<EngineConstructionCall>()
    val floatAllowances = ArrayList<LpFloatAllowance?>()

    private fun record(kind: EngineConstruction, request: SolverRequest) {
        calls += EngineConstructionCall(
            kind,
            iterationLimit = request.iterationLimit,
            workLimit = request.workLimit,
            refactorUpdateLimit = request.refactorUpdateLimit,
            trackDegeneracy = request.trackDegeneracy,
            tieSeed = request.pricing.tieSeed,
        )
    }

    override fun generalSolver(request: SolverRequest, create: () -> LpSolver): LpSolver {
        record(EngineConstruction.GENERAL, request)
        return create()
    }

    override fun componentSolver(
        create: () -> RetainedComponentLpSolverCapability,
    ): RetainedComponentLpSolverCapability {
        calls += EngineConstructionCall(EngineConstruction.COMPONENT)
        return create()
    }

    override fun tableauSolver(request: SolverRequest, create: () -> TableauCutSolver): TableauCutSolver {
        record(EngineConstruction.TABLEAU, request)
        return create()
    }

    override fun persistentSolver(request: SolverRequest, create: () -> PersistentLpSolver): PersistentLpSolver {
        record(EngineConstruction.PERSISTENT, request)
        val solver = create()
        return object : PersistentLpSolver by solver {
            override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                floatAllowances += allowance
                return solver.resolveBounds(allowance)
            }
        }
    }
}

class LpSolverTest {

    @Test
    fun `component capability should survive an injected factory decorator`() {
        val model = separateRealRows(50, Relation.LE, 1.0) { addRealVar(0.0, 1.0) }
        val factory = object : DecoratedLpEngineFactory() {
            override fun componentSolver(
                create: () -> RetainedComponentLpSolverCapability,
            ): RetainedComponentLpSolverCapability {
                val delegate = create()
                return object : RetainedComponentLpSolverCapability, RetainedLpSolver by delegate {
                    override fun exactBound(
                        observer: LpCertificationObserver?,
                        policy: LpCertificationPolicy,
                    ): CertifiedLpBound? = delegate.exactBound(observer, policy)

                    override fun exactWitness(
                        observer: LpCertificationObserver?,
                        policy: LpCertificationPolicy,
                        cancellation: ExecutionControl,
                    ): ExactLpWitness? = delegate.exactWitness(observer, policy, cancellation)
                }
            }
        }

        val result = solveAndCertify(model, context = LpSolveContext(engineFactory = factory))

        assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
    }

    @Test
    fun `component close should release every child and preserve the first close failure`() {
        val first = IllegalStateException("first close")
        val second = IllegalStateException("second close")
        var created = 0
        var closed = 0
        val factory = generalEngineFactory { _, _ ->
            val failure = if (created++ == 0) first else second
            closeTrackingSolver {
                closed++
                throw failure
            }
        }
        val solver = newLpSolver(twoComponentModel(), factory = factory)

        val failure = assertFailsWith<IllegalStateException> { solver.close() }

        assertSame(first, failure)
        assertSame(second, failure.suppressedExceptions.single())
        assertEquals(2, closed)
        solver.close()
        assertEquals(2, closed)
    }

    @Test
    fun `component split should close owned solvers when subsolver construction throws`() {
        val model = twoComponentModel()
        var construction = 0
        var closed = 0
        val factory = generalEngineFactory { _, _ ->
            construction++
            if (construction == 2) error("injected construction failure")
            closeTrackingSolver { closed++ }
        }

        assertFailsWith<IllegalStateException> { newLpSolver(model, factory = factory) }

        assertEquals(1, closed)
    }

    @Test
    fun `a thrown solve should close the injected solver and preserve cancellation`() {
        val model = LpBuilder().apply { addVar(0L, 1L) }.build(Sense.MINIMIZE)
        var closed = false
        val token = ExecutionControl { true }
        val solver = object : LpSolver {
            override fun solve(warm: Basis?): FloatLpResult? = error("injected solve failure")
            override fun solvePrimal(warm: Basis?): FloatLpResult? = null
            override val infeasibleRay: DoubleArray? = null
            override fun close() {
                closed = true
            }
        }
        val factory = generalEngineFactory { cancellation, _ ->
            assertSame(token, cancellation)
            solver
        }

        assertFailsWith<IllegalStateException> {
            solveAndCertify(
                model,
                cancellation = token,
                componentSplit = false,
                context = LpSolveContext(engineFactory = factory),
            )
        }
        assertTrue(closed)
    }

    @Test
    fun `newLpSolver should stop when disconnected components exhaust one shared work limit`() {
        val singleWork = newLpSolver(disconnectedCopies(1)).use { solver ->
            assertTrue(assertNotNull(solver.solve()).optimal)
            solver.lastWorkOps
        }
        assertTrue(singleWork > 0L)

        newLpSolver(disconnectedCopies(3), workLimit = singleWork + 1L).use { solver ->
            val result = solver.solve()
            assertTrue(result?.optimal != true)
            assertEquals(LpFloatTermination.WORK, solver.lastTermination)
        }
    }

    @Test
    fun `newLpSolver should finish disconnected components when the shared work limit covers every block`() {
        val singleWork = newLpSolver(disconnectedCopies(1)).use { solver ->
            assertTrue(assertNotNull(solver.solve()).optimal)
            solver.lastWorkOps
        }

        newLpSolver(disconnectedCopies(3), workLimit = 4L * singleWork + 16L).use { solver ->
            val result = assertNotNull(solver.solve())
            assertTrue(result.optimal)
            assertEquals(LpFloatTermination.OPTIMAL_CANDIDATE, solver.lastTermination)
        }
    }

    private fun disconnectedCopies(count: Int): LpModel = LpBuilder().apply {
        repeat(count) {
            val x = addVar(0L, 5L, cost = 1L)
            addRow(intArrayOf(x), longArrayOf(2L), Relation.GE, 1L)
        }
    }.build(Sense.MINIMIZE)

    private fun twoComponentModel(): LpModel {
        val builder = LpBuilder()
        val x = builder.addVar(0L, 1L)
        val y = builder.addVar(0L, 1L)
        builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.LE, 1L)
        builder.addRow(intArrayOf(y), longArrayOf(1L), Relation.LE, 1L)
        return builder.build(Sense.MINIMIZE)
    }

    private fun closeTrackingSolver(onClose: () -> Unit): LpSolver = object : UnsolvedLp() {
        override fun close() = onClose()
    }
}
