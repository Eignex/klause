package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertSame
import kotlin.test.assertTrue

internal enum class EngineConstruction { GENERAL, COMPONENT, TABLEAU, PERSISTENT }

internal data class EngineConstructionCall(
    val kind: EngineConstruction,
    val iterationLimit: Int = 0,
    val workLimit: Long = 0L,
    val refactorUpdateLimit: Int = 0,
    val trackDegeneracy: Boolean = false,
    val zeroObjectivePricing: LpZeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
    val tieSeed: Long = 0L,
)

internal class RecordingLpEngineFactory(private val delegate: LpEngineFactory = ProductionLpEngineFactory) :
    LpEngineFactory {
    val calls = ArrayList<EngineConstructionCall>()
    val floatAllowances = ArrayList<LpFloatAllowance?>()

    override fun newGeneralSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        workLimit: Long,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): LpSolver {
        calls += EngineConstructionCall(
            EngineConstruction.GENERAL,
            workLimit = workLimit,
            zeroObjectivePricing = pricing.zeroObjective,
            tieSeed = pricing.tieSeed,
        )
        return delegate.newGeneralSolver(model, cancellation, workLimit, pricing, feasibilityTolerance)
    }

    override fun newComponentSolver(
        model: LpModel,
        parts: List<LpNeighborhood>,
        solvers: List<LpSolver>,
        isolated: IntArray,
        numericalDeductions: Boolean,
        feasibilityTolerance: Double,
    ): ComponentLpSolverCapability {
        calls += EngineConstructionCall(EngineConstruction.COMPONENT)
        return delegate.newComponentSolver(model, parts, solvers, isolated, numericalDeductions, feasibilityTolerance)
    }

    override fun newRetainedComponentSolver(
        model: LpModel,
        parts: List<LpNeighborhood>,
        solvers: List<LpSolver>,
        isolated: IntArray,
        numericalDeductions: Boolean,
        feasibilityTolerance: Double,
    ): RetainedComponentLpSolverCapability {
        calls += EngineConstructionCall(EngineConstruction.COMPONENT)
        return delegate.newRetainedComponentSolver(
            model, parts, solvers, isolated, numericalDeductions, feasibilityTolerance,
        )
    }

    override fun newTableauSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): TableauCutSolver {
        calls += EngineConstructionCall(
            EngineConstruction.TABLEAU,
            iterationLimit = iterationLimit,
            workLimit = workLimit,
            trackDegeneracy = trackDegeneracy,
            zeroObjectivePricing = pricing.zeroObjective,
            tieSeed = pricing.tieSeed,
        )
        return delegate.newTableauSolver(
            model, cancellation, iterationLimit, workLimit, trackDegeneracy, pricing, feasibilityTolerance,
        )
    }

    override fun newPersistentSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        refactorUpdateLimit: Int,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): PersistentLpSolver {
        calls += EngineConstructionCall(
            EngineConstruction.PERSISTENT,
            iterationLimit = iterationLimit,
            workLimit = workLimit,
            refactorUpdateLimit = refactorUpdateLimit,
            trackDegeneracy = trackDegeneracy,
            zeroObjectivePricing = pricing.zeroObjective,
            tieSeed = pricing.tieSeed,
        )
        val solver = delegate.newPersistentSolver(
            model,
            cancellation,
            refactorUpdateLimit,
            iterationLimit,
            workLimit,
            trackDegeneracy,
            pricing,
            feasibilityTolerance,
        )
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
        val builder = LpBuilder()
        repeat(50) {
            val column = builder.addRealVar(0.0, 1.0)
            builder.addRealRow(intArrayOf(column), doubleArrayOf(1.0), Relation.LE, 1.0)
        }
        val model = builder.build(Sense.MINIMIZE)
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newComponentSolver(
                model: LpModel,
                parts: List<LpNeighborhood>,
                solvers: List<LpSolver>,
                isolated: IntArray,
                numericalDeductions: Boolean,
                feasibilityTolerance: Double,
            ): ComponentLpSolverCapability {
                val delegate = ProductionLpEngineFactory.newComponentSolver(
                    model, parts, solvers, isolated, numericalDeductions, feasibilityTolerance,
                )
                return object : ComponentLpSolverCapability, LpSolver by delegate {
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
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newGeneralSolver(
                model: LpModel,
                cancellation: ExecutionControl,
                workLimit: Long,
                pricing: LpPricingOptions,
                feasibilityTolerance: Double,
            ): LpSolver {
                val failure = if (created++ == 0) first else second
                return closeTrackingSolver {
                    closed++
                    throw failure
                }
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
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newGeneralSolver(
                model: LpModel,
                cancellation: ExecutionControl,
                workLimit: Long,
                pricing: LpPricingOptions,
                feasibilityTolerance: Double,
            ): LpSolver {
                construction++
                if (construction == 2) error("injected construction failure")
                return closeTrackingSolver { closed++ }
            }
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
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newGeneralSolver(
                model: LpModel,
                cancellation: ExecutionControl,
                workLimit: Long,
                pricing: LpPricingOptions,
                feasibilityTolerance: Double,
            ): LpSolver {
                assertSame(token, cancellation)
                return solver
            }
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

    private fun twoComponentModel(): LpModel {
        val builder = LpBuilder()
        val x = builder.addVar(0L, 1L)
        val y = builder.addVar(0L, 1L)
        builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.LE, 1L)
        builder.addRow(intArrayOf(y), longArrayOf(1L), Relation.LE, 1L)
        return builder.build(Sense.MINIMIZE)
    }

    private fun closeTrackingSolver(onClose: () -> Unit): LpSolver = object : LpSolver {
        override fun solve(warm: Basis?): FloatLpResult? = null
        override fun solvePrimal(warm: Basis?): FloatLpResult? = null
        override val infeasibleRay: DoubleArray? = null
        override fun close() = onClose()
    }
}
