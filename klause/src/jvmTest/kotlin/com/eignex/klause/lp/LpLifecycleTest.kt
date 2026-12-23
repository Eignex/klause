package com.eignex.klause.lp

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.boundingEngine
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.CertifiedLpBound
import com.eignex.klause.lp.engine.ComponentLpSolverCapability
import com.eignex.klause.lp.engine.ExactLpWitness
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpEngineFactory
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpNeighborhood
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.ProductionLpCertificationPolicy
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
import com.eignex.klause.lp.engine.RetainedComponentLpSolverCapability
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.TableauCutRequest
import com.eignex.klause.lp.engine.TableauCutSolver
import com.eignex.klause.lp.engine.TableauCuts
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

private enum class LifecycleKind { GENERAL, COMPONENT, TABLEAU, PERSISTENT }

private class LifecycleRecord(val kind: LifecycleKind, val index: Int) {
    var closes = 0
    var usesAfterClose = 0
    var operations = 0
    var solves = 0
    var factorizations = 0
    var warmAttempts = 0
    var closed = false

    fun use() {
        if (closed) usesAfterClose++
        operations++
    }

    fun close(delegate: () -> Unit, fail: Boolean = false) {
        closes++
        if (closed) return
        closed = true
        delegate()
        if (fail) error("close failure $index")
    }

    fun <T> solve(solver: LpSolver, action: () -> T): T {
        use()
        val result = action()
        solves++
        factorizations += solver.lastRefactorizations
        warmAttempts += solver.lastMetrics.warmAttempts
        return result
    }
}

private class LifecycleFactory : LpEngineFactory {
    val records = ArrayList<LifecycleRecord>()
    var failPersistentAcquisitionAt: Int? = null
    var failCloseAt: Int? = null
    var failPersistentClose = false
    var gatedSolveDeclines = false
    private var persistentAttempts = 0

    val persistent: List<LifecycleRecord> get() = records.filter { it.kind == LifecycleKind.PERSISTENT }

    override fun newGeneralSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        workLimit: Long,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): LpSolver {
        val delegate = ProductionLpEngineFactory.newGeneralSolver(
            model, cancellation, workLimit, pricing, feasibilityTolerance,
        )
        val record = record(LifecycleKind.GENERAL)
        return object : LpSolver by delegate {
            override fun solve(warm: Basis?): FloatLpResult? = record.solve(delegate) { delegate.solve(warm) }

            override fun solvePrimal(warm: Basis?): FloatLpResult? = record.solve(delegate) {
                delegate.solvePrimal(warm)
            }

            override fun close() = record.close(delegate::close, fails(record))
        }
    }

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
        val record = record(LifecycleKind.COMPONENT)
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

            override fun close() = record.close(delegate::close, fails(record))
        }
    }

    override fun newRetainedComponentSolver(
        model: LpModel,
        parts: List<LpNeighborhood>,
        solvers: List<LpSolver>,
        isolated: IntArray,
        numericalDeductions: Boolean,
        feasibilityTolerance: Double,
    ): RetainedComponentLpSolverCapability {
        val delegate = ProductionLpEngineFactory.newRetainedComponentSolver(
            model, parts, solvers, isolated, numericalDeductions, feasibilityTolerance,
        )
        val record = record(LifecycleKind.COMPONENT)
        return object : RetainedComponentLpSolverCapability by delegate {
            override fun adopt(state: LpExactState, token: ExecutionControl): Boolean {
                record.use()
                return delegate.adopt(state, token)
            }

            override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? =
                record.solve(delegate) { delegate.resolveBounds(allowance) }

            override fun close() = record.close(delegate::close, fails(record))
        }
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
        val delegate = ProductionLpEngineFactory.newTableauSolver(
            model,
            cancellation,
            iterationLimit,
            workLimit,
            trackDegeneracy,
            pricing,
            feasibilityTolerance,
        )
        val record = record(LifecycleKind.TABLEAU)
        return object : TableauCutSolver, LpSolver by delegate {
            override fun solve(warm: Basis?): FloatLpResult? = record.solve(delegate) { delegate.solve(warm) }

            override fun solvePrimal(warm: Basis?): FloatLpResult? = record.solve(delegate) {
                delegate.solvePrimal(warm)
            }

            override fun tableauCuts(request: TableauCutRequest): TableauCuts = delegate.tableauCuts(request)

            override fun close() = record.close(delegate::close, fails(record))
        }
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
        persistentAttempts++
        if (persistentAttempts == failPersistentAcquisitionAt) error("persistent acquisition failure")
        val delegate = ProductionLpEngineFactory.newPersistentSolver(
            model,
            cancellation,
            refactorUpdateLimit,
            iterationLimit,
            workLimit,
            trackDegeneracy,
            pricing,
            feasibilityTolerance,
        )
        val record = record(LifecycleKind.PERSISTENT)
        return object : PersistentLpSolver by delegate {
            override fun prepareLogicals(token: ExecutionControl): Basis? {
                record.use()
                return try {
                    delegate.prepareLogicals(token)
                } finally {
                    record.factorizations += delegate.lastRefactorizations
                }
            }

            override fun adopt(state: LpExactState, token: ExecutionControl): Boolean {
                record.use()
                return delegate.adopt(state, token)
            }

            override fun solve(warm: Basis?): FloatLpResult? = record.solve(delegate) { delegate.solve(warm) }

            override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? =
                record.solve(delegate) { delegate.resolveBounds(allowance) }

            override fun resolveGated(enforced: BooleanArray): FloatLpResult? = record.solve(delegate) {
                if (gatedSolveDeclines) null else delegate.resolveGated(enforced)
            }

            override fun close() = record.close(delegate::close, fails(record))
        }
    }

    fun assertAllClosed() {
        assertTrue(records.isNotEmpty())
        assertTrue(records.all { it.closed }, records.toString())
        assertTrue(records.all { it.closes == 1 }, records.toString())
        assertTrue(records.all { it.usesAfterClose == 0 }, records.toString())
    }

    private fun record(kind: LifecycleKind): LifecycleRecord = LifecycleRecord(kind, records.size).also(records::add)

    private fun fails(record: LifecycleRecord): Boolean =
        record.index == failCloseAt || (failPersistentClose && record.kind == LifecycleKind.PERSISTENT)
}

class LpLifecycleTest {
    @Test
    fun `solve should close persistent solvers before returning`() {
        val factory = LifecycleFactory()
        val solver = BacktrackSolver(enumerationProblem().bake(), context(factory))

        solver.solve(params())

        factory.assertAllClosed()
    }

    @Test
    fun `LP refuted UNSAT terminal should close its persistent solver`() {
        val factory = LifecycleFactory()
        val solver = BacktrackSolver(lpInfeasibleProblem().bake(), context(factory))

        assertIs<SolveResult.Unsat>(solver.solve(params()))

        factory.assertAllClosed()
    }

    @Test
    fun `paused resumable search should retain factors until explicit close`() {
        val factory = LifecycleFactory()
        val search = BacktrackSolver(wideProblem().bake(), context(factory)).resumable(
            objective(),
            params().copy(lpConfig = null),
        )

        assertNull(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 8L) {})
        val beforeResume = factory.persistent.single()
        assertFalse(beforeResume.closed)
        val operations = beforeResume.operations

        // A slice can repay an earlier overrun without exploring.
        repeat(RESUME_ATTEMPTS) {
            if (beforeResume.operations == operations) {
                assertNull(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L) {})
            }
        }

        assertEquals(1, factory.persistent.size)
        assertTrue(beforeResume.operations > operations)
        assertFalse(beforeResume.closed)
        search.close()
        search.close()
        factory.assertAllClosed()
    }

    @Test
    fun `repair rebind failure should close retained factors and keep the primary failure`() {
        var starts = 0
        val exchange = object : ClauseExchange {
            override fun onRestart(session: PropagationSession) = Unit

            override fun onSearchStart(session: PropagationSession) {
                if (++starts == 3) error("rebind failure")
            }
        }
        val factory = LifecycleFactory().also { it.failPersistentClose = true }
        val solver = BacktrackSolver(wideProblem().bake(), context(factory))
        val repair = solver.openRepair(objective(), params().copy(clauseExchange = exchange))
        repair.repair(
            Assumptions.None,
            decisionBudget = 2L,
            cutoff = Double.POSITIVE_INFINITY,
            cancellation = ExecutionControl.Never,
        )

        val failure = assertFailsWith<IllegalStateException> {
            repair.repair(
                Assumptions.None,
                decisionBudget = 2L,
                cutoff = Double.POSITIVE_INFINITY,
                cancellation = ExecutionControl.Never,
            )
        }

        assertEquals("rebind failure", failure.message)
        assertTrue(failure.suppressed.any { it.message?.startsWith("close failure") == true })
        factory.assertAllClosed()
    }

    @Test
    fun `callback failure should close the resumable owner and keep the primary failure`() {
        val factory = LifecycleFactory().also { it.failPersistentClose = true }
        val search = BacktrackSolver(wideProblem().bake(), context(factory)).resumable(
            objective(),
            params().copy(lpConfig = null),
        )

        val failure = assertFailsWith<IllegalStateException> {
            search.runSlice(ExecutionControl.Never, 60_000) { error("callback failure") }
        }

        assertEquals("callback failure", failure.message)
        assertTrue(failure.suppressed.any { it.message?.startsWith("close failure") == true })
        factory.assertAllClosed()
    }

    @Test
    fun `replacement should close the displaced solver`() {
        val factory = LifecycleFactory()
        val engine = reifiedEngine(factory)
        engine.pruneNode(PropagationSession(reifiedProblem()), Double.POSITIVE_INFINITY, -1, true)
        val pinned = PropagationSession(reifiedProblem()).also { it.implyBool(0, true) }

        engine.pruneNode(pinned, Double.POSITIVE_INFINITY, -1, true)

        assertTrue(factory.persistent.first().closed)
        assertFalse(factory.persistent.last().closed)
        engine.close()
        factory.assertAllClosed()
    }

    @Test
    fun `close failure should not prevent releasing the other owned solver`() {
        val factory = LifecycleFactory().also {
            it.failCloseAt = 0
            it.gatedSolveDeclines = true
        }
        val problem = gatedProblem()
        val engine = LpEngine(
            problem,
            LinearObjective(intCoefficients = LongArray(0)),
            LpParams(lpPlan = LpPlan(bounding = true, realResidual = true)),
            SolveStatsSink("lifecycle"),
            context(factory),
        )
        val model = LpBuilder().apply { addVar(0L, 1L) }.build(Sense.MINIMIZE)
        engine.nodeSimplex = factory.newPersistentSolver(
            model,
            ExecutionControl.Never,
            50,
            0,
            0L,
            false,
            LpPricingOptions(),
        )
        engine.gatedResidual(PropagationSession(problem))

        assertFailsWith<IllegalStateException> { engine.close() }

        assertEquals(2, factory.persistent.size)
        assertTrue(factory.persistent.all { it.closed })
        assertTrue(factory.persistent.all { it.closes == 1 })
    }

    private fun context(factory: LifecycleFactory) = LpSolveContext(factory, ProductionLpCertificationPolicy)

    private fun params() = BacktrackParams(
        randomSeed = 0L,
        lpConfig = LpConfig(),
        lpPlan = LpPlan(bounding = true),
    )

    private fun objective() = LinearObjective(intCoefficients = LongArray(6) { (it % 4 + 1).toLong() })

    private fun wideProblem(): Problem {
        val n = 6
        val vars = IntArray(n) { it }
        return Problem(
            0,
            n,
            Array(n) { IntDomain(0, 3) },
            arrayOf<Factor>(
                Linear(LongArray(n) { 1L }, vars, LinearOp.GE, 11L),
                Linear(LongArray(n) { if (it % 2 == 0) 2L else 1L }, vars, LinearOp.LE, 19L),
                Linear(LongArray(n) { if (it % 3 == 0) 3L else 1L }, vars, LinearOp.LE, 20L),
            ),
        )
    }

    private fun enumerationProblem(): Problem = Problem(
        0,
        3,
        Array(3) { IntDomain(0, 1) },
        arrayOf<Factor>(Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.GE, 1)),
    )

    private fun lpInfeasibleProblem(): Problem = Problem(
        0,
        3,
        Array(3) { IntDomain(0, 1) },
        arrayOf<Factor>(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 1),
        ),
    )

    private fun reifiedProblem(): Problem = Problem(
        1,
        1,
        arrayOf(IntDomain(0, 2)),
        arrayOf<Factor>(Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)),
    )

    private fun reifiedEngine(factory: LifecycleFactory): LpEngine {
        val problem = reifiedProblem()
        return boundingEngine(
            problem, LinearObjective(intCoefficients = longArrayOf(1L)), SolveStatsSink("lifecycle"), context(factory),
        )
    }

    private fun gatedProblem(): Problem = realProblem(
        reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 2.0),
        numBoolVars = 1,
        realLower = doubleArrayOf(0.0),
        realUpper = doubleArrayOf(1.0),
    )
}

private const val RESUME_ATTEMPTS = 64
