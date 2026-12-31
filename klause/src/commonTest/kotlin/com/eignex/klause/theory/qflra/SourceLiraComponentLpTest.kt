package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.RealConsts
import com.eignex.klause.ir.TaggedLinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.ExactBasisLimits
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpEngineFactory
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpRefinementLimits
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.openBounds
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.realProblem
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.simplex.basis.RationalBasisLimits
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SourceLiraComponentLpTest {
    @Test
    fun `mixed point reuse should repair changed integer bounds`() {
        val source = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 0.0),
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 4.0),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
            numBoolVars = 2,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(4), null, null),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(4.0),
        )
        sourceComponent(source).use { component ->
            val session = startedSession(2, component, decisions = listOf(SearchDecision.Bool(Lit.make(0, true))))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))

            assertIs<ComponentCheck.Feasible>(component.check(session))
            val point = assertNotNull(session.model().valueOf(component.assignmentKey))
            assertTrue(point.ints.single() >= BIG_ONE)
            assertEquals(BigFraction.ofInteger(point.ints.single()), point.reals.single())
        }
    }

    @Test
    fun `complete traversal should resolve a disequality before reusing its point`() {
        val factor = reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, -2.5).withRows(
            TaggedLinearRow(
                intArrayOf(Term.ofRealVar(0)),
                RealConstants(RealConsts(doubleArrayOf()), RealConsts(doubleArrayOf(1.0)), -2.5, false),
                LinearOp.EQ, activator = 0,
            ),
        )
        val source = Problem(1, 0, emptyArray(), arrayOf(factor), numRealVars = 1,
            realLower = doubleArrayOf(0.125), realUpper = doubleArrayOf(0.125))
        sourceComponent(source).use { component ->
            val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1))
            session.initialize()

            session.push(SearchDecision.Bool(Lit.make(0, false)))
            val result = assertIs<SearchResult.Satisfied>(session.solve(1))

            val value = assertNotNull(result.model.valueOf(component.assignmentKey)).reals.single()
            assertEquals(BigFraction.ofLong(8).reciprocal(), value)
        }
    }

    @Test
    fun `cancellation should invalidate an earlier feasible complete check`() {
        var stopped = false
        sourceComponent(halfIntegerSource()).use { component ->
            val session = SearchSession(
                listOf(component),
                cancellation = ExecutionControl { stopped },
                atoms = SearchAtomRegistry(0),
            )
            session.initialize()
            val solved = assertIs<SearchResult.Satisfied>(session.solve(0))
            val original = assertNotNull(solved.model.valueOf(component.assignmentKey)).ints.single()
            assertEquals(bigIntOf(0), original)
            stopped = true
            assertIs<ComponentCheck.Indeterminate>(session.check())
            stopped = false
            assertIs<ComponentCheck.Feasible>(session.check())
            val restored = assertNotNull(session.model().valueOf(component.assignmentKey)).ints.single()
            assertEquals(bigIntOf(0), restored)
        }
    }

    @Test
    fun `pure integer open Boolean branches should keep full complete witness checks`() {
        val source = intProblem(
            openBounds(2),
            Linear.reified(Lit.make(0, true), intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 5),
            numBoolVars = 2,
        )
        sourceComponent(source).use { component ->
            val session = startedSession(2, component)

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
            assertIs<ComponentCheck.Feasible>(component.check(session))
            val values = assertNotNull(session.model().valueOf(component.assignmentKey)).ints
            assertTrue(values[0] + values[1] >= bigIntOf(2))
            assertTrue(values[0] <= bigIntOf(5))
        }
    }

    @Test
    fun `a pure integer row should refute a contradicting guard`() {
        val source = intProblem(
            openBounds(2),
            Linear.reified(Lit.make(0, true), intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1),
            Linear.reified(Lit.make(1, true), intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
            Linear.reified(Lit.make(2, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 0),
            numBoolVars = 3,
        )
        sourceComponent(source).use { component ->
            val session = startedSession(3, component, decisions = listOf(SearchDecision.Bool(Lit.make(0, true))))

            assertEquals(false, session.boolValue(1))
            assertContentEquals(
                intArrayOf(Lit.make(0, false), Lit.make(1, false)),
                assertNotNull(session.reasonFor(1)).literals.sortedArray(),
            )
        }
    }

    // Bool 0 states r0 + r1 - r2 < 1 over r0 + r1 - r2 = x, whose closure keeps x = 1 feasible.
    private fun residualSource(bound: Linear) = realProblem(
        Linear(
            intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, -1.0),
            LinearOp.EQ, 0.0,
        ),
        Linear.reified(
            Lit.make(0, true), intArrayOf(), doubleArrayOf(), intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, -1.0),
            LinearOp.LE, 1.0, strict = true,
        ),
        bound,
        reifiedRealRow(Lit.make(2, true), intArrayOf(3), doubleArrayOf(1.0), LinearOp.GE, 1.0),
        numBoolVars = 3,
        intBounds = openBounds(),
        realLower = DoubleArray(4) { 0.0 },
        realUpper = DoubleArray(4) { 8.0 },
    )

    private fun halfIntegerSource() = intProblem(
        IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(1), null, null),
        Linear(intArrayOf(2), intArrayOf(0), LinearOp.LE, 1),
    )
}

internal class TrackingLpFactory(
    private val resolve: (PersistentLpSolver, LpFloatAllowance?) -> FloatLpResult? = { solver, allowance ->
        solver.resolveBounds(allowance)
    },
) : LpEngineFactory by ProductionLpEngineFactory {
    var created = 0
    var closed = 0
    lateinit var lastCancellation: ExecutionControl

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
        created++
        lastCancellation = cancellation
        val delegate = ProductionLpEngineFactory.newPersistentSolver(
            model,
            cancellation,
            refactorUpdateLimit,
            iterationLimit,
            workLimit,
            trackDegeneracy,
            pricing,
        )
        return object : PersistentLpSolver by delegate {
            override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? = resolve(delegate, allowance)

            override fun close() {
                closed++
                delegate.close()
            }
        }
    }
}

// The float optimum survives while every exact reconstruction, refinement and continuation declines.
internal fun declinedReconstruction(column: Int = 0, error: Double = 1e-6) = LpSolveContext(
    engineFactory = TrackingLpFactory { solver, allowance ->
        solver.resolveBounds(allowance)?.let { res ->
            FloatLpResult(
                res.basis,
                res.objective,
                res.duals,
                res.primal.copyOf().also { it[column] += error },
                optimal = true,
                exactState = res.exactState,
            )
        }
    },
    refinementLimits = LpRefinementLimits(maxRounds = 0, maxCoordinates = 0),
    exactContinuationLimits = ExactContinuationLimits(maxRows = 0, maxColumns = 0),
    reconstructionLimits = ReconstructionLimits(maxCoordinates = 0),
    basisLimits = ExactBasisLimits(
        factor = RationalBasisLimits(dimension = 0),
        verification = ReconstructionLimits(maxCoordinates = 0),
    ),
)
