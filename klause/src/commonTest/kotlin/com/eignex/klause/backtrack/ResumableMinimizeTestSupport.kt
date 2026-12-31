package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.EngineConstruction
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.RecordingLpEngineFactory
import com.eignex.klause.lp.engine.persistentEngineFactory
import com.eignex.klause.lp.engine.production
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import kotlin.test.assertEquals
import kotlin.test.assertTrue

internal class UnresolvedRealLeafFixture(val withIncumbent: Boolean) {
    val problem = realProblem(
        Linear(
            if (withIncumbent) longArrayOf(1L) else longArrayOf(),
            if (withIncumbent) intArrayOf(0) else intArrayOf(),
            doubleArrayOf(2.0),
            intArrayOf(0),
            LinearOp.EQ,
            if (withIncumbent) 2L else 1L,
        ),
        intDomains = if (withIncumbent) arrayOf(IntDomain(0L, 1L)) else emptyArray(),
        realLower = doubleArrayOf(0.0),
        realUpper = doubleArrayOf(1.0),
    ).bake()
    val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
    var opened = 0
    var closed = 0
    var persistentOpened = 0
    var persistentClosed = 0
    var visited = 0
    val factory = RecordingLpEngineFactory(persistentEngineFactory { request ->
        val delegate = request.production()
        val leaf = request.iterationLimit == 0 && request.workLimit == 0L
        persistentOpened++
        if (leaf) opened++
        object : PersistentLpSolver by delegate {
            override fun solve(warm: Basis?): FloatLpResult? {
                if (leaf) visited++
                return delegate.solve(warm)
            }

            override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                if (leaf) visited++
                return delegate.resolveBounds(allowance)
            }

            override fun close() {
                persistentClosed++
                if (leaf) closed++
                delegate.close()
            }
        }
    })
    var acceptProof: (Int, LpCertifier) -> Boolean = { leaf, _ -> withIncumbent && leaf == 1 }
    val attempts = ArrayList<Pair<Int, Boolean>>()
    val context = LpSolveContext(
        factory,
        object : LpCertificationPolicy {
            override fun accepts(certifier: LpCertifier, successful: Boolean): Boolean {
                val leaf = visited
                attempts += leaf to successful
                return successful && acceptProof(leaf, certifier)
            }
        },
    )
    val solver = BacktrackSolver.withLp(problem, context)
    val params = BacktrackParams(
        randomSeed = 0L,
        valueSelector = IndomainMin,
    )

    fun assertVisitedLeaves(ownersReleased: Boolean = true) {
        val primaryLeaves = if (withIncumbent) 2 else 1
        assertTrue(visited in primaryLeaves..2 * primaryLeaves)
        assertEquals(0, factory.calls.count { it.kind == EngineConstruction.GENERAL })
        assertTrue(attempts.any { it.first == (if (withIncumbent) 2 else 1) && it.second })
        assertEquals(if (ownersReleased) opened else 0, closed)
    }

    fun assertIncumbent(sample: Sample) {
        assertEquals(0L, sample.ints.single())
        assertEquals(1.0, sample.reals.single())
        assertEquals(2.0, sample.ints.single() + 2.0 * sample.reals.single())
        assertTrue(sample.reals.single() in 0.0..1.0)
        assertTrue(0.5 < objective.evaluate(sample))
    }
}

internal object FiniteCutoffKnapsackFixture {
    val weights = intArrayOf(6, 3)
    val profits = longArrayOf(7, 8)
    val problem = intProblem(
        Linear(weights.copyOf(), IntArray(weights.size) { it }, LinearOp.LE, 25),
        *Array(weights.size) { IntDomain(0, 1) },
    ).bake()
    val objective = LinearObjective(intCoefficients = LongArray(profits.size) { -profits[it] }, constant = 11L)
    val params = BacktrackParams(
        randomSeed = 62L,
        lubyRestartBase = 1,
        relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = true, boundEvery = 1, rootMaxWork = 1L)),
    )

    fun sourceCost(mask: Int): Long = 11L - profits.indices.sumOf { if (mask and (1 shl it) != 0) profits[it] else 0L }

    fun improvingMasks(cutoff: Long, firstValue: Long? = null): List<Int> =
        (0 until (1 shl weights.size)).filter { mask ->
            (firstValue == null || (mask and 1).toLong() == firstValue) &&
                weights.indices.sumOf { if (mask and (1 shl it) != 0) weights[it] else 0 } <= 25 &&
                sourceCost(mask) < cutoff
        }
}

internal fun equalPair() =
    intProblem(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0), IntDomain(0, 3), IntDomain(0, 3))

internal class AttemptUpperBounds(private val variable: Int) : SearchBranchAttemptObserver {
    private var session: PropagationSession? = null
    val exchange = onSearchStart { session = it }
    val bounds = ArrayList<Long?>()

    override fun onAttempt(decision: SearchDecision, context: SearchContext) {
        bounds += session?.intDomain(variable)?.max
    }
}

internal fun onSearchStart(action: (PropagationSession) -> Unit) = object : ClauseExchange {
    override fun onRestart(session: PropagationSession) = Unit
    override fun onSearchStart(session: PropagationSession) = action(session)
}
