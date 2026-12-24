package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.solver.pipeline.WeightedClauseRelaxation
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class WeightedClauseWorkersTest {
    private val wcnf = """
        h 1 2 3 0
        h 1 4 0
        h -5 0
        5 -1 5 0
        1 -2 5 0
        1 -3 5 0
        1 -4 5 0
    """.trimIndent() + "\n"

    private fun prepareSource() = assertNotNull(
        assertIs<DeferredSourceOutcome.Ready>(
            Dimacs.parseWcnf(wcnf).prepare(KlauseConfig.current.problemSettings()),
        ).attachment.weightedClauses,
    )

    @Test
    fun `weighted ALNS publishes extended incumbents to shared solutions pool`() {
        val source = prepareSource()
        val hard = source.problem.bake()
        val exchange = IncumbentExchange.minimizing<Sample>()
        var relaxation: WeightedClauseRelaxation? = null
        val workers = WeightedClauseWorkers(
            source,
            hard,
            PortfolioScenario(kind = Kind.COP, arms = 1, engine = EngineMix.MIXED, cores = 1),
            hasCompletePeers = true,
            cancellation = ExecutionControl.Never,
        ) { view ->
            relaxation = view
            SharedPools(clauses = null, cuts = null, solutions = exchange)
        }

        val worker = workers.materialize(AlnsWorkerConfig(), index = 0, armId = 0, seed = 1L, lsLambda = 1.0, null)
        try {
            val found = assertNotNull(
                worker.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never, maxInstructions = 200L)
                    .filterIsInstance<MinimizeResult.WithSample>()
                    .lastOrNull(),
            )
            val view = assertNotNull(relaxation)
            val pooled = assertNotNull(exchange.current())
            assertEquals(view.problem.numBoolVars, pooled.assignment.numBoolVars)
            assertEquals(
                workers.objective.evaluateExact(found.sample),
                view.objective.evaluateExact(pooled.assignment),
            )
        } finally {
            worker.close()
        }
    }

    @Test
    fun `weighted ALNS adopts a better extended incumbent from shared solutions pool`() {
        val source = prepareSource()
        val hard = source.problem.bake()
        val exchange = IncumbentExchange.minimizing<Sample>()
        val workers = WeightedClauseWorkers(
            source,
            hard,
            PortfolioScenario(kind = Kind.COP, arms = 1, engine = EngineMix.MIXED, cores = 1),
            hasCompletePeers = true,
            cancellation = ExecutionControl.Never,
        ) { view ->
            val optimalSource = Sample(booleanArrayOf(false, true, false, true, false), LongArray(0))
            val extended = assertNotNull(view.extend(optimalSource, ExecutionControl.Never))
            exchange.offer(extended, 2.0)
            SharedPools(clauses = null, cuts = null, solutions = exchange)
        }

        val worker = workers.materialize(AlnsWorkerConfig(), index = 0, armId = 0, seed = 1L, lsLambda = 1.0, null)
        val suboptimal = Sample(booleanArrayOf(true, false, false, false, false), LongArray(0))
        try {
            val result = assertIs<MinimizeResult.WithSample>(
                worker.improvements(
                    { Double.POSITIVE_INFINITY },
                    ExecutionControl.Never,
                    warmStart = suboptimal,
                    maxInstructions = 0L,
                ).last(),
            )
            assertEquals(2.0, result.objective)
            assertEquals(source.numOriginalBoolVars, result.sample.numBoolVars)
        } finally {
            worker.close()
        }
    }

    @Test
    fun `weighted local search publishes extended incumbents to shared solutions pool`() {
        val source = prepareSource()
        val hard = source.problem.bake()
        val exchange = IncumbentExchange.minimizing<Sample>()
        var relaxation: WeightedClauseRelaxation? = null
        val workers = WeightedClauseWorkers(
            source,
            hard,
            PortfolioScenario(kind = Kind.COP, arms = 1, engine = EngineMix.MIXED, cores = 1),
            hasCompletePeers = true,
            cancellation = ExecutionControl.Never,
        ) { view ->
            relaxation = view
            SharedPools(clauses = null, cuts = null, solutions = exchange)
        }

        val worker = workers.materialize(
            LocalSearchWorkerConfig.byLabel("cbls/fixed"),
            index = 0,
            armId = 0,
            seed = 1L,
            lsLambda = 1.0,
            onEvent = null,
        )
        try {
            val found = assertNotNull(
                worker.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never, maxInstructions = 200L)
                    .filterIsInstance<MinimizeResult.WithSample>()
                    .lastOrNull(),
            )
            val view = assertNotNull(relaxation)
            val pooled = assertNotNull(exchange.current())
            assertEquals(view.problem.numBoolVars, pooled.assignment.numBoolVars)
            assertEquals(
                workers.objective.evaluateExact(found.sample),
                view.objective.evaluateExact(pooled.assignment),
            )
        } finally {
            worker.close()
        }
    }

    @Test
    fun `projected weighted backtrack worker activates cutoff row from canonical shared incumbent`() {
        val source = prepareSource()
        val hard = source.problem.bake()
        var observed: PropagationSession? = null
        val values = ArrayList<Boolean?>()
        val attempts = object : SearchBranchAttemptObserver {
            override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                values += observed?.boolValue(0)
            }
        }
        val captureSession = object : ClauseExchange {
            override fun onRestart(session: PropagationSession) = Unit
            override fun onSearchStart(session: PropagationSession) {
                observed = session
            }
        }
        val workers = WeightedClauseWorkers(
            source,
            hard,
            PortfolioScenario(kind = Kind.COP, arms = 1, engine = EngineMix.MIXED, cores = 1),
            hasCompletePeers = true,
            cancellation = ExecutionControl.Never,
        ) { _ ->
            SharedPools(clauses = null, cuts = null, solutions = IncumbentExchange.minimizing())
        }
        val recipe = BacktrackWorkerConfig.ofParams(
            "sat-cutoff",
            BacktrackParams(
                randomSeed = 0L,
                nativeSat = true,
                variableSelector = InputOrder,
                valueSelector = IndomainMax,
                branchObserver = attempts,
                clauseExchange = captureSession,
            ),
        )
        val worker = workers.materialize(BacktrackWorkerConfig(recipe), 0, 0, 0L, 1.0, null)
        // Canonical assignment: b0=false, b1=b2=b3=true, b4=false has exact cost 3, forcing heavy b0 (cost 5) false.
        val shared = IncumbentSource {
            VerifiedIncumbent(Sample(booleanArrayOf(false, true, true, true, false), LongArray(0)), 3.0, 1L)
        }
        try {
            val search = assertNotNull(
                worker.newResumableSearch(
                    readBound = { 3.0 },
                    cancellation = ExecutionControl.Never,
                    sharedIncumbents = shared,
                ),
            )
            search.use { handle ->
                val result = assertIs<MinimizeResult.BestFound>(
                    handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
                )
                assertEquals(2.0, result.objective)
            }
            assertTrue(values.isNotEmpty() && values.all { it == false }, "$values")
        } finally {
            worker.close()
        }
    }
}
