package com.eignex.klause.portfolio
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.UnresolvedRealLeafFixture
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.EngineInvocation
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.validation.finite.finiteWitnessVerifier
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toDouble
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class PortfolioIncumbentAcceptanceTest {
    private fun exactIncumbents(values: List<BigFraction>) = PortfolioIncumbents(
        valueOf = { values[it.sample.ints.single().toInt()] },
        improves = { candidate, standing -> candidate < standing },
        approximateValue = { it.toDouble() },
        gain = { standing, candidate -> (standing - candidate).toDouble() },
    )

    private fun exactWorker(values: List<BigFraction>) = PortfolioWorker.ofMinimize("exact", 0) { _, _, _, _ ->
        sequence {
            for (i in values.indices) {
                yield(
                    MinimizeResult.BestFound(
                        Sample(BooleanArray(0), longArrayOf(i.toLong())),
                        values[i].toDouble(),
                        TerminationReason.BudgetExhausted,
                    ),
                )
            }
            yield(MinimizeResult.Unknown(TerminationReason.SearchExhausted))
        }
    }

    private fun improvingSearch(value: Long) = TrackingResumableSearch(
        MinimizeResult.Unknown(TerminationReason.Unsupported),
        MinimizeResult.BestFound(
            Sample(BooleanArray(0), longArrayOf(value)), value.toDouble(), TerminationReason.BudgetExhausted,
        ),
    )

    @Test
    fun `exact improvements should install with monotonic versions across tied and infinite projections`() {
        for ((num, den) in listOf("9223372036854775808" to "1", "9007199254740992" to "9007199254740991")) {
            val best = BigFraction.of(parseBigInt(num), parseBigInt(den))
            val step = BigFraction.of(BIG_ONE, parseBigInt(den))
            val values = listOf(best + step, best, best + step)
            val incumbents = exactIncumbents(values)
            val reported = ArrayList<Long>()
            val accepted = mutableListOf<VerifiedIncumbent<Sample, BigFraction>>()
            val result = Portfolio.thompson(listOf(exactWorker(values))).use { p ->
                p.minimize(
                    ExecutionControl.Never,
                    { reported += checkNotNull(it.result.assignment).ints.single() },
                    incumbents,
                    onAccepted = {
                        assertEquals(it.objective, incumbents.exchange.current()?.objective)
                        accepted += it
                    },
                )
            }
            assertEquals(1L, assertIs<MinimizeResult.Optimal>(result).sample.ints.single())
            assertEquals(best, incumbents.exchange.current()?.objective)
            assertEquals(listOf(0L, 1L), reported)
            assertEquals(listOf(1L, 2L), accepted.map { it.version })
            assertEquals(listOf(best + step, best), accepted.map { it.objective })
        }

        val huge = parseBigInt("1" + "0".repeat(400))
        val infValues = listOf(huge + BIG_ONE, huge)
        val infIncumbents = PortfolioIncumbents(
            valueOf = { infValues[it.sample.ints.single().toInt()] },
            improves = { a, b -> a < b },
            approximateValue = { Double.POSITIVE_INFINITY },
            gain = { s, c -> (s - c).toDouble() },
        )
        var next = 0
        val infWorker = PortfolioWorker.ofMinimize("exact", 0) { _, _, _, _ ->
            sequence {
                val i = next++
                yield(
                    MinimizeResult.BestFound(
                        Sample(BooleanArray(0), longArrayOf(i.toLong())),
                        Double.POSITIVE_INFINITY,
                        TerminationReason.BudgetExhausted,
                    ),
                )
                yield(
                    MinimizeResult.Unknown(
                        if (next ==
                            infValues.size) TerminationReason.SearchExhausted else TerminationReason.BudgetExhausted,
                    ),
                )
            }
        }
        val infResult = Portfolio.thompson(listOf(infWorker)).use {
            it.minimize(ExecutionControl.Never, null, infIncumbents)
        }
        assertEquals(1L, assertIs<MinimizeResult.Optimal>(infResult).sample.ints.single())
        assertEquals(huge, infIncumbents.exchange.current()?.objective)
    }

    @Test
    fun `a conditional completed refutation should not finish a weaker runtime invocation`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(Lit.make(0, true)))))
        val plan = source.prepareExecutionPlan()
        val identity = ModelIdentity.of(source)
        val conditional =
            EngineInvocation(plan, identity, executionAssumptions = Assumptions(bools = mapOf(0 to false)))
        val worker = PortfolioWorker.ofSolve("conditional", 0) { _, _ -> SolveResult.Unsat() }
            .bindSource(SourceWorkerBinding(conditional))
        val portfolio = Portfolio.thompson(listOf(worker)).also {
            it.evidenceVerification = PortfolioEvidence(identity, finiteWitnessVerifier(source.bake(), null))
                .bindInvocation(EngineInvocation(plan, identity))
        }
        assertIs<SolveResult.Unknown>(portfolio.use { it.solve(ExecutionControl.Never) })
    }

    @Test
    fun `real unresolved arms should terminate cleanly with or without an incumbent`() {
        for (withIncumbent in listOf(false, true)) {
            val fixtures = List(2) { UnresolvedRealLeafFixture(withIncumbent) }
            val workers = fixtures.mapIndexed { i, f -> f.worker("real#$i", i) }
            var polls = 0
            Portfolio.thompson(workers).use { portfolio ->
                val offered = ArrayList<Double>()
                val result = portfolio.minimize(ExecutionControl { ++polls > 100_000 }) {
                    offered += requireNotNull(it.result.objectiveValue)
                }
                assertTrue(polls < 100_000)
                if (withIncumbent) {
                    fixtures.first().assertIncumbent(assertIs<MinimizeResult.BestFound>(result).sample)
                    assertEquals(listOf(1.0), offered)
                } else {
                    assertIs<MinimizeResult.Unknown>(result)
                    assertTrue(offered.isEmpty())
                }
                fixtures.forEach { it.assertVisitedLeaves() }
            }
        }
    }

    @Test
    fun `an exact peer should prove optimum alongside an unresolved real arm`() {
        val pair = List(2) { UnresolvedRealLeafFixture(false) }.also { it.last().acceptProof = { _, _ -> true } }
        Portfolio.thompson(pair.mapIndexed { i, f -> f.worker("real#$i", i) }).use { p ->
            assertEquals(0.5, assertIs<MinimizeResult.Optimal>(p.minimize()).sample.reals.single())
            pair.forEach { it.assertVisitedLeaves() }
        }
    }

    @Test
    fun `verified real point should be retained as best found when optimality proof is declined`() {
        val pointOnly = UnresolvedRealLeafFixture(false).also {
            it.acceptProof = { _, certifier -> certifier == LpCertifier.EXACT_POINT }
        }
        Portfolio.thompson(listOf(pointOnly.worker("point", 0))).use { p ->
            var offers = 0
            assertEquals(0.5, assertIs<MinimizeResult.BestFound>(p.minimize { offers++ }).sample.reals.single())
            assertEquals(1, offers)
            pointOnly.assertVisitedLeaves()
        }
    }

    @Test
    fun `rejected candidate should fail fast and close prior sequential arms`() {
        val first = improvingSearch(10L)
        val second = improvingSearch(5L)
        val third = TrackingResumableSearch(MinimizeResult.Optimal(Sample(BooleanArray(0), longArrayOf(7)), 7.0))
        val seen = mutableListOf<Long>()
        val rejection = IllegalArgumentException("source witness violates row 'R'")
        val failing = Portfolio.thompson(
            listOf(
                trackingWorker("valid", 0, first),
                trackingWorker("rej", 1, second),
                trackingWorker("later", 2, third),
            ),
        )
        assertSame(rejection, assertFailsWith<IllegalArgumentException> {
            failing.minimize {
                val value = assertIs<MinimizeResult.WithSample>(it.result).sample.ints.single()
                if (value == 5L) throw rejection
                seen += value
            }
        })
        assertEquals(listOf(10L), seen)
        assertEquals(listOf(1, 1, 0), listOf(first.closes, second.closes, third.closes))
    }

    @Test
    fun `nonimproving candidates should not advance the sequential incumbent`() {
        val worseSeen = mutableListOf<Long>()
        val best = assertIs<MinimizeResult.BestFound>(
            Portfolio.thompson(
                listOf(trackingWorker("v", 0, improvingSearch(10L)), trackingWorker("w", 1, improvingSearch(11L))),
            ).minimize { worseSeen += assertIs<MinimizeResult.WithSample>(it.result).sample.ints.single() },
        )
        assertEquals(10L, best.sample.ints.single())
        assertEquals(listOf(10L), worseSeen)
    }

    @Test
    fun `unresolved leaf should not be shared as a conflict with a fresh arm`() {
        val fixture = UnresolvedRealLeafFixture(true)
        val problem = realProblem(
            Linear(longArrayOf(1L), intArrayOf(0), doubleArrayOf(2.0), intArrayOf(0), LinearOp.EQ, 3L),
            intDomains = arrayOf(IntDomain(0L, 2L)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.5),
        ).bake()
        val pool = SharedClausePool()
        var declined = false
        val donor = BacktrackSolver.withLp(
            problem,
            LpSolveContext(
                fixture.factory,
                object : LpCertificationPolicy {
                    override fun accepts(certifier: LpCertifier, successful: Boolean): Boolean {
                        declined = true
                        return false
                    }
                },
            ),
        )
        donor.resumable(
            fixture.objective,
            fixture.params.copy(
                valueSelector = IndomainMax, lubyRestartBase = 1L,
                clauseExchange = PoolClauseExchange(pool), objectiveBoundSupplier = { Double.POSITIVE_INFINITY },
            ),
        ).use { search ->
            assertEquals(
                TerminationReason.RepresentationDeclined,
                assertIs<MinimizeResult.Unknown>(search.runSlice(ExecutionControl.Never, 1000L, 256L) {}).reason,
            )
            assertTrue(search.isDone)
        }
        assertTrue(declined && pool.drainSince(0L).clauses.isEmpty())
        val worker = PortfolioWorker.of(
            "fresh", 0, BacktrackSolver.withLp(problem).session(),
            fixture.params.copy(clauseExchange = PoolClauseExchange(pool)),
            objective = fixture.objective,
            withBound = { p, bound -> p.copy(objectiveBoundSupplier = bound) },
        )
        val result = assertIs<MinimizeResult.Optimal>(Portfolio.thompson(listOf(worker)).use { it.minimize() })
        assertEquals(0.5, result.objectiveValue)
        assertEquals(2L, result.sample.ints.single())
    }

    @Test
    fun `refuted solve model should quarantine producer and accept honest sibling`() {
        val bogus = CountingResumableSolver(1, Sample(booleanArrayOf(false), LongArray(0)))
        val honest = CountingResumableSolver(3, Sample(booleanArrayOf(true), LongArray(0)))
        val solveFaults = ArrayList<ArmFault>()
        val sat = Portfolio.thompson(
            listOf(
                PortfolioWorker.of("bogus", 0, bogus.session(), BacktrackParams(randomSeed = 0L)),
                PortfolioWorker.of("honest", 1, honest.session(), BacktrackParams(randomSeed = 0L)),
            ),
            witnessCheck = { s, _ -> if (s.bools[0]) null else "x0 must be true" },
            onFault = { solveFaults += it },
        ).use { it.solve() }
        assertTrue(assertIs<SolveResult.Sat>(sat).assignment.bools[0])
        assertEquals(listOf("bogus"), solveFaults.map { it.workerLabel })
    }

    @Test
    fun `slow witness checks should throttle incumbent verification cadence`() {
        var slices = 0
        val clock = TestTimeSource()
        var checks = 0
        val throttled = Portfolio.thompson(
            listOf(
                trackingWorker("fast", 0, ScriptedSearch({ true }, perSlice = 200) { slices++ }),
                trackingWorker("idle", 1, ScriptedSearch({ false }) {}),
            ),
            witnessCheck = { _, _ ->
                checks++
                clock += 2.milliseconds
                null
            },
        ).apply { runTimeSource = clock }.use { it.minimize(ExecutionControl { slices >= 3 }) }
        assertTrue(checks < 20)
        assertEquals(1_000.0 - 200 * slices, assertIs<MinimizeResult.WithSample>(throttled).objectiveValue)
    }

    @Test
    fun `refuted incumbent should quarantine producer while honest siblings publish`() {
        val reported = ArrayList<Double>()
        val incFaults = ArrayList<ArmFault>()
        var polls = 0
        Portfolio.thompson(
            listOf(
                trackingWorker("liar", 0, ScriptedSearch({ true }, 10.0) {}),
                trackingWorker("honest", 1, ScriptedSearch({ true }, 1_000.0) {}),
            ),
            witnessCheck = { _, obj -> if (obj != null && obj < 100.0) "too good" else null },
            onFault = { incFaults += it },
        ).use {
            it.minimize(ExecutionControl { ++polls > 50 }) { reported += checkNotNull(it.result.objectiveValue) }
        }
        assertTrue(reported.isNotEmpty() && reported.all { it >= 100.0 })
        assertEquals(listOf("liar"), incFaults.map { it.workerLabel })
    }

    @Test
    fun `infeasibility claim after accepted incumbent should quarantine producer`() {
        val denierFaults = ArrayList<ArmFault>()
        var polls = 0
        val found = TrackingResumableSearch(
            null,
            MinimizeResult.BestFound(Sample(BooleanArray(0), LongArray(0)), 5.0, TerminationReason.BudgetExhausted),
        )
        val denierRes = Portfolio.thompson(
            listOf(
                trackingWorker("found", 0, found),
                trackingWorker("denier", 1, TrackingResumableSearch(MinimizeResult.Infeasible())),
            ),
            witnessCheck = { _, _ -> null },
            onFault = { denierFaults += it },
        ).use { it.minimize(ExecutionControl { ++polls > 10 }) }
        assertIs<MinimizeResult.WithSample>(denierRes)
        assertEquals(listOf("denier"), denierFaults.map { it.workerLabel })
    }

    @Test
    fun `accepted native terminal should stop schedule while rejected terminal quarantines producer`() {
        for (accepted in listOf(true, false)) {
            var siblingEntered = false
            var publications = 0
            val faults = mutableListOf<ArmFault>()
            val unknown = MinimizeResult.Unknown(TerminationReason.BudgetExhausted)
            val workers = listOf(
                trackingWorker(if (accepted) "complete" else "foreign", 0, TrackingResumableSearch(unknown)),
                trackingWorker("sibling", 1, TrackingResumableSearch(unknown, onRun = { siblingEntered = true })),
            )
            val verification: Verification<Unit, Unit> = if (accepted) {
                Verification.Accepted(Candidate(Unit, Unit))
            } else {
                Verification.Rejected("foreign source scope")
            }
            val checker = PortfolioTerminalCheck { worker, _ ->
                if (worker.armId == 0) PortfolioTerminalPublication(verification) { publications++ } else null
            }
            val result = Portfolio.thompson(workers, onFault = { faults += it }).use {
                it.minimize(ExecutionControl.Never, null, PortfolioIncumbents.floating(), checker)
            }
            assertIs<MinimizeResult.Unknown>(result)
            assertEquals(if (accepted) 1 else 0, publications)
            assertEquals(!accepted, siblingEntered)
            if (accepted) assertTrue(faults.isEmpty()) else assertEquals("foreign", faults.single().workerLabel)
        }
    }
}
