package com.eignex.klause.meta.coreguided

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.opb.Opb
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CoreGuidedSearchTest {
    private fun solveToOptimum(
        problem: BakedProblem,
        objective: LinearObjective,
        params: BacktrackParams = BacktrackParams(randomSeed = 0L),
    ): MinimizeResult.Optimal = assertIs<MinimizeResult.Optimal>(
        CoreGuidedSolver(problem, LpSolveContext.Production).minimize(objective, params),
    )

    @Test
    fun `caller pins should remain hard for either objective polarity`() {
        val problem = Problem(1, 0, emptyArray(), emptyArray()).bake()
        for (weight in listOf(-5L, 5L)) {
            for (pin in listOf(false, true)) {
                val objective = LinearObjective(longArrayOf(weight))
                val params = BacktrackParams(randomSeed = 0L, assumptions = Assumptions(bools = mapOf(0 to pin)))

                val optimal = solveToOptimum(problem, objective, params)

                assertEquals(pin, optimal.sample.boolValue(0))
                assertEquals(if (pin) weight else 0L, objective.evaluateLong(optimal.sample))
            }
        }
    }

    @Test
    fun `an objective known only by its score should be rejected`() {
        val solver = CoreGuidedSolver(repeatedQueryProblem(), LpSolveContext.Production)
        val score = Objective { 0.0 }
        val params = BacktrackParams(randomSeed = 0L)

        assertFailsWith<IllegalArgumentException> { solver.minimize(score, params) }
        assertFailsWith<IllegalArgumentException> { solver.session().resumable(score, params) }
    }

    @Test
    fun `propagated core premises should preserve the cheaper original violation`() {
        val problem = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(2, false), Lit.make(3, false))),
        ).bake()
        val objective = LinearObjective(longArrayOf(-1, -10, 0, -10), constant = 21)

        val optimal = solveToOptimum(problem, objective)

        assertEquals(1L, objective.evaluateLong(optimal.sample))
        assertFalse(optimal.sample.boolValue(0))
    }

    @Test
    fun `partially split threshold costs should preserve later violations`() {
        val literals = IntArray(5) { Lit.make(it, true) }
        val factors: List<Factor> = listOf(Cardinality(literals, min = 3, max = 5)) + List(5) {
            Clause(intArrayOf(Lit.make(it, false), Lit.make((it + 1) % 5, true), Lit.make(5, true)))
        }
        val problem = Problem(6, 0, emptyArray(), factors).bake()
        val objective = LinearObjective(longArrayOf(3, 3, 3, 3, 3, 1))

        val optimal = solveToOptimum(problem, objective)

        assertEquals(10L, objective.evaluateLong(optimal.sample))
        assertTrue(optimal.sample.boolValue(5))
    }

    @Test
    fun `weighted WCNF should preserve hard clauses and fixed cost`() {
        val doc = Dimacs.parseWcnf("p wcnf 2 4 20\n20 -1 -2 0\n5 1 0\n3 2 0\n2 0\n")
        val shape = com.eignex.klause.solver.source.SourceSetup.prepare(
            com.eignex.klause.solver.source.SourceSetupRequest(
                com.eignex.klause.solver.source.SourceAttachment(doc),
                com.eignex.klause.solver.plan.ExecutionOperation.OPTIMIZE,
                com.eignex.klause.solver.plan.FiniteEngine.BACKTRACK,
            ),
        ).finiteShape()
        val objective = requireNotNull(shape.linearObjective)

        val optimal = solveToOptimum(shape.problem.bake(), objective)

        assertTrue(optimal.sample.boolValue(0))
        assertFalse(optimal.sample.boolValue(1))
        assertEquals(5L, objective.evaluateLong(optimal.sample))
    }

    @Test
    fun `normalized OPB should preserve complemented objective constants`() {
        val doc = Opb.parse("min: +5 ~x1 +3 ~x2 ;\n+1 x1 +1 x2 <= 1 ;\n")
        val ready = assertIs<com.eignex.klause.solver.source.DeferredSourceOutcome.Ready>(
            doc.prepare(com.eignex.klause.config.KlauseConfig.current.problemSettings()),
        )
        val problem = assertIs<Problem>(ready.attachment.originalSource)
        val objective = requireNotNull(ready.objective)

        val optimal = solveToOptimum(problem.bake(), objective)

        assertTrue(optimal.sample.boolValue(0))
        assertFalse(optimal.sample.boolValue(1))
        assertEquals(3L, objective.evaluateLong(optimal.sample))
    }

    @Test
    fun `wide objective equality should retain exact weights`() {
        val problem = boolProblem(
            2,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
        ).bake()
        val objective = LinearObjective(longArrayOf(Long.MAX_VALUE, Long.MAX_VALUE))
        val search = CoreGuidedSearch(problem, objective, BacktrackParams(randomSeed = 0L), LpSolveContext.Production)

        val result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {}

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals("18446744073709551614", objective.evaluateExact(optimal.sample).num.toString())
        assertEquals(objective.evaluateExact(optimal.sample), search.lowerBound)
    }

    @Test
    fun `hard infeasibility should not be relaxed as an objective core`() {
        val problem = boolProblem(
            1,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(0, false))),
        ).bake()

        val result = CoreGuidedSolver(problem, LpSolveContext.Production)
            .minimize(LinearObjective(longArrayOf(5)), BacktrackParams(randomSeed = 0L))

        assertIs<MinimizeResult.Infeasible>(result)
    }

    // Collects every published lower bound in `floors`.
    private fun recordingSearch(problem: BakedProblem, objective: LinearObjective, floors: MutableList<Double>) =
        CoreGuidedSearch(
            problem,
            objective,
            BacktrackParams(randomSeed = 0L, objectiveLowerBoundSink = { floors += it }),
            LpSolveContext.Production,
        )

    @Test
    fun `integer costs should charge overlapping pair cores once to the attained floor`() {
        val floors = mutableListOf<Double>()
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))
        val search = recordingSearch(pairCover().bake(), objective, floors)

        val result = assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {})

        assertEquals(listOf(3.0, 6.0), floors)
        assertEquals(6L, objective.evaluateLong(result.sample))
        assertEquals(objective.evaluateExact(result.sample), search.lowerBound)
    }

    @Test
    fun `negative integer costs should charge signed value gaps from the root maximum`() {
        val problem = intProblem(
            Linear(longArrayOf(1, 6), intArrayOf(0, 1), LinearOp.LE, 9),
            intDomainFromSurvivors(longArrayOf(0, 3, 8)), IntDomain(0, 1),
        ).bake()
        val floors = mutableListOf<Double>()
        val objective = LinearObjective(intCoefficients = longArrayOf(-2, -7), constant = 4)
        val search = recordingSearch(problem, objective, floors)

        val result = assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {})

        assertEquals(listOf(-12.0), floors)
        assertEquals(8L, result.sample.intValue(0))
        assertEquals(-12L, objective.evaluateLong(result.sample))
        assertEquals(objective.evaluateExact(result.sample), search.lowerBound)
    }

    @Test
    fun `caller integer pins should scope the integer cost optimum`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))
        val params = BacktrackParams(randomSeed = 0L, assumptions = Assumptions(ints = mapOf(0 to 8L)))
        val search = CoreGuidedSearch(pairCover().bake(), objective, params, LpSolveContext.Production)

        val result = assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {})

        assertEquals(8L, result.sample.intValue(0))
        assertEquals(11L, objective.evaluateLong(result.sample))
        assertEquals(objective.evaluateExact(result.sample), search.lowerBound)
    }

    @Test
    fun `infeasibility found by search should not end as an integer cost bound`() {
        val problem = intProblem(
            Array(3) { intDomainFromSurvivors(longArrayOf(0, 3)) },
            Linear(longArrayOf(1, -1), intArrayOf(0, 1), LinearOp.NE, 0),
            Linear(longArrayOf(1, -1), intArrayOf(0, 2), LinearOp.NE, 0),
            Linear(longArrayOf(1, -1), intArrayOf(1, 2), LinearOp.NE, 0),
        ).bake()

        val result = CoreGuidedSolver(problem, LpSolveContext.Production).minimize(
            LinearObjective(intCoefficients = longArrayOf(1, 1, 1)),
            BacktrackParams(randomSeed = 0L),
        )

        assertIs<MinimizeResult.Infeasible>(result)
    }

    @Test
    fun `integer costs should be admitted only on exact models and stay out of curated eligibility`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))
        val approximate = pairCover().withSourceSemantics(
            SourceSemantics(
                SourceFormat.IR,
                feasibilityTolerance = SourceTolerance(absolute = SemanticRational.ofLong(1)),
            ).resolve(),
        )

        assertTrue(CoreGuidedSearch.admits(pairCover().bake(), objective))
        assertFalse(CoreGuidedSearch.eligible(pairCover().bake(), objective))
        assertFalse(CoreGuidedSearch.admits(approximate.bake(), objective))
    }

    @Test
    fun `scalar proofs should count integer cost magnitude`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(-3, 2)), emptyList()).bake()

        assertTrue(CoreGuidedSearch.scalarProofs(problem, LinearObjective(intCoefficients = longArrayOf(1L shl 51))))
        assertFalse(CoreGuidedSearch.scalarProofs(problem, LinearObjective(intCoefficients = longArrayOf(1L shl 52))))
    }

    @Test
    fun `scalar proofs should count Boolean cost magnitude without overflow`() {
        val problem = Problem(1, 0, emptyArray(), emptyArray()).bake()
        val limit = 1L shl 53

        assertTrue(CoreGuidedSearch.scalarProofs(problem, LinearObjective(longArrayOf(-limit))))
        assertFalse(CoreGuidedSearch.scalarProofs(problem, LinearObjective(longArrayOf(-limit), constant = 1)))
        assertFalse(CoreGuidedSearch.scalarProofs(problem, LinearObjective(longArrayOf(Long.MIN_VALUE))))
    }

    @Test
    fun `core search should still find a strictly better optimum below an external objective bound`() {
        val source = Problem(3, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        )).bake()
        val objective = LinearObjective(longArrayOf(1, 1, 1))
        val search = CoreGuidedSearch(
            source,
            objective,
            BacktrackParams(randomSeed = 0L, objectiveBoundSupplier = { 3.0 }),
            LpSolveContext.Production,
        )

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(2L, objective.evaluateLong(optimal.sample))
    }

    @Test
    fun `soft literal hardening proves optimality on hardened unsat rather than infeasibility`() {
        val clauses = arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        )
        val problem = Problem(3, 0, emptyArray(), clauses).bake()
        val objective = LinearObjective(longArrayOf(10, 3, 2))
        val search = CoreGuidedSearch(problem, objective, BacktrackParams(randomSeed = 0L), LpSolveContext.Production)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(5L, objective.evaluateLong(optimal.sample))
        assertEquals("5", optimal.stats.coreGuided.lowerBound.toString())
        assertFalse(optimal.sample.boolValue(0))
        assertTrue(optimal.sample.boolValue(1) && optimal.sample.boolValue(2))
    }

    @Test
    fun `geometric stratification steps across dense distinct weights to exact optimum`() {
        val clauses = Array<Factor>(10) { i ->
            Clause(intArrayOf(Lit.make(2 * i, true), Lit.make(2 * i + 1, true)))
        }
        val weights = LongArray(20) { (it + 1).toLong() }
        val problem = Problem(20, 0, emptyArray(), clauses).bake()
        val objective = LinearObjective(weights)
        val search = CoreGuidedSearch(problem, objective, BacktrackParams(randomSeed = 0L), LpSolveContext.Production)

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        val expected = (0 until 10).sumOf { (2 * it + 1).toLong() }
        assertEquals(expected, objective.evaluateLong(optimal.sample))
        assertEquals(expected.toString(), optimal.stats.coreGuided.lowerBound.toString())
    }

    private fun pairCover(numBoolVars: Int = 0, channels: List<Factor> = emptyList()) = intProblem(
        arrayOf(
            intDomainFromSurvivors(longArrayOf(0, 3, 8)),
            intDomainFromSurvivors(longArrayOf(0, 3, 10)),
            intDomainFromSurvivors(longArrayOf(0, 3, 11)),
        ),
        Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 3),
        Linear(longArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 3),
        Linear(longArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 3),
        *channels.toTypedArray(),
        numBoolVars = numBoolVars,
    )
}
