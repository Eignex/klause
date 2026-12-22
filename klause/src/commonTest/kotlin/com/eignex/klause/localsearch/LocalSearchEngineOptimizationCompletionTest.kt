package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.formats.mps.toProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.localsearch.acceptance.AcceptanceRule
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.localsearch.strategy.SourceDrivenStrategy
import com.eignex.klause.portfolio.LeafRealCompletion
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LocalSearchEngineOptimizationCompletionTest {
    @Test
    fun `numerical completion should improve the original mixed MPS objective`() {
        val text = """
            NAME FIXEDCOST
            ROWS
             N COST
             G COVER
            COLUMNS
             M0 'MARKER' 'INTORG'
             B COST 1 COVER 1
             M1 'MARKER' 'INTEND'
             X COST 10 COVER 1
            RHS
             RHS COVER 1
            BOUNDS
             BV BND B
             LO BND X 0
             UP BND X 1
            ENDATA
        """.trimIndent()
        for (overrides in listOf(SemanticOverrides(), SemanticOverrides(feasibilityTolerance = SourceTolerance()))) {
            val parsed = Mps.parse(text, overrides)
            val source = parsed.toProblem()
            val linear = assertNotNull(parsed.toLinearSourceProblem(overrides))
            val objective = checkNotNull(source.objective).toLinearObjective()
            val numerical = source.semantics.effective.feasibilityTolerance?.isExact == false
            fun sourceValues(sample: Sample): List<BigFraction> = source.columns.map {
                if (it.real) sample.exactReals?.get(it.id) ?: checkNotNull(BigFraction.ofDouble(sample.reals[it.id]))
                else BigFraction.ofLong(sample.ints[it.id])
            }
            val check: ((Sample) -> Boolean)? = if (numerical) {
                { sample -> linear.checkMpsWitness(sourceValues(sample)) != null }
            } else null
            val search = LocalSearchEngine(
                LocalSearchModel.of(source.model.bake()),
                greedyRepairOnRestart = false,
                completion = LeafRealCompletion(source.model, objective, check),
            )
            val coordinates = DoubleArray(source.model.numRealVars) { if (it == 0) 1.0 else 10.0 }
            val initial = Sample(BooleanArray(0), longArrayOf(0), coordinates)

            val result = search.improvements(
                objective,
                LocalSearchParams(maxInstructions = 5, randomSeed = 3, initialAssignment = initial),
                null,
            ).last()

            val best = assertIs<MinimizeResult.BestFound>(result)
            val checked = assertNotNull(linear.checkMpsWitness(sourceValues(best.sample)))
            assertEquals(BigFraction.ofLong(10),
                assertNotNull(linear.checkMpsWitness(listOf(BigFraction.ZERO, BigFraction.ONE))).objective)
            assertEquals(BigFraction.ONE, checked.objective)
            assertEquals(listOf(BigFraction.ONE, BigFraction.ZERO), checked.values)
        }
    }

    @Test
    fun `supplied residual incumbents should use charged completion before repair`() {
        val problem = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 1)),
            arrayOf<Factor>(
                Linear.exact(
                    intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                    listOf(BigFraction.ONE, BigFraction.ONE),
                    LinearOp.GE,
                    BigFraction.ONE,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val initial = Sample(BooleanArray(0), longArrayOf(0), doubleArrayOf(1.0 - 1e-12))
        val search = LocalSearchEngine(
            LocalSearchModel.open(problem),
            greedyRepairOnRestart = false,
            completion = { candidate, _ -> Completion.Witness(candidate, work = 4) },
        )

        val result = search.improvements(
            LinearObjective(intCoefficients = longArrayOf(1), realCoefficients = doubleArrayOf(10.0)),
            LocalSearchParams(randomSeed = 0L, maxInstructions = 4, initialAssignment = initial),
            null,
        ).last()

        val best = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(initial, best.sample)
        assertEquals(4.0, best.stats.ls.moves.sum)
        assertEquals(1.0, best.stats.ls.completions.sum)
    }

    @Test
    fun `supplied mixed starts should retain exact finite row checks`() {
        val problem = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 1)),
            arrayOf<Factor>(
                Linear.exact(
                    intArrayOf(Term.ofIntVar(0)),
                    listOf(BigFraction.ONE),
                    LinearOp.GE,
                    BigFraction.ONE,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val search = LocalSearchEngine(
            LocalSearchModel.open(problem),
            greedyRepairOnRestart = false,
            completion = { candidate, _ -> Completion.Witness(candidate.copy(reals = doubleArrayOf(0.0))) },
        )

        val first = search.improvements(
            LinearObjective(intCoefficients = longArrayOf(1), realCoefficients = doubleArrayOf(10.0)),
            LocalSearchParams(
                randomSeed = 0L,
                maxInstructions = 4,
                initialAssignment = Sample(BooleanArray(0), longArrayOf(0), doubleArrayOf(1.0)),
            ),
            null,
        ).filterIsInstance<MinimizeResult.BestFound>().first()

        assertEquals(1L, first.sample.intValue(0))
    }

    @Test
    fun `interrupted residual start completion should resume before repair`() {
        val problem = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 1)),
            arrayOf<Factor>(
                Linear.exact(
                    intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                    listOf(BigFraction.ONE, BigFraction.ONE),
                    LinearOp.GE,
                    BigFraction.ONE,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val initial = Sample(BooleanArray(0), longArrayOf(0), doubleArrayOf(1.0 - 1e-12))
        var expired = false
        var interrupted = false
        val search = LocalSearchEngine(
            LocalSearchModel.open(problem),
            greedyRepairOnRestart = false,
            completion = { candidate, _ ->
                if (!interrupted) {
                    interrupted = true
                    expired = true
                    Completion.Undecided(work = 1)
                } else {
                    Completion.Witness(candidate, work = 3)
                }
            },
        )
        val found = mutableListOf<Sample>()

        search.resumable(
            LinearObjective(intCoefficients = longArrayOf(1), realCoefficients = doubleArrayOf(10.0)),
            LocalSearchParams(randomSeed = 0L, maxInstructions = 4, initialAssignment = initial),
        ).use { handle ->
            assertNull(handle.runSlice(ExecutionControl { expired }, Long.MAX_VALUE, -1) { found += it.sample })
            assertTrue(found.isEmpty())
            expired = false

            val result = handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { found += it.sample }

            val best = assertIs<MinimizeResult.BestFound>(result)
            assertEquals(initial, best.sample)
            assertEquals(listOf(initial), found)
            assertEquals(4.0, best.stats.ls.moves.sum)
        }
    }

    @Test
    fun `worse restart states should retain ordinary completion admission`() {
        val problem = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 1)),
            arrayOf<Factor>(
                Linear(
                    intArrayOf(0),
                    doubleArrayOf(1.0),
                    intArrayOf(0),
                    doubleArrayOf(1.0),
                    LinearOp.GE,
                    1.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val initial = Sample(BooleanArray(0), longArrayOf(1), doubleArrayOf(0.0))
        var calls = 0
        var restarts = 0
        val restart = object : RestartPolicy {
            override fun shouldRestart(stepsSinceLastRestart: Int) = false
            override fun restart(state: LocalSearchState, bestSoFar: Sample?) {
                restarts++
                state.assignment.setInt(0, 0)
                state.assignment.setReal(0, 1.0)
                state.recompute()
            }
        }
        val search = LocalSearchEngine(
            LocalSearchModel.open(problem),
            greedyRepairOnRestart = false,
            restartPolicy = restart,
            strategy = SourceDrivenStrategy(
                sources = emptyList(),
                feasibleDescent = FeasibleDescent.SelfOwned,
                feasibleAcceptance = AcceptanceRule.GreedyDescent,
            ),
            completion = { candidate, _ ->
                calls++
                Completion.Witness(candidate)
            },
        )

        val result = search.improvements(
            LinearObjective(intCoefficients = longArrayOf(1), realCoefficients = doubleArrayOf(10.0)),
            LocalSearchParams(randomSeed = 0L, maxInstructions = 3, initialAssignment = initial),
            null,
        ).last()

        assertEquals(initial, assertIs<MinimizeResult.BestFound>(result).sample)
        assertTrue(restarts > 0)
        assertEquals(1, calls)
    }
}
