package com.eignex.klause.backtrack

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.brute.BruteForceParams
import com.eignex.klause.brute.BruteForceSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.objective.BoundedObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveBox
import com.eignex.klause.solver.objective.ObjectiveSupport
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.objective.ScopedObjective
import com.eignex.klause.solver.objective.SelectiveObjective
import com.eignex.klause.solver.objective.WideScore
import com.eignex.klause.solver.objective.ceilingDouble
import com.eignex.klause.solver.objective.numericalSemantics
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ResumableScoredMinimizeTest : RuntimeInitializedTest() {
    private val inOrder = BacktrackParams(randomSeed = 1L, variableSelector = InputOrder, valueSelector = IndomainMin)

    // x + y <= 5 leaves (2, 3) and (3, 2) as the two assignments whose product is 6.
    private val grid = Problem(0, 2, Array(2) { IntDomain(0, 3) }, arrayOf(
        Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5),
    )).bake()

    // x in 0..3 with a real r in 0..10 and x + r <= 5.
    private val mixed = Problem(
        numBoolVars = 0,
        numIntVars = 1,
        intDomains = arrayOf(IntDomain(0, 3)),
        factors = arrayOf(
            Linear(longArrayOf(1L), intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), LinearOp.LE, 5L),
        ),
        numRealVars = 1,
        realLower = doubleArrayOf(0.0),
        realUpper = doubleArrayOf(10.0),
    ).bake()

    @Test
    fun `a product score should be proved optimal at the brute force optimum`() {
        val objective = Objective(::productScore)

        val result = BacktrackSolver(grid).minimize(objective, BacktrackParams(randomSeed = 1L))

        val reference = assertIs<MinimizeResult.Optimal>(BruteForceSolver(grid).minimize(objective, BruteForceParams()))
        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(reference.objective, optimal.objective)
        assertEquals(reference.sample.ints.toList(), optimal.sample.ints.toList())
    }

    @Test
    fun `a bounded score should prove the optimum without scoring every assignment`() {
        var scored = 0
        val objective = object : BoundedObjective {
            override fun evaluate(sample: Sample): Double = productScore(sample).also { scored++ }

            override fun lowerBound(box: ObjectiveBox): Double {
                val low = box.intLowerBound(0) * box.intLowerBound(1)
                val high = box.intUpperBound(0) * box.intUpperBound(1)
                val miss = if (high < 6) 6 - high else maxOf(low - 6, 0L)
                return (miss * miss + box.intLowerBound(0)).toDouble()
            }
        }

        val result = BacktrackSolver(grid).minimize(objective, inOrder)

        assertEquals(2.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertTrue(scored < BacktrackSolver(grid).enumerate(inOrder).count())
    }

    @Test
    fun `a scoped score should value one assignment per distinct support`() {
        var scored = 0
        val objective = object : ScopedObjective {
            override val support = ObjectiveSupport(ints = intArrayOf(0))
            override fun evaluate(sample: Sample): Double = distanceFromTwo(sample).also { scored++ }
        }

        val result = BacktrackSolver(grid).minimize(objective, inOrder)

        assertEquals(0.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertTrue(scored <= 4)
    }

    @Test
    fun `an admitted assignment should stay reachable after its equal score was rejected`() {
        val objective = object : ScopedObjective, SelectiveObjective {
            override val support = ObjectiveSupport(ints = intArrayOf(0))
            override fun evaluate(sample: Sample): Double = distanceFromTwo(sample)
            override fun admits(sample: Sample): Boolean = sample.ints.toList() != listOf(2L, 0L)
        }

        val result = BacktrackSolver(grid).minimize(objective, inOrder)

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(0.0, optimal.objective)
        assertTrue(optimal.sample.intValue(1) != 0L)
    }

    @Test
    fun `a model whose feasible points are all rejected should not be refuted`() {
        val objective = object : SelectiveObjective {
            override fun evaluate(sample: Sample): Double = productScore(sample)
            override fun admits(sample: Sample): Boolean = false
        }

        val result = BacktrackSolver(grid).minimize(objective, inOrder)

        assertEquals(TerminationReason.SolutionsRejected, assertIs<MinimizeResult.Unknown>(result).reason)
    }

    @Test
    fun `a model without feasible points should be refuted`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) }, arrayOf(
            Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.EQ, 5),
        )).bake()

        val result = BacktrackSolver(problem).minimize(Objective(::productScore), inOrder)

        assertIs<MinimizeResult.Infeasible>(result)
    }

    @Test
    fun `a score that reads a real variable should keep its best completion unproved`() {
        val objective = Objective { it.intValue(0) - it.reals[0] }

        val result = BacktrackSolver(mixed).minimize(objective, inOrder)

        val sample = assertIs<MinimizeResult.BestFound>(result).sample
        assertTrue(sample.reals[0] in 0.0..10.0 && sample.intValue(0) + sample.reals[0] <= 5.0 + 1e-9)
    }

    @Test
    fun `a score scoped to discrete variables should be proved optimal beside a real variable`() {
        val objective = object : ScopedObjective {
            override val support = ObjectiveSupport(ints = intArrayOf(0))
            override fun evaluate(sample: Sample): Double = distanceFromTwo(sample)
        }

        val result = BacktrackSolver(mixed).minimize(objective, inOrder)

        assertEquals(0.0, assertIs<MinimizeResult.Optimal>(result).objective)
    }

    @Test
    fun `a rejected real completion should leave the optimum unproved`() {
        val objective = object : ScopedObjective, SelectiveObjective {
            override val support = ObjectiveSupport(ints = intArrayOf(0))
            override fun evaluate(sample: Sample): Double = distanceFromTwo(sample)
            override fun admits(sample: Sample): Boolean = sample.intValue(0) != 2L
        }

        val result = BacktrackSolver(mixed).minimize(objective, inOrder)

        assertEquals(1.0, assertIs<MinimizeResult.BestFound>(result).objective)
    }

    @Test
    fun `a bound within the optimality gap should end the search with that bound`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray()).bake()
        val gap = OptimalityGap(OptimalityTolerance(SemanticRational.of(bigIntOf(5))))

        val result = BacktrackSolver(problem).minimize(FirstVariable,
            inOrder.copy(valueSelector = IndomainMax, optimalityGap = gap))

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(3.0, optimal.objective)
        assertEquals(0.0, optimal.gapBound)
    }

    @Test
    fun `exact scores that tie in binary64 should be proved to the strictly best point`() {
        val objective = WideScore { productScore(it).toLong() }

        val result = BacktrackSolver(grid).minimize(objective, inOrder)

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(listOf(2L, 3L), optimal.sample.ints.toList())
        assertEquals(objective.exact(2L), optimal.exactObjective)
    }

    @Test
    fun `an exact bound should prove the optimum of a domain the decision limit cannot cover`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 1_000_000)), emptyArray()).bake()
        val objective = object : WideScore() {
            override fun exactLowerBound(box: ObjectiveBox): BigFraction = exact(box.intLowerBound(0))
        }

        val result = BacktrackSolver(problem).minimize(objective, inOrder.copy(maxDecisions = 100))

        assertEquals(objective.exact(0L), assertIs<MinimizeResult.Optimal>(result).exactObjective)
    }

    @Test
    fun `a binary64 bound should not prune a better exact score`() {
        val objective = object : WideScore(), BoundedObjective {
            override fun lowerBound(box: ObjectiveBox): Double = exact(0L).toDouble()
        }

        val result = BacktrackSolver(grid).minimize(objective, inOrder.copy(valueSelector = IndomainMax))

        assertEquals(objective.exact(0L), assertIs<MinimizeResult.Optimal>(result).exactObjective)
    }

    @Test
    fun `an exact bound within the optimality gap should be reported beside a tied objective`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray()).bake()
        val gap = OptimalityGap(OptimalityTolerance(SemanticRational.of(bigIntOf(5))))
        val objective = object : WideScore() {
            override fun exactLowerBound(box: ObjectiveBox): BigFraction = exact(box.intLowerBound(0))
        }

        val result = BacktrackSolver(problem).minimize(objective,
            inOrder.copy(valueSelector = IndomainMax, optimalityGap = gap))

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(objective.exact(3L), optimal.exactObjective)
        assertEquals(objective.exact(0L).toDouble(), optimal.gapBound)
    }

    @Test
    fun `a gap bound past the finite doubles should stay below the exact objective`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray()).bake()
        val gap = OptimalityGap(OptimalityTolerance(SemanticRational.of(bigIntOf(5))))
        val objective = object : WideScore(base = BIG_ONE shl 2_000) {
            override fun exactLowerBound(box: ObjectiveBox): BigFraction = exact(box.intLowerBound(0))
        }

        val result = BacktrackSolver(problem).minimize(objective,
            inOrder.copy(valueSelector = IndomainMax, optimalityGap = gap))

        assertEquals(Double.MAX_VALUE, assertIs<MinimizeResult.Optimal>(result).gapBound)
    }

    @Test
    fun `a shared exact incumbent should leave no point that only beats its rounded cutoff`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(1, 3)), emptyArray()).bake()
        val objective = WideScore()
        val shared = VerifiedIncumbent(Sample(BooleanArray(0), longArrayOf(1)), objective.exact(1L), version = 1L)

        val result = BacktrackSolver(problem).minimize(objective, inOrder.copy(
            objectiveBoundSupplier = { objective.exact(1L).ceilingDouble() },
            sharedIncumbents = IncumbentSource { shared },
        ))

        assertEquals(TerminationReason.SearchExhausted, assertIs<MinimizeResult.Unknown>(result).reason)
    }

    @Test
    fun `a model with a feasibility tolerance should be minimized by its binary64 score`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray(), semantics = numericalSemantics).bake()
        val objective = object : WideScore() {
            override fun evaluate(sample: Sample): Double = -sample.intValue(0).toDouble()
        }

        val result = BacktrackSolver(problem).minimize(objective, inOrder)

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(-3.0, optimal.objective)
        assertNull(optimal.exactObjective)
    }

    @Test
    fun `exhaustion under an external cutoff should not claim an absolute verdict`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(2, 3)), emptyArray()).bake()

        for ((cutoff, best) in listOf(2.0 to null, 3.0 to 2.0)) {
            val result = BacktrackSolver(problem).minimize(FirstVariable,
                inOrder.copy(objectiveBoundSupplier = { cutoff }))

            val reason = if (result is MinimizeResult.BestFound) result.reason
            else assertIs<MinimizeResult.Unknown>(result).reason
            assertEquals(TerminationReason.SearchExhausted, reason)
            assertEquals(best, result.objectiveValue)
        }
    }

    @Test
    fun `an exhausted decision budget should report the best assignment as unproved`() {
        val result = BacktrackSolver(grid).minimize(Objective(::productScore), inOrder.copy(maxDecisions = 4))

        assertEquals(TerminationReason.BudgetExhausted, assertIs<MinimizeResult.BestFound>(result).reason)
    }

    @Test
    fun `single node slices should reach the optimum of an unsliced search`() {
        val incumbents = ArrayList<Double>()
        var result: MinimizeResult? = null

        BacktrackSolver(grid).resumable(Objective(::productScore), inOrder).use { search ->
            var slices = 0
            while (result == null && slices++ < 1_000) {
                result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L) { incumbents += it.objective }
            }
        }

        assertEquals(2.0, assertIs<MinimizeResult.Optimal>(assertNotNull(result)).objective)
        assertEquals(incumbents.sortedDescending().distinct(), incumbents)
        assertEquals(2.0, incumbents.last())
    }

    @Test
    fun `peers should receive no clause that rests on the incumbent`() {
        val exported = ArrayList<SharedClause>()
        val exchange = object : ClauseExchange {
            override fun onRestart(session: PropagationSession) = Unit
            override fun onSearchClose(session: PropagationSession) {
                exported += session.exportGlueClauses(Int.MAX_VALUE, Int.MAX_VALUE)
            }
        }

        BacktrackSolver(grid).minimize(Objective(::productScore), inOrder.copy(clauseExchange = exchange))

        assertEquals(emptyList(), exported)
    }

    @Test
    fun `a linear objective should be proved over the real columns a score leaves open`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(-1L), realCoefficients = doubleArrayOf(-1.0))

        val result = BacktrackSolver(mixed).minimize(objective, inOrder)

        assertEquals(-5.0, assertIs<MinimizeResult.Optimal>(result).objective)
    }
}

private object FirstVariable : BoundedObjective {
    override fun evaluate(sample: Sample): Double = sample.intValue(0).toDouble()
    override fun lowerBound(box: ObjectiveBox): Double = box.intLowerBound(0).toDouble()
}

// Minimized at (2, 3) with score 2; the runner-up is (3, 2) with score 3.
private fun productScore(sample: Sample): Double {
    val miss = sample.intValue(0) * sample.intValue(1) - 6
    return (miss * miss + sample.intValue(0)).toDouble()
}

private fun distanceFromTwo(sample: Sample): Double {
    val distance = sample.intValue(0) - 2
    return (distance * distance).toDouble()
}
