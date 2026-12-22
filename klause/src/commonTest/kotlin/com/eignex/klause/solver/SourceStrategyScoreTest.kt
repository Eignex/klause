package com.eignex.klause.solver

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.brute.BruteForceParams
import com.eignex.klause.brute.BruteForceSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.eq
import com.eignex.klause.solver.objective.ExactObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.SelectiveObjective
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame

class SourceStrategyScoreTest {
    // x + y = 3 eliminates a column, and each comparison is stated by an indicator that may stay false while it holds.
    private val source = Problem(2, 3, Array(3) { IntDomain(0, 3) }, arrayOf(
        Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 3L),
        Linear.implied(Lit.make(0, true), longArrayOf(1), intArrayOf(1), LinearOp.LE, 2L),
        Linear.implied(Lit.make(1, true), longArrayOf(1), intArrayOf(2), LinearOp.GE, 1L),
        Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
    ))

    // Least where the first indicator is false although its comparison holds.
    private val target = Objective { sample ->
        val x = sample.intValue(0) - 2.0
        val z = sample.intValue(2) - 1.0
        x * x + z * z + if (sample.boolValue(0)) 0.5 else 0.0
    }

    @Test
    fun `every complete engine should prove the source optimum of a caller score`() {
        val reference = assertIs<MinimizeResult.Optimal>(
            BruteForceSolver(source.bake()).minimize(target, BruteForceParams()),
        )

        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.BACKTRACK, FiniteEngine.MIXED)) {
            val optimal = assertIs<MinimizeResult.Optimal>(
                BacktrackSolver.source(source).optimize(target, engine), "$engine",
            )

            assertEquals(reference.objective, optimal.objective, "$engine")
            assertEquals(reference.sample.ints.toList(), optimal.sample.ints.toList(), "$engine")
            assertEquals(reference.sample.bools.toList(), optimal.sample.bools.toList(), "$engine")
        }
    }

    @Test
    fun `a score should reach a point every constraint pulls away from`() {
        val capped = Problem(0, 2, Array(2) { IntDomain(0, 3) }, arrayOf(
            Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 4L),
        ))

        val result = BacktrackSolver.source(capped).optimize(
            Objective { -2.0 * it.intValue(0) - it.intValue(1) }, FiniteEngine.FIXED,
        )

        assertEquals(listOf(3L, 1L), assertIs<MinimizeResult.Optimal>(result).sample.ints.toList())
    }

    @Test
    fun `local search should report its best point with the score it was given`() {
        val best = assertIs<MinimizeResult.WithSample>(
            LocalSearchSolver.source(source).optimize(target, nodeBudget = NodeBudget(200)),
        )

        assertEquals(target.evaluate(best.sample), best.objective)
        assertEquals(3L, best.sample.intValue(0) + best.sample.intValue(1))
    }

    @Test
    fun `complete search should score each source solution once`() {
        val seen = ArrayList<List<Any>>()

        BacktrackSolver.source(source).optimize(Objective { sample ->
            seen += sample.ints.toList() + sample.bools.toList()
            0.0
        }, FiniteEngine.FIXED)

        assertEquals(sourceSolutions(source).toSet(), seen.toSet())
        assertEquals(seen.distinct().size, seen.size)
    }

    @Test
    fun `an exact score should separate source solutions its rounded score ties`() {
        val tied = object : ExactObjective {
            override fun evaluate(sample: Sample): Double = 0.0
            override fun evaluateExact(sample: Sample): BigFraction =
                BigFraction.ofLong((1L shl 60) - sample.intValue(0))
        }

        val result = BacktrackSolver.source(source).optimize(tied, FiniteEngine.MIXED)

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(3L, optimal.sample.intValue(0))
        assertEquals(BigFraction.ofLong((1L shl 60) - 3L), optimal.exactObjective)
    }

    @Test
    fun `an objective that refuses every point should not refute the source`() {
        val refusing = object : SelectiveObjective {
            override fun evaluate(sample: Sample): Double = 0.0
            override fun admits(sample: Sample): Boolean = false
        }

        val result = BacktrackSolver.source(source).optimize(refusing)

        assertEquals(TerminationReason.SolutionsRejected, assertIs<MinimizeResult.Unknown>(result).reason)
    }

    @Test
    fun `an infeasible source should be refuted`() {
        val infeasible = Problem(0, 2, Array(2) { IntDomain(0, 3) }, arrayOf(
            Linear(longArrayOf(2, 2), intArrayOf(0, 1), LinearOp.EQ, 5L),
        ))

        assertIs<MinimizeResult.Infeasible>(BacktrackSolver.source(infeasible).optimize(target))
    }

    @Test
    fun `an unbounded integer should leave a caller score unsupported`() {
        val open = Problem(
            numBoolVars = 0, numIntVars = 1, intDomains = arrayOf(IntDomain(0, 3)), factors = emptyArray(),
            openIntHi = booleanArrayOf(true),
        )

        val result = BacktrackSolver.source(open).optimize(Objective { it.intValue(0).toDouble() })

        assertEquals(TerminationReason.Unsupported, assertIs<MinimizeResult.Unknown>(result).reason)
    }

    @Test
    fun `an incumbent should survive the stop that ends its search`() {
        var stopped = false
        val first = Objective { sample ->
            stopped = true
            target.evaluate(sample)
        }

        val result = BacktrackSolver.source(source).optimize(
            first, FiniteEngine.FIXED, cancellation = ExecutionControl { stopped },
        )

        val best = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(TerminationReason.Cancelled, best.reason)
        assertEquals(target.evaluate(best.sample), best.objective)
    }

    private fun sourceSolutions(problem: Problem): List<List<Any>> = BacktrackSolver(problem.bake())
        .enumerate(BacktrackParams(randomSeed = 0L)).map { it.ints.toList() + it.bools.toList() }.toList()

    @Test
    fun `a schema score should decode the samples it is given`() {
        val schema = object : VariableSchema() {
            val x by floatVar(-2.0, 2.0)
            val fixed by constraint { x eq 1.0 }
        }
        val strategy = BacktrackSolver.source(schema)
        val compiled = assertNotNull(strategy.compiledSchema)

        val result = strategy.optimize(Objective { compiled.decode(schema.x, it) }, FiniteEngine.MIXED,
            nodeBudget = NodeBudget(100))

        val best = assertIs<MinimizeResult.WithSample>(result)
        assertEquals(1.0, best.objective)
        assertSame(strategy.source, best.sample.coordinateFrame)
    }

    @Test
    fun `a linear objective known only by its interface should be refused`() {
        val linear: Objective = LinearObjective(intCoefficients = longArrayOf(1, 0, 0))

        assertFailsWith<IllegalArgumentException> { BacktrackSolver.source(source).optimize(linear) }
    }
}
