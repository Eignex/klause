package com.eignex.klause.presolve.structural

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.linearRows
import com.eignex.klause.lp.ExactWitness
import com.eignex.klause.lp.exactComparison
import com.eignex.klause.model.PbOp
import com.eignex.klause.presolve.MatrixParallelRows
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.presolve.boolPoint
import com.eignex.klause.presolve.countFeasible
import com.eignex.klause.presolve.isFeasible
import com.eignex.klause.presolve.pos
import com.eignex.klause.propagation.bake
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class RedundantConstraintsTest {
    private class SubsumeOutcome(
        val matrix: PresolveMatrix,
        val changed: Boolean,
        val infeasible: Boolean,
    ) {
        val isEmpty: Boolean get() = !changed && !infeasible
        fun materialize(): Problem = assertNotNull(PresolveMatrixCodec.materialize(matrix))
    }

    private fun runSubsume(
        problem: Problem,
        finite: Boolean = false,
        control: ExecutionControl = ExecutionControl.Never,
    ): SubsumeOutcome {
        val matrix = assertNotNull(
            if (finite) {
                PresolveMatrixCodec.loadFinite(problem.bake(), foldSingleVar = false)
            } else {
                PresolveMatrixCodec.load(problem, foldSingleVar = false)
            },
        )
        val p12 = MatrixParallelRows().reconcile(matrix, control)
        if (p12.infeasible) return SubsumeOutcome(matrix, changed = true, infeasible = true)
        if (p12.interrupted) return SubsumeOutcome(matrix, changed = p12.changed, infeasible = false)
        val p35 = RedundantConstraints.applyPhases3To5OnMatrix(
            matrix, SubsetDomination(), matrix.newCursor(), matrix.newCursor(), control,
        )
        return SubsumeOutcome(matrix, changed = p12.changed || p35.changed, infeasible = matrix.infeasible)
    }

    private fun checkPreserved(name: String, problem: Problem, expectDrop: Boolean): Problem {
        val res = runSubsume(problem, finite = true)
        val out = res.materialize()
        assertEquals(countFeasible(problem), countFeasible(out), "$name: feasible set changed")
        if (expectDrop) {
            assertTrue(out.factors.size < problem.factors.size, "$name: expected a constraint to be dropped")
        } else {
            assertTrue(res.isEmpty, "$name: expected no change")
        }
        return out
    }

    @Test
    fun `duplicate clauses should preserve every assignment in source and finite presolve`() {
        for (shared in listOf(true, false)) {
            val clause = Clause(intArrayOf(pos(0), pos(1)))
            val duplicate = if (shared) clause else Clause(intArrayOf(pos(0), pos(1)))
            val problem = Problem(2, 0, emptyArray(), listOf(clause, duplicate))
            val config = PresolveConfig.parse("off,+subsume")

            val source = Presolver.runSource(problem, config).problem
            val finite = Presolver.run(problem.bake(), config).problem

            for (reduced in listOf(source, finite)) {
                for (mask in 0..3) {
                    val bools = boolPoint(mask, 2)
                    assertEquals(mask != 0, isFeasible(reduced, longArrayOf(), bools), "shared=$shared mask=$mask")
                    assertEquals(isFeasible(problem, longArrayOf(), bools), isFeasible(reduced, longArrayOf(), bools))
                }
                assertEquals(1, reduced.factors.size)
            }
        }
    }

    @Test
    fun `mixed duplicate rows should preserve every assignment across incremental matrix updates`() {
        for (shared in listOf(true, false)) {
            val clause = Clause(intArrayOf(pos(0), pos(1)))
            val loose = le(2, 0, 1, 1, 1)
            val tight = le(1, 0, 1, 1, 1)
            val original = Problem(2, 2, dom(2, 2), listOf(
                clause, loose,
                if (shared) clause else Clause(intArrayOf(pos(0), pos(1))),
                if (shared) loose else le(2, 0, 1, 1, 1),
                tight,
            ))
            val matrix = assertNotNull(PresolveMatrixCodec.load(original, foldSingleVar = false))
            val parallel = MatrixParallelRows()

            val r1 = parallel.reconcile(matrix)
            assertTrue(r1.changed)
            assertFalse(r1.infeasible)
            val mat1 = assertNotNull(PresolveMatrixCodec.materialize(matrix))
            assertEquals(2, mat1.factors.size)
            for (mask in 0 until 4) {
                for (x in 0..2L) {
                    for (y in 0..2L) {
                        assertEquals(
                            isFeasible(original, longArrayOf(x, y), boolPoint(mask, 2)),
                            isFeasible(mat1, longArrayOf(x, y), boolPoint(mask, 2)),
                        )
                    }
                }
            }

            // Adding a duplicate loose row later drops only the newly added slot on incremental re-run.
            val newSlot = matrix.addRow(PresolveMatrixCodec.rowFromLinear(loose), foldSingleVar = false)
            val r2 = parallel.reconcile(matrix)
            assertTrue(r2.changed)
            assertFalse(matrix.isLive(newSlot))
        }
    }

    @Test
    fun `an interrupted duplicate rebuild should recover its occurrence index`() {
        val clause = Clause(intArrayOf(pos(0), pos(1)))
        val problem = Problem(2, 0, emptyArray(), listOf(clause, clause))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val parallel = MatrixParallelRows()

        val stopped = parallel.reconcile(matrix, ExecutionControl { true })
        assertTrue(stopped.interrupted)
        assertEquals(2, matrix.liveSlotCount)

        val recovered = parallel.reconcile(matrix)
        assertTrue(recovered.changed)
        assertFalse(recovered.interrupted)
        assertEquals(1, matrix.liveSlotCount)
    }

    @Test
    fun `an unchanged matrix parallel index should charge minimal work on repeat calls`() {
        val clause = Clause(intArrayOf(pos(0), pos(1)))
        val problem = Problem(2, 0, emptyArray(), listOf(clause, clause))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val parallel = MatrixParallelRows()
        val budget = PresolveBudget(Long.MAX_VALUE)
        val token = budget.orSpent(ExecutionControl.Never)

        val r1 = parallel.reconcile(matrix, token)
        assertTrue(r1.changed)
        val firstWork = budget.spent()
        assertTrue(firstWork > 0L)

        val r2 = parallel.reconcile(matrix, token)
        assertFalse(r2.changed)
        assertTrue(budget.spent() - firstWork <= 2L)
    }

    @Test
    fun `an upper and lower bound that meet should fuse into an equality`() {
        val p = intProblem(
            Array(3) { IntDomain(0, 10) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5),
        )
        val out = runSubsume(p, finite = true).materialize()
        val eqs = out.factors.filterIsInstance<Linear>().filter { it.op == LinearOp.EQ }
        assertEquals(1, eqs.size)
        assertEquals(5L, checkNotNull(eqs.single().integerConstants).bound)
        assertEquals(setOf(0, 1), eqs.single().vars.toSet())
        assertTrue(out.factors.none { it is Linear && it.op == LinearOp.LE })
    }

    @Test
    fun `crossing parallel bounds should prove infeasibility`() {
        val p = intProblem(
            Array(3) { IntDomain(0, 10) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 3),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5),
        )
        assertTrue(runSubsume(p).infeasible)
    }

    @Test
    fun `a proper parallel interval should merge into one two-sided interval row`() {
        val p = intProblem(
            Array(3) { IntDomain(0, 10) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 3),
        )
        val out = checkPreserved("proper-interval", p, expectDrop = true)
        assertEquals(1, out.factors.size)
        assertTrue(assertIs<Linear>(out.factors.single()).isRange)
    }

    @Test
    fun `an equality contradicted by a tighter inequality should be infeasible`() {
        val p = intProblem(
            Array(3) { IntDomain(0, 10) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 5),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 3),
        )
        assertTrue(runSubsume(p).infeasible)
    }

    @Test
    fun `wide proportional bounds should fuse without narrowing their constants`() {
        val huge = BIG_ONE shl 100
        val model = intProblem(
            Array(3) { IntDomain(0, 10) },
            Linear(intArrayOf(0, 1), arrayOf(huge, huge), LinearOp.LE, huge * bigIntOf(3)),
            Linear(intArrayOf(0, 1), arrayOf(huge, huge), LinearOp.GE, huge * bigIntOf(3)),
        )

        val res = runSubsume(model)
        val out = res.materialize()

        assertTrue(res.changed)
        assertEquals(1, out.factors.size)
        assertEquals(3L, out.factors.single().linearRows.single().bound)
    }

    @Test
    fun `relaxation rows should support fusion without authorizing factor removal`() {
        val source = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5)
        val relaxation = object : Factor by source {
            override val linearForm: LinearForm = LinearForm.Relaxation(source.linearRows)
        }
        val model = Problem(
            0, 3, Array(3) { IntDomain(0, 10) },
            listOf(relaxation, Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5)),
        )

        val res = runSubsume(model)
        val out = res.materialize()

        assertTrue(res.changed)
        assertTrue(res.matrix.isLive(0))
        assertEquals(2, out.factors.size)
        assertEquals(LinearOp.EQ, out.factors[1].linearRows.single().relation)
    }

    @Test
    fun `comparison alternatives should not be used as simultaneous bounds`() {
        val model = intProblem(
            ComparisonClause(intArrayOf(0, 0), arrayOf(LinearOp.LE, LinearOp.GE), longArrayOf(0, 2)),
            *Array(3) { IntDomain(0, 10) },
        )

        assertTrue(runSubsume(model).isEmpty)
    }

    @Test
    fun `coalescing duplicate long terms should widen before fusion`() {
        val source = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val upper = object : Factor by source {
            override val linearForm: LinearForm = LinearForm.Conjunction(
                listOf(LinearRow.ofInts(intArrayOf(0, 0), longArrayOf(Long.MAX_VALUE, Long.MAX_VALUE), LinearOp.LE, 0)),
            )
        }
        val model = Problem(
            0, 3, Array(3) { IntDomain(0, 10) },
            listOf(upper, Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0)),
        )

        val res = runSubsume(model)
        val out = res.materialize()

        assertTrue(res.changed)
        assertEquals(1, out.factors.size)
        assertEquals(0L, out.factors.single().linearRows.single().bound)
    }

    @Test
    fun `orienting a minimum long bound should preserve an exact contradiction`() {
        val model = intProblem(
            Array(3) { IntDomain(0, 10) },
            Linear(longArrayOf(-1), intArrayOf(0), LinearOp.LE, Long.MIN_VALUE),
            Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, Long.MAX_VALUE),
        )

        assertTrue(runSubsume(model).infeasible)
    }

    private fun dom(n: Int, hi: Int) = Array(n) { IntDomain(0, hi.toLong()) }
    private fun le(b: Int, vararg vc: Int) =
        Linear(IntArray(vc.size / 2) { vc[2 * it + 1] }, IntArray(vc.size / 2) { vc[2 * it] }, LinearOp.LE, b)

    @Test
    fun `an exclusion triangle without an eligible knapsack should spend bounded indexing work`() {
        val exclusions = listOf(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, false))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false))),
        )
        for (extra in listOf(
            null,
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 1),
            PseudoBoolean(longArrayOf(5, 0, 2), intArrayOf(pos(0), pos(1), pos(2)), PbOp.LE, 6),
            PseudoBoolean(longArrayOf(5, -2, 2), intArrayOf(pos(0), pos(1), pos(2)), PbOp.LE, 6),
            PseudoBoolean(longArrayOf(5, 2, 2), intArrayOf(pos(0), pos(1), pos(2)), PbOp.GE, 2),
            PseudoBoolean(longArrayOf(5, 2, 2), intArrayOf(pos(0), pos(1), pos(2)), PbOp.EQ, 2),
            Cardinality(intArrayOf(pos(0), pos(1), pos(2)), 0, 1),
        )) {
            val model = Problem(3, 2, dom(2, 1), exclusions + listOfNotNull(extra))
            val budget = PresolveBudget(1_000_000)

            val res = runSubsume(model, control = budget.orSpent(ExecutionControl.Never))

            assertTrue(res.isEmpty, "unexpected reduction with $extra")
            assertEquals(PresolveInvocationOutcome.ELIGIBILITY_SKIP, budget.invocations.single().outcome)
            assertTrue(budget.spent() < 2_000L, "unexpected analysis work with $extra")
        }
    }

    @Test
    fun `an eligible knapsack implied by an exclusion triangle should spend clique work and be dropped`() {
        val model = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, false))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false))),
            PseudoBoolean(longArrayOf(5, 2, 2), intArrayOf(pos(0), pos(1), pos(2)), PbOp.LE, 5),
        )
        val budget = PresolveBudget(1_000_000)

        val res = runSubsume(model, control = budget.orSpent(ExecutionControl.Never))

        assertTrue(res.changed)
        assertFalse(res.matrix.isLive(3))
        assertEquals(3, res.matrix.liveSlotCount)
        assertTrue(budget.spent() > 0L)
    }

    @Test
    fun `a declared knapsack implied by a clique should be dropped without finite domains`() {
        val source = PseudoBoolean(longArrayOf(5, 2, 2), intArrayOf(pos(0), pos(1), pos(2)), PbOp.LE, 7)
        val model = boolProblem(3, Cardinality(intArrayOf(pos(1), pos(2)), 0, 1), object : Factor by source {})

        val res = runSubsume(model)

        assertTrue(res.changed)
        assertFalse(res.matrix.isLive(1))
        assertEquals(1, res.matrix.liveSlotCount)
    }

    @Test
    fun `a unit weight knapsack cannot justify its own removal as a clique`() {
        val atMostOne = PseudoBoolean(longArrayOf(1, 1, 1), intArrayOf(pos(0), pos(1), pos(2)), PbOp.LE, 1)
        val problem = Problem(3, 0, emptyArray(), listOf(atMostOne))

        val reduced = runSubsume(problem).materialize()

        assertFalse(isFeasible(reduced, longArrayOf(), booleanArrayOf(true, true, false)))
    }

    @Test
    fun `a clique cover should count every repeated literal coefficient`() {
        val model = boolProblem(
            2,
            Cardinality(intArrayOf(pos(0), pos(1)), 0, 1),
            PseudoBoolean(longArrayOf(2, 2, 1), intArrayOf(pos(0), pos(0), pos(1)), PbOp.LE, 3),
        )

        val res = runSubsume(model)

        assertTrue(res.matrix.isLive(1))
    }

    @Test
    fun `negated-equivalent inequalities should be deduplicated`() {
        val problem = intProblem(
            dom(2, 3),
            le(3, 0, 1, 1, 1),
            Linear(intArrayOf(-1, -1), intArrayOf(0, 1), LinearOp.GE, -3),
        )
        val factorsBefore = problem.factors
        val out = checkPreserved("negated-equiv", problem, expectDrop = true)
        assertEquals(1, out.factors.size)
        assertTrue(out.factors.single() in factorsBefore)
    }

    @Test
    fun `proportional rows should be deduplicated via GCD normalization`() {
        val problem = Problem(0, 2, dom(2, 3), listOf(le(2, 0, 1, 1, 1), le(4, 0, 2, 1, 2)))
        val out = checkPreserved("proportional-dup", problem, expectDrop = true)
        assertEquals(1, out.factors.size)
    }

    @Test
    fun `unsafe subset activity arithmetic should preserve every source assignment`() {
        val large = 1L shl 62
        val cases = listOf(
            Triple(arrayOf(IntDomain(0, 1), IntDomain(0, 4)),
                listOf(Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, 0L),
                    Linear(longArrayOf(1, large), intArrayOf(0, 1), LinearOp.LE, 0L)), 1),
            Triple(arrayOf(IntDomain(0, 2), IntDomain(0, 1)),
                listOf(Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, large),
                    Linear(longArrayOf(4, 1), intArrayOf(0, 1), LinearOp.LE, 1L)), 2),
            Triple(arrayOf(IntDomain(0, 1), IntDomain(-4, 0)),
                listOf(Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, 0L),
                    Linear(longArrayOf(1, -large), intArrayOf(0, 1), LinearOp.LE, 0L)), 1),
            Triple(arrayOf(IntDomain(0, 1), IntDomain(Long.MIN_VALUE, Long.MIN_VALUE + 1)),
                listOf(Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, 0L),
                    Linear(longArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0L)), 0),
            Triple(arrayOf(IntDomain(0, 1), IntDomain(0, 4)),
                listOf(Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, Long.MAX_VALUE - 2),
                    Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1L)), 3),
            Triple(arrayOf(IntDomain(-2, 0), IntDomain(0, 1)),
                listOf(Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, -large),
                    Linear(longArrayOf(4, 1), intArrayOf(0, 1), LinearOp.LE, 1L)), 0),
            Triple(arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1)),
                listOf(Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, 0L),
                    Linear(longArrayOf(1, large, large), intArrayOf(0, 1, 2), LinearOp.LE, 0L)), 1),
            Triple(arrayOf(IntDomain(0, 1), IntDomain(1, 1), IntDomain(1, 1)),
                listOf(Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, 0L),
                    Linear(longArrayOf(1, -large - 1, -large - 1), intArrayOf(0, 1, 2), LinearOp.LE, 0L)), 1),
        )
        for ((domains, factors, expectedCount) in cases) {
            val problem = Problem(0, domains.size, domains, factors)

            val res = runSubsume(problem)
            val reduced = Presolver.runSource(problem, PresolveConfig.parse("off,+subsume")).problem

            assertTrue(res.isEmpty)
            assertEquals(expectedCount, checkExactSubsetAssignments(problem, reduced))
        }
    }

    @Test
    fun `safe extreme subset activity should remove a genuinely dominated row`() {
        val large = 1L shl 62
        for (coefficient in listOf(large, -large)) {
            val domains = arrayOf(IntDomain(0, 1), if (coefficient > 0) IntDomain(-2, -1) else IntDomain(1, 2))
            val problem = Problem(0, 2, domains, listOf(
                Linear(longArrayOf(1), intArrayOf(0), LinearOp.LE, 0L),
                Linear(longArrayOf(1, coefficient), intArrayOf(0, 1), LinearOp.LE, 0L),
            ))

            val res = runSubsume(problem)
            val reduced = Presolver.runSource(problem, PresolveConfig.parse("off,+subsume")).problem

            assertTrue(res.changed)
            assertFalse(res.matrix.isLive(1))
            assertEquals(1, res.matrix.liveSlotCount)
            assertEquals(2, checkExactSubsetAssignments(problem, reduced))
        }
    }

    private fun checkExactSubsetAssignments(source: Problem, reduced: Problem): Int {
        var count = 0
        val assignments = (0 until source.numIntVars).fold(listOf(emptyList<Long>())) { points, v ->
            val domain = source.finiteIntDomain(v)
            points.flatMap { point -> (domain.min..domain.max).map { point + it } }
        }
        for (values in assignments) {
            val witness = object : ExactWitness {
                override fun truth(boolVar: Int): Boolean = error("no Boolean columns")
                override fun at(column: Int): BigFraction = BigFraction.ofLong(values[column])
            }
            val before = source.factors.all { factor ->
                factor.linearRows.all { it.exactComparison(0, true, witness::truth).holdsAt(witness) }
            }
            val after = (0 until source.numIntVars).all { v ->
                (!reduced.intBounds.hasLower(v) || values[v] >= reduced.intBounds.lower(v)) &&
                    (!reduced.intBounds.hasUpper(v) || values[v] <= reduced.intBounds.upper(v))
            } && reduced.factors.all { factor ->
                factor.linearRows.all { it.exactComparison(0, true, witness::truth).holdsAt(witness) }
            }
            assertEquals(before, after, "values=$values")
            if (before) count++
        }
        return count
    }

    @Test
    fun `a row whose extra term is open should not be dominated`() {
        val openHi = Bits(3).also { it.set(2) }
        val problem = intProblem(
            IntBounds.fromModelBounds(longArrayOf(0, 0, 0), longArrayOf(3, 3, 0), null, openHi),
            le(2, 0, 1, 1, 1),
            le(5, 0, 1, 1, 1, 2, 1),
        )

        val res = runSubsume(problem)

        assertTrue(res.isEmpty)
    }

    @Test
    fun `a zero coefficient should carry no support`() {
        // A zero coefficient in the support map would make the dominance ratio check divide by zero.
        val problem = Problem(0, 2, dom(2, 3), listOf(le(2, 0, 0, 1, 1), le(5, 0, 1, 1, 1)))
        val out = checkPreserved("zero-coeff-subset", problem, expectDrop = true)
        assertEquals(1, out.factors.size)
    }

    @Test
    fun `a weighted knapsack implied by a partial clique cover should be dropped`() {
        // Clique-aware activity is 5 + max(2, 2) = 7.
        val problem = boolProblem(
            3,
            Cardinality(intArrayOf(pos(1), pos(2)), min = 0, max = 1),
            PseudoBoolean(longArrayOf(5, 2, 2), intArrayOf(pos(0), pos(1), pos(2)), PbOp.LE, 7L),
        )
        checkPreserved("clique-partial-cover", problem, expectDrop = true)
    }

    @Test
    fun `a knapsack not implied by the clique should be kept`() {
        // Clique-aware activity is 5 + 2 = 7 > 6.
        val problem = boolProblem(
            3,
            Cardinality(intArrayOf(pos(1), pos(2)), min = 0, max = 1),
            PseudoBoolean(longArrayOf(5, 2, 2), intArrayOf(pos(0), pos(1), pos(2)), PbOp.LE, 6L),
        )
        checkPreserved("clique-not-implied", problem, expectDrop = false)
    }

    @Test
    fun `an all-different over overlapping domains should be kept`() {
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 1)),
            IntDomain(0, 1), IntDomain(0, 1),
        )
        checkPreserved("real-alldiff", problem, expectDrop = false)
    }

    @Test
    fun `clique implied knapsack check should stop within tight budget and skip unchanged rounds`() {
        val n = 10
        val factors = ArrayList<Factor>()
        for (i in 0 until n) {
            for (j in i + 1 until n) {
                factors.add(Clause(intArrayOf(Lit.make(i, false), Lit.make(j, false))))
            }
        }
        factors.add(PseudoBoolean(LongArray(n) { 2L }, IntArray(n) { pos(it) }, PbOp.LE, 2L))
        val problem = Problem(n, 1, arrayOf(IntDomain(0, 10)), factors)

        val tightMatrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val tightCliqueCursor = tightMatrix.newCursor()
        // Enough to collect base cliques (~7_342 work) while declining conflict-graph funding (+2_880 work).
        val tightBudget = PresolveBudget(8_500L)
        val tightResult = RedundantConstraints.applyPhases3To5OnMatrix(
            tightMatrix,
            SubsetDomination(),
            tightMatrix.newCursor(),
            tightCliqueCursor,
            tightMatrix.newCursor(),
            tightBudget.orSpent(ExecutionControl.Never),
        )
        assertFalse(tightResult.changed)
        assertTrue(tightResult.interrupted)
        assertTrue(tightBudget.spent() <= tightBudget.allowance)

        // Because the cursor was not synchronized on funding refusal, a funded retry drops the knapsack.
        val retryResult = RedundantConstraints.applyPhases3To5OnMatrix(
            tightMatrix,
            SubsetDomination(),
            tightMatrix.newCursor(),
            tightCliqueCursor,
            tightMatrix.newCursor(),
            ExecutionControl.Never,
        )
        assertTrue(retryResult.changed)
        assertFalse(retryResult.interrupted)

        val fullMatrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cliqueCursor = fullMatrix.newCursor()
        val subsetCursor = fullMatrix.newCursor()
        val globalCursor = fullMatrix.newCursor()
        val fullBudget = PresolveBudget(1_000_000L)
        val token = fullBudget.orSpent(ExecutionControl.Never)
        val first = RedundantConstraints.applyPhases3To5OnMatrix(
            fullMatrix, SubsetDomination(), subsetCursor, cliqueCursor, globalCursor, token,
        )
        assertTrue(first.changed)
        assertFalse(first.interrupted)

        // Narrowing an unrelated integer column should let the clique cursor skip without spending clique work.
        fullMatrix.tightenIntUpper(0, 5L, ExecutionControl.Never)
        val tinyBudget = PresolveBudget(16L)
        val tinyToken = tinyBudget.orSpent(ExecutionControl.Never)
        val second = RedundantConstraints.applyPhases3To5OnMatrix(
            fullMatrix, SubsetDomination(), subsetCursor, cliqueCursor, globalCursor, tinyToken,
        )
        assertFalse(second.changed)
        assertFalse(second.interrupted)
        assertFalse(tinyToken())
    }
}
