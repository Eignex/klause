package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.linearRows
import com.eignex.klause.model.PbOp
import com.eignex.klause.presolve.MatrixRowSweep
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveContext
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.presolve.RowSweepOptions
import com.eignex.klause.presolve.RowSweepResult
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class CoefficientStrengtheningTest {
    private val strengthenOnly = RowSweepOptions(
        foldFixed = false,
        tightenActivity = false,
        strengthenCoefficients = true,
        reduceDiophantine = false,
        carveSmallDomains = false,
    )

    private fun sweepStrengthen(
        problem: Problem,
        control: ExecutionControl = ExecutionControl.Never,
    ): Pair<PresolveMatrix, RowSweepResult> {
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val result = MatrixRowSweep.sweep(matrix, matrix.newCursor(), strengthenOnly, control)
        return matrix to result
    }

    @Test
    fun `the early equality scan should refute an indivisible bound`() {
        val source = Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.EQ, 3)
        val model = Problem(0, 2, Array(2) { IntDomain(0, 5) }, listOf(source))

        assertTrue(sweepStrengthen(model).second.infeasible)
    }

    @Test
    fun `the early equality scan should support full word gcd magnitudes`() {
        val cases = listOf(
            Triple(Long.MIN_VALUE, -1L, true),
            Triple(Long.MIN_VALUE, Long.MIN_VALUE, false),
            Triple(Long.MIN_VALUE, 0L, false),
            Triple(1L, Long.MIN_VALUE, false),
            Triple(0L, -1L, true),
            Triple(0L, 0L, false),
        )
        for ((coefficient, bound, expected) in cases) {
            val source = Linear(longArrayOf(coefficient, coefficient), intArrayOf(0, 1), LinearOp.EQ, bound)
            val model = Problem(
                numBoolVars = 0,
                numIntVars = 2,
                intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
                factors = listOf(source),
                openIntLo = booleanArrayOf(true, true),
                openIntHi = booleanArrayOf(true, true),
            )
            val res = Presolver.runSource(model, PresolveConfig.parse("off,+strengthen").withEffort(maxRounds = 1))

            assertEquals(expected, res.infeasible)
        }
    }

    @Test
    fun `a stopped early equality scan should yield no refutation`() {
        val source = Linear(intArrayOf(2), intArrayOf(0), LinearOp.EQ, 3)
        val model = Problem(0, 1, arrayOf(IntDomain(0, 5)), listOf(source))

        val (_, result) = sweepStrengthen(model, ExecutionControl { true })

        assertFalse(result.infeasible)
        assertTrue(result.interrupted)
    }

    @Test
    fun `strengthening work should be independent of unread table cells`() {
        val charges = listOf(2, 20).map { tuples ->
            val table = Table(intArrayOf(0, 1), LongArray(tuples * 2) { (it / 2).toLong() })
            val model = Problem(0, 2, Array(2) { IntDomain(0, 20) }, listOf(table))
            val budget = PresolveBudget(1_000L)

            Presolver.runSource(
                model,
                PresolveConfig.parse("off,+strengthen").withEffort(maxRounds = 1),
                PresolveContext(presolveBudget = budget),
                budget.orSpent(ExecutionControl.Never),
            )
            budget.spent()
        }

        assertEquals(charges[0], charges[1])
    }

    @Test
    fun `an unfunded early equality scan should yield no refutation`() {
        val source = Linear(intArrayOf(2), intArrayOf(0), LinearOp.EQ, 3)
        val model = Problem(0, 1, arrayOf(IntDomain(0, 5)), listOf(source))
        val budget = PresolveBudget(1L)

        val (_, result) = sweepStrengthen(model, budget.orSpent(ExecutionControl.Never))

        assertFalse(result.infeasible)
        assertTrue(result.interrupted)
    }

    @Test
    fun `finite preparation should record an unfunded equality scan as interrupted`() {
        val source = Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.LE, 5)
        val model = Problem(0, 2, Array(2) { IntDomain(0, 5) }, listOf(source)).bake()
        val budget = PresolveBudget(20L)

        Presolver.run(
            model, PresolveConfig.parse("off,+strengthen,+bce"), PresolveContext(presolveBudget = budget),
            budget.orSpent(ExecutionControl.Never),
        )

        assertEquals(PresolveInvocationOutcome.INTERRUPTED, budget.invocations.first().outcome)
    }

    @Test
    fun `a declared Boolean row should be strengthened without changing its solutions`() {
        val source = PseudoBoolean(longArrayOf(2, 4), intArrayOf(Lit.make(0, true), Lit.make(1, true)), PbOp.LE, 5)
        val model = Problem(2, 0, emptyArray(), listOf(object : Factor by source {}))

        val (matrix, result) = sweepStrengthen(model)

        assertTrue(result.changed)
        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        val rewritten = assertIs<Cardinality>(materialized.factors.single())
        for (mask in 0..3) {
            val assignment = BooleanArray(2) { (mask and (1 shl it)) != 0 }
            val count = rewritten.literals.count { Lit.evaluate(it, assignment[Lit.variable(it)]) }
            assertEquals(evalPb(source, assignment), count in rewritten.min..rewritten.max)
        }
    }

    @Test
    fun `declared integer rows should be strengthened with finite and open source bounds`() {
        val source = Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.LE, 5)
        val factor = object : Factor by source {}
        for (open in listOf(false, true)) {
            val flags = if (open) Bits(2).also { bits -> repeat(2, bits::set) } else null
            val model = Problem(
                numBoolVars = 0,
                intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(5, 5), flags, flags),
                factors = arrayOf(factor),
            )

            val (matrix, result) = sweepStrengthen(model)

            assertTrue(result.changed)
            val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
            val reduced = assertIs<Linear>(materialized.factors.single())
            assertEquals(listOf(1L, 2L), checkNotNull(reduced.integerConstants).coeffs.toList())
            assertEquals(2L, reduced.integerConstants?.bound)
        }
    }

    @Test
    fun `strengthening an implied row should not replace its enclosing factor`() {
        val source = Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.LE, 5)
        for (form in listOf(LinearForm.Relaxation(source.linearRows), LinearForm.Disjunction(source.linearRows))) {
            val factor = object : Factor by source {
                override val linearForm: LinearForm = form
            }
            val model = Problem(0, 2, Array(2) { IntDomain(0, 5) }, listOf(factor))

            val (_, result) = sweepStrengthen(model)

            assertFalse(result.changed)
            assertFalse(result.infeasible)
        }
    }

    @Test
    fun `an indivisible implied equality should refute its enclosing factor`() {
        val source = Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.EQ, 3)
        val factor = object : Factor by source {
            override val linearForm: LinearForm = LinearForm.Relaxation(source.linearRows)
        }
        val model = Problem(0, 2, Array(2) { IntDomain(0, 5) }, listOf(factor))

        val (_, result) = sweepStrengthen(model)

        assertTrue(result.infeasible)
    }

    private fun evalLinear(f: Linear, assign: IntArray): Boolean {
        val row = checkNotNull(f.integerConstants)
        var sum = BIG_ZERO
        for (i in f.vars.indices) sum += bigIntOf(row.coeff(i)) * bigIntOf(assign[f.vars[i]])
        val bound = bigIntOf(row.bound)
        return when (f.op) {
            LinearOp.LE -> sum <= bound
            LinearOp.GE -> sum >= bound
            LinearOp.EQ -> sum == bound
            LinearOp.NE -> sum != bound
        }
    }

    private fun evalPb(f: PseudoBoolean, bools: BooleanArray): Boolean {
        var sum = 0L
        for (i in f.literals.indices) {
            if (Lit.evaluate(f.literals[i], bools[Lit.variable(f.literals[i])])) sum += f.weights[i]
        }
        return when (f.op) {
            PbOp.LE -> sum <= f.bound
            PbOp.GE -> sum >= f.bound
            PbOp.EQ -> sum == f.bound
        }
    }

    private fun assertLinearEquivalent(numVars: Int, domain: Int, original: Linear) =
        assertLinearEquivalent(Array(numVars) { 0..domain }, original)

    private fun assertLinearEquivalent(domains: Array<IntRange>, original: Linear): List<Factor> {
        val numVars = domains.size
        val problem =
            Problem(
                0,
                numVars,
                Array(numVars) { IntDomain(domains[it].first.toLong(), domains[it].last.toLong()) },
                listOf(original),
            )
        val (matrix, result) = sweepStrengthen(problem)
        val rewritten = assertNotNull(PresolveMatrixCodec.materialize(matrix)).factors.asList()
        val values = Array(numVars) { v ->
            domains[v].toList().toIntArray()
        }
        val assign = IntArray(numVars)
        enumerateMixed(values) { idx ->
            for (v in 0 until numVars) assign[v] = values[v][idx[v]]
            val origSat = evalLinear(original, assign)
            val newSat = !result.infeasible && rewritten.all { evalLinear(assertIs<Linear>(it), assign) }
            assertEquals(origSat, newSat, "linear disagrees at ${assign.toList()}: $original -> $rewritten")
        }
        return rewritten
    }

    private fun enumerateMixed(values: Array<IntArray>, body: (IntArray) -> Unit) {
        val idx = IntArray(values.size)
        while (true) {
            body(idx)
            var i = 0
            while (i < values.size) {
                if (idx[i] < values[i].size - 1) {
                    idx[i]++
                    break
                }
                idx[i] = 0
                i++
            }
            if (i == values.size) return
        }
    }

    @Test
    fun `gcd reduction should preserve each linear operator`() {
        assertLinearEquivalent(2, 4, Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.LE, 5))
        assertLinearEquivalent(2, 4, Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.GE, 5))
        assertLinearEquivalent(2, 4, Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.EQ, 6))
        assertLinearEquivalent(2, 4, Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.NE, 5))
        assertLinearEquivalent(2, 4, Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.NE, 6))
    }

    private fun assertInfeasibleAfterStrengthen(problem: Problem) {
        val out = Presolver.run(problem.bake(), PresolveConfig.parse("off,+strengthen").withEffort(maxRounds = 1))
        assertTrue(
            out.infeasible || out.problem.propagate(Assumptions.None) is PropagationResult.Unsat,
            "strengthened problem should be infeasible: ${out.problem.factors}",
        )
    }

    @Test
    fun `an indivisible linear equality should be rewritten to an infeasible problem`() {
        assertInfeasibleAfterStrengthen(
            Problem(
                0,
                2,
                arrayOf(IntDomain(0, 4), IntDomain(0, 4)),
                listOf(Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.EQ, 5)),
            ),
        )
    }

    @Test
    fun `bounded integer eq and ne rows should keep their feasible set`() {
        assertLinearEquivalent(arrayOf(0..3), Linear(intArrayOf(5), intArrayOf(0), LinearOp.EQ, 10))
        assertLinearEquivalent(arrayOf(0..3, 0..2), Linear(intArrayOf(5, 2), intArrayOf(0, 1), LinearOp.NE, 6))
    }

    @Test
    fun `a row the source bounds on both sides should be lifted without a finite projection`() {
        // Amax 10 and d 2 clamp both coefficients and the bound to 2, then GCD divides by 2.
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(1, 1), null, null),
            factors = arrayOf(Linear(intArrayOf(7, 3), intArrayOf(0, 1), LinearOp.LE, 8)),
        )

        val (matrix, result) = sweepStrengthen(problem)

        assertTrue(result.changed)
        val lifted = assertIs<Linear>(assertNotNull(PresolveMatrixCodec.materialize(matrix)).factors.single())
        assertEquals(listOf(1L, 1L), lifted.vars.indices.map { lifted.integerConstants!!.coeff(it) })
        assertEquals(1L, lifted.integerConstants!!.bound)
    }

    @Test
    fun `a row mentioning an open column should not be lifted`() {
        for (openLower in listOf(false, true)) {
            val open = Bits(2).also { it.set(1) }
            val problem = Problem(
                numBoolVars = 0,
                intBounds = IntBounds.fromModelBounds(
                    longArrayOf(0, 0), longArrayOf(1, 1),
                    if (openLower) open else null, if (openLower) null else open,
                ),
                factors = arrayOf(Linear(intArrayOf(7, 3), intArrayOf(0, 1), LinearOp.LE, 8)),
            )

            assertFalse(sweepStrengthen(problem).second.changed)
        }
    }

    @Test
    fun `a row should be kept when its lift arithmetic would overflow`() {
        // The maximal activity over three 2^62 columns leaves Long.
        val open = IntDomain(0, 1L shl 62)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(open, open, open),
            factors = listOf(Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 10)),
        )
        assertFalse(sweepStrengthen(problem).second.changed)
    }

    @Test
    fun `a minimum long coefficient should preserve every original assignment`() {
        for ((domain, bound) in listOf((-1..0) to -1L, (0..1) to Long.MIN_VALUE)) {
            val row = Linear(longArrayOf(Long.MIN_VALUE, 1L), intArrayOf(0, 1), LinearOp.LE, bound)

            assertLinearEquivalent(arrayOf(domain, 0..0), row)
        }
    }

    @Test
    fun `signed lifting should preserve shifted and fixed column assignments`() {
        for (op in listOf(LinearOp.LE, LinearOp.GE)) {
            val bound = if (op == LinearOp.LE) 49 else 43
            val row = Linear(intArrayOf(-7, 3, 11, -13), intArrayOf(0, 1, 2, 3), op, bound)

            val rewritten = assertLinearEquivalent(arrayOf(-1..0, 2..3, 2..2, -1..-1), row)

            val lifted = checkNotNull(assertIs<Linear>(rewritten.single()).integerConstants)
            val sign = if (op == LinearOp.LE) 1L else -1L
            assertEquals(listOf(-2L, 2L, 11L, -13L).map { sign * it }, lifted.coeffs.toList())
            assertEquals(sign * 41L, lifted.bound)
        }
    }

    @Test
    fun `overflow declines should preserve every original assignment`() {
        for (coeffs in listOf(longArrayOf(Long.MAX_VALUE, 1), longArrayOf(Long.MIN_VALUE + 1, 1))) {
            val row = Linear(coeffs, intArrayOf(0, 1), LinearOp.LE, -1)

            assertLinearEquivalent(arrayOf(-1..1, 0..1), row)
        }
    }

    @Test
    fun `lifting should preserve domains with interior holes`() {
        val row = Linear(intArrayOf(7, 3), intArrayOf(0, 1), LinearOp.LE, 22)
        val domains = arrayOf(IntDomain(0, 3).excludeValue(1), IntDomain(0, 1))
        val problem = Problem(0, 2, domains, listOf(row))

        val (matrix, result) = sweepStrengthen(problem)

        assertTrue(result.changed)
        val lifted = assertIs<Linear>(assertNotNull(PresolveMatrixCodec.materialize(matrix)).factors.single())
        for (x in listOf(0, 2, 3)) {
            for (y in 0..1) {
                val assignment = intArrayOf(x, y)
                assertEquals(evalLinear(row, assignment), evalLinear(lifted, assignment))
            }
        }
    }

    @Test
    fun `a maximum long magnitude should lift when its activity fits`() {
        for (op in listOf(LinearOp.LE, LinearOp.GE)) {
            val sign = if (op == LinearOp.LE) 1L else -1L
            val row = Linear(
                longArrayOf(sign * Long.MAX_VALUE, sign), intArrayOf(0, 1), op, sign * (Long.MAX_VALUE - 1),
            )

            val rewritten = assertLinearEquivalent(arrayOf(0..1, 0..0), row)

            val lifted = checkNotNull(assertIs<Linear>(rewritten.single()).integerConstants)
            assertEquals(listOf(1L, 1L), lifted.coeffs.toList())
            assertEquals(0L, lifted.bound)
        }
    }

    @Test
    fun `an overflowing lift should retain a completed gcd rewrite`() {
        val row = Linear(intArrayOf(2, 4), intArrayOf(0, 1), LinearOp.LE, 5)
        val domains = Array(2) { IntDomain(0, Long.MAX_VALUE) }
        val problem = Problem(0, 2, domains, listOf(row))

        val (matrix, result) = sweepStrengthen(problem)

        assertTrue(result.changed)
        val reduced = checkNotNull(
            assertIs<Linear>(assertNotNull(PresolveMatrixCodec.materialize(matrix)).factors.single()).integerConstants,
        )
        assertEquals(listOf(1L, 2L), reduced.coeffs.toList())
        assertEquals(2L, reduced.bound)
    }

    @Test
    fun `an overflowing column width should decline lifting`() {
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(
                longArrayOf(Long.MIN_VALUE, 0), longArrayOf(Long.MAX_VALUE, 0), null, null,
            ),
            factors = arrayOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 0)),
        )

        val (_, result) = sweepStrengthen(problem)

        assertFalse(result.changed)
    }

    @Test
    fun `fixed columns alone should not trigger a coefficient clamp`() {
        for (bound in listOf(6, 7)) {
            val row = Linear(intArrayOf(7, 1), intArrayOf(0, 1), LinearOp.LE, bound)

            assertLinearEquivalent(arrayOf(1..1, 0..0), row)
        }
    }
}
