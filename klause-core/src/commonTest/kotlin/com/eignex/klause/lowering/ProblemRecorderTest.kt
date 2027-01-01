package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ProblemRecorderTest {
    @Test
    fun `a fixed literal should leave the clauses that follow`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val a = recorder.allocate()
        val b = recorder.allocate()
        val c = recorder.allocate()

        recorder.add(intArrayOf(a))
        recorder.add(intArrayOf(a xor 1, b, c))

        assertContentEquals(intArrayOf(b, c), assertIs<Clause>(recorder.factors().last()).literals)
    }

    @Test
    fun `a clause reduced to one literal should fix it`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val one = recorder.allocate()
        val a = recorder.allocate()

        recorder.add(intArrayOf(one))
        recorder.add(intArrayOf(one xor 1, a xor 1))

        assertEquals(one xor 1, recorder.resolve(a, one))
    }

    @Test
    fun `a clause of a fixed literal should not be recorded`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val a = recorder.allocate()
        val b = recorder.allocate()
        recorder.add(intArrayOf(a))

        assertTrue(recorder.add(intArrayOf(a, b)))

        assertEquals(1, recorder.factors().size)
    }

    @Test
    fun `a clause whose literals are all fixed the other way should be refuted`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val a = recorder.allocate()
        val b = recorder.allocate()
        recorder.add(intArrayOf(a))
        recorder.add(intArrayOf(b xor 1))

        assertFalse(recorder.add(intArrayOf(a xor 1, b)))
    }

    @Test
    fun `a row under a literal fixed later should be stated outright`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val guard = atMost(recorder, recorder.integer(), 3)

        recorder.add(intArrayOf(guard))

        val row = assertIs<Linear>(recorder.factors().last())
        assertEquals(Linear.Reification.NONE, row.reification)
        assertEquals(listOf(1L, 3L), coefficientAndBound(row))
    }

    @Test
    fun `a row under a literal fixed to false should be negated`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val guard = atMost(recorder, recorder.integer(), 3)

        recorder.add(intArrayOf(guard xor 1))

        val row = assertIs<Linear>(recorder.factors().last())
        assertEquals(Linear.Reification.NONE, row.reification)
        assertEquals(listOf(-1L, -4L), coefficientAndBound(row))
    }

    @Test
    fun `comparisons that differ by a factor should share a literal`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val columns = intArrayOf(Term.ofIntVar(recorder.integer()), Term.ofIntVar(recorder.integer()))

        val single = recorder.atom(columns, numbers(1, -1), LinearOp.LE, BigFraction.of(2, 1))
        val double = recorder.atom(columns, numbers(2, -2), LinearOp.LE, BigFraction.of(4, 1))

        assertEquals(single, double)
    }

    @Test
    fun `a comparison and its negation should share a variable`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val columns = intArrayOf(Term.ofRealVar(recorder.real()))

        val atMost = recorder.atom(columns, numbers(1), LinearOp.LE, BigFraction.of(3, 1))
        val above = recorder.atom(columns, numbers(-1), LinearOp.LE, BigFraction.of(-3, 1), strict = true)

        assertEquals(atMost xor 1, above)
    }

    @Test
    fun `bounds past a machine word should be stated as rows`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)

        recorder.integer(BIG_ZERO, BIG_ONE shl 64)

        assertTrue(recorder.integerBounds().isOpenUpper(0))
        assertEquals(2, recorder.factors().size)
    }

    @Test
    fun `only a clause and its converse should make two literals equal`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val a = recorder.allocate()
        val b = recorder.allocate()
        val c = recorder.allocate()
        val equal = ArrayList<Pair<Int, Int>>()

        recorder.add(intArrayOf(a xor 1, c))
        recorder.add(intArrayOf(a, c))
        recorder.add(intArrayOf(a xor 1, b))
        recorder.add(intArrayOf(a, b xor 1))
        recorder.forEachEqualLiterals { left, right -> equal += left to right }

        assertEquals(listOf(a to b), equal)
    }

    @Test
    fun `recording past the clause limit should decline while allowing satisfied clauses and refutations`() {
        val recorder = ProblemRecorder(ExecutionControl.Never, maxClauses = 2, maxClauseLiterals = 16)
        val a = recorder.allocate()
        val b = recorder.allocate()
        val c = recorder.allocate()

        assertTrue(recorder.add(intArrayOf(a)))
        assertTrue(recorder.add(intArrayOf(b, c)))
        assertTrue(recorder.add(intArrayOf(a, b)))
        assertFalse(recorder.add(intArrayOf(a xor 1)))
        assertFailsWith<RecordedClauseLimitExceeded> {
            recorder.add(intArrayOf(b xor 1, c xor 1))
        }
        assertEquals(2, recorder.factors().size)
    }

    @Test
    fun `recording past the clause literal limit should decline while counting only kept literals`() {
        val recorder = ProblemRecorder(ExecutionControl.Never, maxClauses = 8, maxClauseLiterals = 4)
        val a = recorder.allocate()
        val b = recorder.allocate()
        val c = recorder.allocate()
        val d = recorder.allocate()

        assertTrue(recorder.add(intArrayOf(a)))
        assertTrue(recorder.add(intArrayOf(a xor 1, b, c)))
        assertFailsWith<RecordedClauseLimitExceeded> {
            recorder.add(intArrayOf(b, c, d))
        }
        assertTrue(recorder.add(intArrayOf(d)))
        assertEquals(3, recorder.factors().size)
    }

    @Test
    fun `a mixed product should combine an integer and a real column`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val n = recorder.integer()
        val x = recorder.real()

        val result = recorder.mixedProduct(n, x)

        val product = assertIs<Product>(recorder.factors().single())
        assertTrue(product.isMixed)
        assertEquals(n, product.a)
        assertEquals(x, product.b)
        assertEquals(result, product.result)
    }

    @Test
    fun `integer bounds should tighten single column rows and propagate integer products`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val a = recorder.integer()
        val b = recorder.integer()
        recorder.row(Lit.NONE, intArrayOf(Term.ofIntVar(a)), numbers(1), LinearOp.GE, BigFraction.of(2, 1))
        recorder.row(Lit.NONE, intArrayOf(Term.ofIntVar(a)), numbers(1), LinearOp.LE, BigFraction.of(3, 1))
        recorder.row(Lit.NONE, intArrayOf(Term.ofIntVar(b)), numbers(1), LinearOp.GE, BigFraction.of(-4, 1))
        recorder.row(Lit.NONE, intArrayOf(Term.ofIntVar(b)), numbers(1), LinearOp.LE, BigFraction.of(5, 1))
        val p = recorder.product(a, b, real = false)

        val bounds = recorder.integerBounds()

        assertEquals(2L, bounds.lower(a))
        assertEquals(3L, bounds.upper(a))
        assertEquals(-4L, bounds.lower(b))
        assertEquals(5L, bounds.upper(b))
        assertEquals(-12L, bounds.lower(p))
        assertEquals(15L, bounds.upper(p))
    }

    @Test
    fun `stopping row inference should retain proved bounds without reading more rows`() {
        var stopped = false
        val recorder = ProblemRecorder(ExecutionControl { stopped })
        val a = recorder.integer()
        val terms = intArrayOf(Term.ofIntVar(a))
        recorder.row(Lit.NONE, terms, numbers(1), LinearOp.GE, BigFraction.ONE)
        recorder.row(Lit.NONE, terms, numbers(1), LinearOp.LE, BigFraction.ofLong(5))
        recorder.row(Lit.NONE, terms, numbers(1), LinearOp.LE, BigFraction.ofLong(4))
        var polls = 0

        val bounds = recorder.integerBounds(ExecutionControl { (++polls >= 3).also { stopped = it } })

        assertEquals(1L, bounds.lower(a))
        assertTrue(bounds.isOpenUpper(a))
    }

    @Test
    fun `stopping guarded inference should leave the remaining clauses unread`() {
        var stopped = false
        val recorder = ProblemRecorder(ExecutionControl { stopped })
        val column = recorder.integer()
        val terms = intArrayOf(Term.ofIntVar(column))
        val guards = List(3) { index ->
            recorder.allocate().also {
                recorder.row(it, terms, numbers(1), LinearOp.GE, BigFraction.ofLong(index + 1L))
            }
        }
        recorder.add(intArrayOf(guards[0], guards[1]))
        recorder.add(intArrayOf(guards[1], guards[2]))
        recorder.add(intArrayOf(guards[0], guards[2]))
        var polls = 0

        val bounds = recorder.integerBounds(ExecutionControl { (++polls >= 6).also { stopped = it } })

        assertEquals(1L, bounds.lower(column))
    }

    @Test
    fun `two distinct integer columns should emit one AllDifferent without auxiliary booleans`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val a = recorder.integer()
        val b = recorder.integer()

        recorder.distinct(intArrayOf(Term.ofIntVar(a), Term.ofIntVar(b)))

        val factors = recorder.factors()
        assertEquals(0, recorder.variableCount)
        assertContentEquals(intArrayOf(a, b), assertIs<AllDifferent>(factors.single()).vars)
    }

    @Test
    fun `unguarded integer difference disequality should stay one Linear factor without auxiliary booleans`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val a = recorder.integer()
        val b = recorder.integer()

        recorder.row(
            Lit.NONE,
            intArrayOf(Term.ofIntVar(a), Term.ofIntVar(b)),
            numbers(1, -1),
            LinearOp.NE,
            BigFraction.ZERO,
        )

        val factors = recorder.factors()
        assertEquals(0, recorder.variableCount)
        val linear = assertIs<Linear>(factors.single())
        assertEquals(LinearOp.NE, linear.op)
        assertEquals(Linear.Reification.NONE, linear.reification)
    }

    @Test
    fun `recorded integer absolute value should deduplicate operands and tighten bounded results`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val x = recorder.integer()
        recorder.row(Lit.NONE, intArrayOf(Term.ofIntVar(x)), numbers(1), LinearOp.GE, BigFraction.of(-5, 1))
        recorder.row(Lit.NONE, intArrayOf(Term.ofIntVar(x)), numbers(1), LinearOp.LE, BigFraction.of(3, 1))

        val first = recorder.abs(x, real = false)
        val second = recorder.abs(x, real = false)
        val bounds = recorder.integerBounds()
        val absFactor = assertIs<Abs>(recorder.factors().last())

        assertEquals(first, second)
        assertEquals(0, recorder.variableCount)
        assertEquals(x, absFactor.operand)
        assertEquals(first, absFactor.result)
        assertEquals(0L, bounds.lower(first))
        assertEquals(5L, bounds.upper(first))
    }

    @Test
    fun `stripLeadingTrue should shift reified affine distinct activators`() {
        val recorder = ProblemRecorder(ExecutionControl.Never)
        val one = recorder.allocate()
        recorder.add(intArrayOf(one))
        val a = recorder.integer()
        val b = recorder.integer()
        val c = recorder.integer()
        val operands = listOf(
            AllDifferent.Operand(intArrayOf(Term.ofIntVar(a)), numbers(1)),
            AllDifferent.Operand(intArrayOf(Term.ofIntVar(b)), numbers(1)),
            AllDifferent.Operand(intArrayOf(Term.ofIntVar(c)), numbers(1)),
        )
        val activator = recorder.reifiedAffineDistinct(operands)
        assertEquals(1, Lit.variable(activator))

        assertTrue(recorder.stripLeadingTrue())
        val factor = assertIs<AllDifferent>(recorder.factors().single())
        assertEquals(0, factor.activator)
    }

    private fun numbers(vararg values: Long): List<BigFraction> = values.map { BigFraction.of(it, 1) }

    private fun coefficientAndBound(row: Linear): List<Long> =
        assertNotNull(row.integerConstants).let { listOf(it.coeff(0), it.bound) }

    private fun atMost(recorder: ProblemRecorder, column: Int, bound: Long): Int =
        recorder.atom(intArrayOf(Term.ofIntVar(column)), numbers(1), LinearOp.LE, BigFraction.of(bound, 1))
}
