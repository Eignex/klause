package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.formats.smtlib.polynomialSource
import com.eignex.klause.simplex.exact.ContinuationBudget
import com.eignex.klause.simplex.exact.ContinuationDecline
import com.eignex.klause.simplex.exact.ContinuationStop
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalPolynomial
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class QfNraSolverTest {
    @Test
    fun `the witness probe should satisfy a source over many reals that the complete search cannot afford`() {
        val source = polynomialSource(
            "(or (and (not b) (= (+ (* x0 x0) (* x1 x1)) 1)) (and b (> x0 0) (< x0 0)))",
            reals = (0..39).joinToString(" ") { "x$it" },
            bools = "b",
        )

        val result = source.solve(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

        assertIs<QfNraResult.Satisfiable>(result)
    }

    @Test
    fun `a sparse high degree query should publish its checked irrational root`() {
        val source = polynomialSource("(and (= (^ x 65536) 2) (> x 0))", reals = "x")

        val root = source.satisfyingAssignment(QfNraParams(maximumWork = 100_000)).realValue(0)

        assertNull(root.rational)
        assertEquals(1, AlgebraicArithmetic().sign(root))
    }

    @Test
    fun `an envelope allowance leaves exact arithmetic live after local exhaustion`() {
        val work = QfNraWork(QfNraParams(maximumWork = 100))
        val arithmetic = PolynomialArithmetic(work)
        work.execution = arithmetic.execution

        val result = work.envelope(3) {
            arithmetic.execution.operation { repeat(4) { arithmetic.step() } }
            true
        }
        arithmetic.execution.operation { arithmetic.step() }

        assertNull(result)
        assertEquals(4L, work.spentWork)
    }

    @Test
    fun `exact continuation should observe a containing stop at bounded work intervals`() {
        val observed = ArrayList<Long>()
        lateinit var budget: ContinuationBudget
        val work = QfNraWork(QfNraParams(cancellation = ExecutionControl {
            observed += budget.work
            budget.work >= 1000L
        }))
        budget = ContinuationBudget(ExactContinuationLimits(), work)

        val stop = assertFailsWith<ContinuationStop> { while (true) budget.step() }

        assertEquals(ContinuationDecline.CANCELLED, stop.reason)
        assertTrue(budget.work <= 1256L)
        assertTrue(observed.size < 10)
    }

    @Test
    fun `intermediate root rewrites retain active search`() {
        for (length in listOf(1, 2, 4)) {
            val graphs = (0 until length).joinToString(" ") {
                "(= x$it (+ (* x${it + 1} x${it + 1}) 1))"
            }
            val source = unprobedSource("(assert (and $graphs (= x$length 2)))")
            val query = source.query(QfNraParams(maximumWork = 500_000))

            var result: QfNraResult? = null
            while (result == null) {
                result = query.next()
                if (query.progress.rootFinishedWork == null) assertEquals(0L, query.progress.searchRestarts)
            }

            val point = assertIs<QfNraResult.Satisfiable>(result).assignment
            assertEquals(BigFraction.ofLong(2), point.realValue(length).rational)
            assertTrue(query.progress.searchRestarts <= 1L)
        }
    }

    @Test
    fun `a checked witness can complete before optional root reduction finishes`() {
        val source = polynomialSource("(and (= x (+ (* y y) 1)) (= y 2))", reals = "x y")
        val query = QfNraQuery(source.formula, source.boolCount, source.realCount,
            QfNraParams(maximumWork = 100_000), PolynomialCondition())

        var result: QfNraResult? = null
        while (result == null) result = query.next()

        val point = assertIs<QfNraResult.Satisfiable>(result).assignment
        assertEquals(BigFraction.ofLong(5), point.realValue(0).rational)
        assertEquals(BigFraction.ofLong(2), point.realValue(1).rational)
        assertNull(query.progress.rootFinishedWork)
        assertTrue(query.progress.searchWork > 0 || result.stats.envelopeQueries > 0)
    }

    @Test
    fun `restarting snapshot search does not renew its optional probe allowance`() {
        val work = QfNraWork(QfNraParams())
        val arithmetic = PolynomialArithmetic(work)
        work.probe {
            repeat(100_000) { arithmetic.step() }
            null
        }
        val spent = work.spentWork
        var entered = false

        work.probe {
            entered = true
            null
        }

        assertFalse(entered)
        assertEquals(spent, work.spentWork)
    }

    private val algebraic = AlgebraicArithmetic()

    @Test
    fun `affine bound consequences retain a full damped fifth order transition counterexample`() {
        val energy = "(+ (* x2 x2) (* (/ 1 25) x2 x3) (* (/ 1 10) x3 x3) " +
            "(* (- (/ 3 20)) x2) (* (- (/ 1 50)) x3))"
        val invariant = "(and (<= (- 1) x2) (<= x2 (/ 6 5)) (<= (- (/ 16 5)) x3) " +
            "(<= x3 (/ 33 10)) (<= $energy (/ 111 100)))"
        val postcondition = invariant.replace("x2", "x0").replace("x3", "x1")
        val fifthOrder = "(+ x2 (- (/ (* x2 x2 x2) 6)) (/ (* x2 x2 x2 x2 x2) 120))"
        val source = unprobedSource(
            "(assert (and $invariant (= x0 (+ x2 (/ x3 100))) " +
                "(= x1 (+ x3 (/ (- (* (- (/ 1 2)) x3) (* (/ 981 100) $fifthOrder)) 100))) " +
                "(not $postcondition)))",
        )

        val point = source.satisfyingAssignment(QfNraParams(maximumWork = 5_000_000))

        assertEquals(33, point.realCount)
        val hundredth = algebraic.rational(BigFraction.of(bigIntOf(1), bigIntOf(100)))
        val u = point.realValue(2)
        val v = point.realValue(3)
        val step = algebraic.add(u, algebraic.multiply(hundredth, v))
        assertEquals(0, algebraic.compare(point.realValue(0), step))
        val sine = algebraic.evaluate(RationalPolynomial(listOf(BigFraction.ZERO, BigFraction.ONE,
            BigFraction.ZERO, BigFraction.of(bigIntOf(-1), bigIntOf(6)), BigFraction.ZERO,
            BigFraction.of(bigIntOf(1), bigIntOf(120)))), u)
        val acceleration = algebraic.subtract(
            algebraic.multiply(algebraic.rational(BigFraction.of(bigIntOf(-1), bigIntOf(2))), v),
            algebraic.multiply(algebraic.rational(BigFraction.of(bigIntOf(981), bigIntOf(100))), sine))
        assertEquals(0, algebraic.compare(point.realValue(1),
            algebraic.add(v, algebraic.multiply(hundredth, acceleration))))
        val inside = ArrayList<Boolean>()
        for ((a, b) in listOf(u to v, point.realValue(0) to point.realValue(1))) {
            val value = listOf(algebraic.power(a, 2),
                algebraic.multiply(algebraic.rational(BigFraction.of(bigIntOf(1), bigIntOf(25))),
                    algebraic.multiply(a, b)),
                algebraic.multiply(algebraic.rational(BigFraction.of(bigIntOf(1), bigIntOf(10))),
                    algebraic.power(b, 2)),
                algebraic.multiply(algebraic.rational(BigFraction.of(bigIntOf(-3), bigIntOf(20))), a),
                algebraic.multiply(algebraic.rational(BigFraction.of(bigIntOf(-1), bigIntOf(50))), b))
                .fold(algebraic.rational(BigFraction.ZERO), algebraic::add)
            inside.add(algebraic.compare(a, algebraic.rational(BigFraction.MINUS_ONE)) >= 0 &&
                algebraic.compare(a, algebraic.rational(BigFraction.of(bigIntOf(6), bigIntOf(5)))) <= 0 &&
                algebraic.compare(b, algebraic.rational(BigFraction.of(bigIntOf(-16), bigIntOf(5)))) >= 0 &&
                algebraic.compare(b, algebraic.rational(BigFraction.of(bigIntOf(33), bigIntOf(10)))) <= 0 &&
                algebraic.compare(value, algebraic.rational(BigFraction.of(bigIntOf(111), bigIntOf(100)))) <= 0)
        }
        assertEquals(listOf(true, false), inside)
    }

    @Test
    fun `solver should find an exact irrational satisfying section`() {
        val source = polynomialSource("(and (= (* x x) 2) (> x 0))", reals = "x")

        val value = source.satisfyingAssignment().realValue(0)

        assertEquals(0, algebraic.signAt(RationalPolynomial.of(-2, 0, 1), value))
        assertEquals(1, algebraic.sign(value))
    }

    @Test
    fun `solver should lift an exact witness above an irrational coordinate`() {
        val source = polynomialSource("(and (= (* x x) 2) (> x 0) (= (* y y) x) (> y 0))", reals = "x y")

        val assignment = source.satisfyingAssignment()

        assertEquals(0, algebraic.compare(algebraic.power(assignment.realValue(1), 2), assignment.realValue(0)))
        assertEquals(1, algebraic.sign(assignment.realValue(1)))
    }

    @Test
    fun `solver should refute a genuinely coupled multivariate system`() {
        val source = polynomialSource("(and (= (* x y) 1) (= (+ x y) 0))", reals = "x y")

        val result = source.solve()

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `solver should solve a coupled irrational intersection`() {
        val source = polynomialSource("(and (= (+ (* x x) (* y y)) 1) (= (+ x y) 0) (> x 0) (< y 0))", reals = "x y")

        val assignment = source.satisfyingAssignment()

        assertEquals(0, algebraic.signAt(RationalPolynomial.of(-1, 0, 2), assignment.realValue(0)))
        assertEquals(0, algebraic.sign(algebraic.add(assignment.realValue(0), assignment.realValue(1))))
    }

    @Test
    fun `selected irrational coordinates should not satisfy false disequality`() {
        val source = polynomialSource("(and (= (* x x) 2) (> x 0) (= (* y y) 2) (> y 0) (distinct x y))", reals = "x y")

        val result = source.solve()

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `zero specialization should retain its exact constraint truth`() {
        for ((target, satisfiable) in listOf(0 to true, 1 to false)) {
            val source = polynomialSource("(and (= x 0) (= (* x y) $target))", reals = "x y")

            val result = source.solve()

            if (satisfiable) {
                assertIs<QfNraResult.Satisfiable>(result)
            } else {
                assertIs<QfNraResult.Unsatisfiable>(result)
            }
        }
    }

    @Test
    fun `nullification on a positive dimensional base should retain feasible sectors`() {
        val source = polynomialSource("(and (= x 0) (= (* x y z) 0) (> y 1) (> z 1))", reals = "x y z")

        val assignment = source.satisfyingAssignment()

        assertEquals(0, algebraic.sign(assignment.realValue(0)))
        assertEquals(1, algebraic.signAt(RationalPolynomial.of(-1, 1), assignment.realValue(1)))
        assertEquals(1, algebraic.signAt(RationalPolynomial.of(-1, 1), assignment.realValue(2)))
    }

    @Test
    fun `lifting should handle a vanished leading coefficient`() {
        val source = polynomialSource("(and (= x 0) (= (+ (* x y y) y (- 1)) 0))", reals = "x y")

        val assignment = source.satisfyingAssignment()

        assertEquals(BigFraction.ONE, assignment.realValue(1).rational)
    }

    @Test
    fun `solver should retain a lower dimensional singular witness`() {
        val source = polynomialSource("(= (+ (* x x) (* y y)) 0)", reals = "x y")

        val assignment = source.satisfyingAssignment()

        assertEquals(0, algebraic.sign(assignment.realValue(0)))
        assertEquals(0, algebraic.sign(assignment.realValue(1)))
    }

    @Test
    fun `strict inequalities should exclude a shared boundary`() {
        val source = polynomialSource("(and (<= (* x x) 1) (> x 1))", reals = "x")

        val result = source.solve()

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `strict feasible sectors should have exact interior samples`() {
        val source = polynomialSource("(and (< (* x x) 2) (> x 1))", reals = "x")

        val value = source.satisfyingAssignment().realValue(0)

        assertEquals(-1, algebraic.signAt(RationalPolynomial.of(-2, 0, 1), value))
        assertEquals(1, algebraic.signAt(RationalPolynomial.of(-1, 1), value))
    }

    @Test
    fun `repeated roots should remain satisfying sections`() {
        val source = polynomialSource("(= (* (- x 1) (- x 1)) 0)", reals = "x")

        val result = source.solve()

        assertEquals(BigFraction.ONE, assertIs<QfNraResult.Satisfiable>(result).assignment.realValue(0).rational)
    }

    @Test
    fun `Boolean alternatives should retain an irrational satisfying disjunct`() {
        val source = polynomialSource("(or (= (+ (* x x) 1) 0) (= (* x x) 2))", reals = "x")

        val value = source.satisfyingAssignment().realValue(0)

        assertEquals(0, algebraic.signAt(RationalPolynomial.of(-2, 0, 1), value))
    }

    @Test
    fun `source Boolean references should preserve correlation`() {
        val source = polynomialSource(
            "(and (or b (= (* x x) 2)) (not b) (not (= (* x x) 2)))", reals = "x", bools = "b",
        )

        val result = source.solve()

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `all six polynomial relations should retain equality boundary semantics`() {
        for ((relation, satisfiable) in listOf(
            "=" to true,
            "distinct" to false,
            "<" to false,
            "<=" to true,
            ">" to false,
            ">=" to true,
        )) {
            val source = polynomialSource("(and (= x 0) ($relation (* x x) 0))", reals = "x")

            val result = source.solve()

            if (satisfiable) {
                assertIs<QfNraResult.Satisfiable>(result)
            } else {
                assertIs<QfNraResult.Unsatisfiable>(result)
            }
        }
    }

    @Test
    fun `unused source declarations should receive complete coordinates`() {
        val source = polynomialSource("(>= (* x x) 0)", reals = "x y", bools = "b")

        val assignment = source.satisfyingAssignment()

        assertEquals(1, assignment.boolCount)
        assertEquals(2, assignment.realCount)
        assertEquals(BigFraction.ZERO, assignment.realValue(1).rational)
    }

    @Test
    fun `numeric conditionals should retain every auxiliary coordinate`() {
        val source = polynomialSource("(and (not b) (= (ite b (* x x) 2) 2))", reals = "x", bools = "b")

        val assignment = source.satisfyingAssignment()

        assertTrue(source.realCount > source.sourceRealCount)
        assertEquals(source.realCount, assignment.realCount)
        assertEquals(false, assignment.boolValue(0))
    }

    @Test
    fun `Boolean only formulas should receive a complete satisfying assignment`() {
        val source = polynomialSource("(xor b c)", bools = "b c")

        val assignment = source.satisfyingAssignment()

        assertEquals(0, assignment.realCount)
        assertEquals(2, assignment.boolCount)
        assertTrue(assignment.boolValue(0) != assignment.boolValue(1))
    }

    @Test
    fun `wide rational coefficients should retain their exact witness`() {
        val source = polynomialSource("(= x (/ 18446744073709551617 3))", reals = "x")

        val value = source.satisfyingAssignment().realValue(0)

        assertEquals(BigFraction.of(parseBigInt("18446744073709551617"), bigIntOf(3)), value.rational)
    }

    @Test
    fun `exhaustion before refutation publication should return unknown`() {
        val source = polynomialSource("(< (* x x) 0)", reals = "x")
        val completed = source.solve()
        val limit = assertIs<QfNraResult.Unsatisfiable>(completed).stats.workSpent - 1

        val result = source.solve(QfNraParams(maximumWork = limit))

        assertEquals(QfNraReason.WorkLimit, assertIs<QfNraResult.Unknown>(result).reason)
    }

    @Test
    fun `caller interruption after lifting should publish no witness`() {
        val source = polynomialSource("(and (> x 1) (< x 2))", reals = "x")
        val completed = assertIs<QfNraResult.Satisfiable>(
            source.solve(),
        )
        val limit = completed.stats.workSpent - 1
        var spent = 0L
        val cancellation = ExecutionControl({ spent >= limit }, WorkMeter { spent += it })

        val result = source.solve(QfNraParams(cancellation))

        val unknown = assertIs<QfNraResult.Unknown>(result)
        assertEquals(QfNraReason.Interrupted, unknown.reason)
        assertTrue(unknown.stats.liftedCells > 0)
        assertEquals(spent, unknown.stats.workSpent)
    }

    @Test
    fun `total equality sections can refute without matrix allocation`() {
        val source = polynomialSource("(and (= (* x y) 1) (= (+ x y) 0))", reals = "x y")
        val params = QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0))

        val result = source.solve(params)

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `returned witnesses should survive buffer mutation and another invocation`() {
        val source = polynomialSource("(and b (= (* x x) 2) (> x 0))", reals = "x", bools = "b")
        val assignment = source.satisfyingAssignment()

        assignment.bools[0] = false
        runCatching { (assignment.reals as MutableList<*>).clear() }
        source.solve()

        assertTrue(assignment.boolValue(0))
        assertEquals(0, algebraic.signAt(RationalPolynomial.of(-2, 0, 1), assignment.realValue(0)))
    }

    @Test
    fun `shared subresultant cache and prepared root should survive query close and reconstruct witnesses`() {
        val source = polynomialSource(
            "(and (= t (+ x y)) (= (+ (* y y) (- (* x x x)) x) 0))",
            reals = "x y t",
        )
        val arithmetic = PolynomialArithmetic()
        val normalized = PolynomialFormula.normalize(source.formula, arithmetic)
        val reduction = PolynomialFormulaReduction.prepare(normalized, source.realCount, arithmetic)
            .asSequence().filterNotNull().last()
        val preparedRoot = PreparedPolynomialRoot(normalized, reduction)
        val cache = ProjectionSubresultantCache()

        fun runWithCondition(cond: PolynomialCondition): QfNraResult {
            val query = QfNraQuery(
                source.formula,
                source.boolCount,
                source.realCount,
                QfNraParams(witnessWork = 0L),
                cond,
                sharedSubresultantCache = cache,
                preparedRoot = preparedRoot,
            )
            return query.use {
                var answer: QfNraResult? = null
                while (answer == null) answer = it.next()
                answer
            }
        }

        val unsat = runWithCondition(PolynomialCondition(upper = mapOf(0 to BigFraction.ofLong(-2))))
        assertIs<QfNraResult.Unsatisfiable>(unsat)
        assertTrue(cache.size > 0)

        val pinOne = PolynomialCondition(
            lower = mapOf(0 to BigFraction.ONE),
            upper = mapOf(0 to BigFraction.ONE),
        )
        val sat = assertIs<QfNraResult.Satisfiable>(runWithCondition(pinOne)).assignment
        assertEquals(BigFraction.ONE, sat.realValue(0).rational)
        assertEquals(BigFraction.ZERO, sat.realValue(1).rational)
        assertEquals(BigFraction.ONE, sat.realValue(2).rational)
    }

    @Test
    fun `prepared root records interleaved root reduction and applies delta bounds to children`() {
        val source = polynomialSource(
            "(and (= t (+ x y)) (= (+ (* y y) (- (* x x x)) x) 0))",
            reals = "x y t",
        )
        val rootCond = PolynomialCondition(lower = mapOf(0 to BigFraction.ofLong(-1)))
        val arithmetic = PolynomialArithmetic()
        val conditioned = rootCond.apply(source.formula, source.boolCount, source.realCount, arithmetic::step)
        val normalized = PolynomialFormula.normalize(conditioned, arithmetic)
        val preparedRoot = PreparedPolynomialRoot(normalized, reduction = null, rootCondition = rootCond)
        val cache = ProjectionSubresultantCache()

        fun runWithCondition(cond: PolynomialCondition): QfNraResult = QfNraQuery(
            source.formula,
            source.boolCount,
            source.realCount,
            QfNraParams(witnessWork = 0L),
            cond,
            sharedSubresultantCache = cache,
            preparedRoot = preparedRoot,
        ).use { query ->
            var answer: QfNraResult? = null
            while (answer == null) answer = query.next()
            answer
        }

        val rootSat = assertIs<QfNraResult.Satisfiable>(runWithCondition(rootCond))
        assertTrue(preparedRoot.reduction != null)
        val algebraic = AlgebraicArithmetic(arithmetic)
        assertTrue(algebraic.signAt(RationalPolynomial.of(1, 1), rootSat.assignment.realValue(0)) >= 0)

        val childCond = PolynomialCondition(
            lower = mapOf(0 to BigFraction.ONE),
            upper = mapOf(0 to BigFraction.ONE),
        )
        val childSat = assertIs<QfNraResult.Satisfiable>(runWithCondition(childCond)).assignment
        assertEquals(BigFraction.ONE, childSat.realValue(0).rational)
        assertEquals(BigFraction.ZERO, childSat.realValue(1).rational)
        assertEquals(BigFraction.ONE, childSat.realValue(2).rational)
    }
}
