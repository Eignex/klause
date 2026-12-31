package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.SmtLibPolynomialProblem
import com.eignex.klause.formats.smtlib.integerSource
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.integer.execute
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.util.work.complete
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PolynomialSingleCellPruningTest {
    private val arithmetic = PolynomialArithmetic()
    private val algebraic = AlgebraicArithmetic()
    private val noProbe = QfNraParams(witnessWork = 0L)

    private fun runQuery(
        source: SmtLibPolynomialProblem,
        condition: PolynomialCondition = PolynomialCondition(),
        integers: Set<Int> = emptySet(),
        shared: PolynomialLearnedClauseStore? = null,
    ): QfNraResult = QfNraQuery(
        source.formula, source.boolCount, source.realCount, noProbe, condition,
        integerCoordinates = integers, sharedClauses = shared,
    ).use { query ->
        var done: QfNraResult? = null
        while (done == null) done = query.next()
        done
    }

    @Test
    fun `shared theory clauses prune repeated Boolean regions across queries`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x0 Real) (declare-const x1 Real) (declare-const x2 Real) " +
                "(assert (and (> x0 0) (or (= x1 (+ x0 1)) (= x1 (+ x0 2))) (= (* x0 x1) 5) " +
                "(or (>= x2 0) (<= x2 0))))",
        )
        val integers = setOf(0, 1, 2)
        val shared = PolynomialLearnedClauseStore(integers)

        assertIs<QfNraResult.Unsatisfiable>(runQuery(source, integers = integers, shared = shared))
        assertTrue(shared.size > 0)

        val tightened = PolynomialCondition(lower = mapOf(2 to BigFraction.ONE))
        val sharedUnsat = assertIs<QfNraResult.Unsatisfiable>(runQuery(source, tightened, integers, shared))
        val freshUnsat = assertIs<QfNraResult.Unsatisfiable>(runQuery(source, tightened, integers))
        assertTrue(shared.importedClauses > 0L)
        assertEquals(0L, sharedUnsat.stats.booleanTheoryRegions)
        assertTrue(assertNotNull(freshUnsat.stats.booleanTheoryRegions) > 0L)
    }

    @Test
    fun `shared theory clauses preserve satisfiable witnesses under fixed variable specialization`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x0 Real) (declare-const x1 Real) (declare-const x2 Real) " +
                "(assert (and (= (* x0 x1) 6) (>= x1 1) (<= x1 6) (or (>= x2 0) (<= x2 0))))",
        )
        val integers = setOf(0, 1, 2)
        val shared = PolynomialLearnedClauseStore(integers)
        fun fixZero(v: BigFraction) = PolynomialCondition(lower = mapOf(0 to v), upper = mapOf(0 to v))

        assertIs<QfNraResult.Unsatisfiable>(runQuery(source, fixZero(BigFraction.ZERO), integers, shared))
        val sat = assertIs<QfNraResult.Satisfiable>(runQuery(source, fixZero(BigFraction.ofLong(2)), integers, shared))
        assertEquals(BigFraction.ofLong(2), sat.assignment.realValue(0).rational)
        assertEquals(BigFraction.ofLong(3), sat.assignment.realValue(1).rational)
    }

    @Test
    fun `post reduction integer tightening refutes eliminated parity conflict without CAD projections`() {
        val parity = SmtLibPolynomial.parse(
            "(declare-const x0 Real) (declare-const x1 Real) (declare-const x2 Real) " +
                "(assert (and (or (= x1 (* 2 x0)) (< x2 0)) (= x1 1) (>= x2 0)))",
        )
        assertEquals(0L, assertIs<QfNraResult.Unsatisfiable>(runQuery(parity, integers = setOf(0, 1, 2)))
            .stats.projectedPolynomials)
    }

    @Test
    fun `post reduction exact LP refutes linearized bilinear conflict without CAD projections`() {
        val bilinear = SmtLibPolynomial.parse(
            "(declare-const x0 Real) (declare-const x1 Real) (declare-const x2 Real) (declare-const x3 Real) " +
                "(assert (and (or (= x0 1) (< x3 0)) (>= x3 0) " +
                "(<= (+ (* x0 x1) (* x0 x2)) 1) (>= x1 2) (>= x2 0)))",
        )
        assertEquals(0L, assertIs<QfNraResult.Unsatisfiable>(runQuery(bilinear, integers = setOf(0, 1, 2, 3)))
            .stats.projectedPolynomials)
    }

    @Test
    fun `forward checking catches nullification at assigning level before lifting intermediate variables`() {
        fun runChain(intermediates: Int): Long {
            val total = intermediates + 2
            val x0 = Polynomial.variable(0)
            val atoms = ArrayList<PolynomialAtom>(total).apply {
                add(PolynomialAtom(
                    arithmetic.subtract(arithmetic.power(x0, 4), Polynomial.constant(BigFraction.ofLong(16))),
                    PolynomialRelation.LE,
                ))
                for (i in 1..intermediates) {
                    val deg = if (i < intermediates) 3 else 2
                    add(PolynomialAtom(
                        arithmetic.subtract(arithmetic.power(Polynomial.variable(i), deg), Polynomial.variable(i - 1)),
                        PolynomialRelation.GE,
                    ))
                }
                add(PolynomialAtom(
                    arithmetic.subtract(arithmetic.multiply(x0, Polynomial.variable(total - 1)), Polynomial.ONE),
                    PolynomialRelation.GE,
                ))
            }
            val formula = PolynomialFormula.conjunction(atoms, arithmetic)
            val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
            val work = QfNraWork(QfNraParams())
            val searchArith = PolynomialArithmetic(work)
            val searchAlg = AlgebraicArithmetic(searchArith)

            val outcome = prepareSingleCellCadSearch(
                formula, region, total, searchArith, searchAlg, work, emptyMap(),
            ).complete()

            val point = assertNotNull(outcome.point)
            for (atom in atoms) assertTrue(atom.holds(searchAlg.signAt(atom.polynomial, point)))
            return work.liftedCells
        }

        assertTrue(runChain(8) - runChain(3) <= 5L)
    }

    @Test
    fun `forward checking preserves vanishing leading coefficient soundness on satisfiable multi level systems`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const a Real) (declare-const b Real) (declare-const c Real) " +
                "(declare-const m Real) (declare-const d Real) " +
                "(assert (>= (+ (- (+ c (* a b b)) (* a a a)) b) 0)) " +
                "(assert (< (+ (* (- (* a a a) b) d) c) 0)) " +
                "(assert (<= (* (- (* a a a) b) (- (* a a a) b)) 0)) " +
                "(assert (<= (* c c) 9)) (assert (<= (* a a) 4)) " +
                "(assert (and (>= (* m m) 1) (<= (* m m) 4)))",
        )

        val assignment = source.satisfyingAssignment(noProbe)
        val a = assignment.realValue(0)
        val a3 = algebraic.multiply(algebraic.multiply(a, a), a)
        assertEquals(0, algebraic.compare(a3, assignment.realValue(1)))
        assertTrue(algebraic.sign(assignment.realValue(2)) < 0)
    }

    @Test
    fun `branch and bound with shared clauses proves multi Boolean nonlinear integer unsat`() {
        val unsatSource = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const y Int) (declare-const z Int) " +
                "(assert (and (>= x 1) (<= x 4) (>= y 1) (<= y 4) " +
                "(or (= (* x x) (* 2 (* y y))) (= (+ (* x x) (* y y)) 3)) (or (>= z 0) (<= z (- 1)))))",
        ).integerSource()
        assertIs<OpenTheoryResult.Unsat>(
            OpenTheoryPipeline.execute(unsatSource.pipelineRequest(), engine = FiniteEngine.BACKTRACK).result,
        )
    }

    @Test
    fun `branch and bound with shared clauses finds witness on multi Boolean nonlinear integer sat`() {
        val satSource = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const y Int) (declare-const b Bool) " +
                "(assert (or (and b (= (* x x) 2)) (and (not b) (= (* x y) 6) (>= x 2) (<= x 3))))",
        ).integerSource()
        val witness = assertIs<OpenTheoryResult.Sat>(
            OpenTheoryPipeline.execute(satSource.pipelineRequest(), engine = FiniteEngine.BACKTRACK).result,
        ).assignment
        assertEquals(parseBigInt("6"), parseBigInt(witness.intValue(0)) * parseBigInt(witness.intValue(1)))
    }

    @Test
    fun `equational conflict prefers real atom rejection over integer gap stepping`() {
        fun runGapVsAtom(upper: Long): Long {
            val x0 = Polynomial.variable(0)
            val x1 = Polynomial.variable(1)
            val bound = Polynomial.constant(BigFraction.ofLong(upper))
            val atoms = listOf(
                PolynomialAtom(x0, PolynomialRelation.GE),
                PolynomialAtom(arithmetic.subtract(x0, bound), PolynomialRelation.LE),
                PolynomialAtom(
                    arithmetic.subtract(
                        arithmetic.power(x0, 2),
                        Polynomial.constant(BigFraction.ofLong(upper * upper)),
                    ),
                    PolynomialRelation.LE,
                ),
                PolynomialAtom(
                    arithmetic.subtract(arithmetic.scale(x1, BigFraction.ofLong(2)), x0),
                    PolynomialRelation.EQ,
                ),
                PolynomialAtom(arithmetic.subtract(x1, bound), PolynomialRelation.GE),
            )
            val formula = PolynomialFormula.conjunction(atoms, arithmetic)
            val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
            val work = QfNraWork(QfNraParams())
            val searchArith = PolynomialArithmetic(work)

            val outcome = prepareSingleCellCadSearch(
                formula, region, 2, searchArith, AlgebraicArithmetic(searchArith), work, emptyMap(),
                integerCoordinates = setOf(0, 1),
            ).complete()

            assertNull(outcome.point)
            return work.projectedPolynomials
        }

        val smallProj = runGapVsAtom(20L)
        assertTrue(smallProj > 0L)
        assertEquals(smallProj, runGapVsAtom(200L))
    }
}
