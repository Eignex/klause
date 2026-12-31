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
import com.eignex.klause.util.complete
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

    @Test
    fun `shared theory clauses prune repeated Boolean regions across queries`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x0 Real) (declare-const x1 Real) (declare-const x2 Real) " +
                "(assert (and (> x0 0) (or (= x1 (+ x0 1)) (= x1 (+ x0 2))) (= (* x0 x1) 5) " +
                "(or (>= x2 0) (<= x2 0))))",
        )
        val integers = setOf(0, 1, 2)
        val params = QfNraParams(witnessWork = 0L)
        val shared = PolynomialLearnedClauseStore(integers)

        val first = runQuery(source, params, PolynomialCondition(), integers, shared)
        assertIs<QfNraResult.Unsatisfiable>(first)
        assertTrue(shared.size > 0)

        val tightened = PolynomialCondition(lower = mapOf(2 to BigFraction.ONE))
        val secondWithShared = runQuery(source, params, tightened, integers, shared)
        val secondWithoutShared = runQuery(source, params, tightened, integers, null)

        val sharedUnsat = assertIs<QfNraResult.Unsatisfiable>(secondWithShared)
        val freshUnsat = assertIs<QfNraResult.Unsatisfiable>(secondWithoutShared)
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
        val params = QfNraParams(witnessWork = 0L)
        val shared = PolynomialLearnedClauseStore(integers)

        val zeroBranch = PolynomialCondition(
            lower = mapOf(0 to BigFraction.ZERO),
            upper = mapOf(0 to BigFraction.ZERO),
        )
        assertIs<QfNraResult.Unsatisfiable>(runQuery(source, params, zeroBranch, integers, shared))

        val twoBranch = PolynomialCondition(
            lower = mapOf(0 to BigFraction.ofLong(2)),
            upper = mapOf(0 to BigFraction.ofLong(2)),
        )
        val sat = assertIs<QfNraResult.Satisfiable>(runQuery(source, params, twoBranch, integers, shared))
        assertEquals(BigFraction.ofLong(2), sat.assignment.realValue(0).rational)
        assertEquals(BigFraction.ofLong(3), sat.assignment.realValue(1).rational)
    }

    @Test
    fun `post reduction integer tightening refutes eliminated parity conflict without CAD projections`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x0 Real) (declare-const x1 Real) (declare-const x2 Real) " +
                "(assert (and (or (= x1 (* 2 x0)) (< x2 0)) (= x1 1) (>= x2 0)))",
        )
        val result = runQuery(source, QfNraParams(witnessWork = 0L), PolynomialCondition(), setOf(0, 1, 2), null)

        val unsat = assertIs<QfNraResult.Unsatisfiable>(result)
        assertEquals(0L, unsat.stats.projectedPolynomials)
    }

    @Test
    fun `post reduction exact LP refutes linearized bilinear conflict without CAD projections`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x0 Real) (declare-const x1 Real) (declare-const x2 Real) (declare-const x3 Real) " +
                "(assert (and (or (= x0 1) (< x3 0)) (>= x3 0) " +
                "(<= (+ (* x0 x1) (* x0 x2)) 1) (>= x1 2) (>= x2 0)))",
        )
        val result = runQuery(source, QfNraParams(witnessWork = 0L), PolynomialCondition(), setOf(0, 1, 2, 3), null)

        val unsat = assertIs<QfNraResult.Unsatisfiable>(result)
        assertEquals(0L, unsat.stats.projectedPolynomials)
    }

    @Test
    fun `forward checking refutes root univariate integer conflict without lifting`() {
        val x0 = Polynomial.variable(0)
        val x1 = Polynomial.variable(1)
        val x2 = Polynomial.variable(2)
        val x3 = Polynomial.variable(3)
        // High-degree chain puts x0..x2 below x3; x3 has a pure univariate integer contradiction (2*x3 = 1).
        val atoms = listOf(
            PolynomialAtom(arithmetic.subtract(arithmetic.power(x0, 3), Polynomial.ONE), PolynomialRelation.GE),
            PolynomialAtom(arithmetic.subtract(arithmetic.power(x1, 3), x0), PolynomialRelation.GE),
            PolynomialAtom(arithmetic.subtract(arithmetic.power(x2, 2), x1), PolynomialRelation.GE),
            PolynomialAtom(arithmetic.add(x2, x3), PolynomialRelation.GE),
            PolynomialAtom(
                arithmetic.subtract(arithmetic.scale(x3, BigFraction.ofLong(2)), Polynomial.ONE),
                PolynomialRelation.EQ,
            ),
        )
        val formula = PolynomialFormula.conjunction(atoms, arithmetic)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
        val work = QfNraWork(QfNraParams())
        val searchArith = PolynomialArithmetic(work)

        val outcome = prepareSingleCellCadSearch(
            formula = formula,
            region = region,
            realCount = 4,
            arithmetic = searchArith,
            algebraic = AlgebraicArithmetic(searchArith),
            work = work,
            fixed = emptyMap(),
            integerCoordinates = setOf(0, 1, 2, 3),
        ).complete()

        assertNull(outcome.point)
        assertEquals(0L, work.liftedCells)
        assertEquals(0L, work.projectedPolynomials)
    }

    @Test
    fun `forward checking catches nullification at assigning level before lifting intermediate variables`() {
        fun runChain(intermediates: Int): Long {
            val total = intermediates + 2
            val x0 = Polynomial.variable(0)
            val xTop = Polynomial.variable(total - 1)
            val atoms = ArrayList<PolynomialAtom>(total)
            atoms.add(
                PolynomialAtom(
                    arithmetic.subtract(arithmetic.power(x0, 4), Polynomial.constant(BigFraction.ofLong(16))),
                    PolynomialRelation.LE,
                ),
            )
            for (i in 1..intermediates) {
                val xi = Polynomial.variable(i)
                val prev = Polynomial.variable(i - 1)
                val deg = if (i < intermediates) 3 else 2
                atoms.add(PolynomialAtom(arithmetic.subtract(arithmetic.power(xi, deg), prev), PolynomialRelation.GE))
            }
            atoms.add(
                PolynomialAtom(
                    arithmetic.subtract(arithmetic.multiply(x0, xTop), Polynomial.ONE),
                    PolynomialRelation.GE,
                ),
            )
            val formula = PolynomialFormula.conjunction(atoms, arithmetic)
            val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
            val work = QfNraWork(QfNraParams())
            val searchArith = PolynomialArithmetic(work)
            val searchAlg = AlgebraicArithmetic(searchArith)

            val outcome = prepareSingleCellCadSearch(
                formula = formula,
                region = region,
                realCount = total,
                arithmetic = searchArith,
                algebraic = searchAlg,
                work = work,
                fixed = emptyMap(),
            ).complete()

            val point = assertNotNull(outcome.point)
            for (atom in atoms) assertTrue(atom.holds(searchAlg.signAt(atom.polynomial, point)))
            return work.liftedCells
        }

        val shortIntermediates = 3
        val longIntermediates = 8
        val shortLifts = runChain(intermediates = shortIntermediates)
        val longLifts = runChain(intermediates = longIntermediates)

        assertTrue(longLifts - shortLifts <= (longIntermediates - shortIntermediates).toLong())
    }

    @Test
    fun `forward checking preserves vanishing leading coefficient soundness on satisfiable multi level systems`() {
        // Multi-level variant of the vanishing leading coefficient pattern: (a^3 - b)*d + c < 0 with an intermediate
        // variable m between (a, b, c) and d so forward checking triggers directly on d.
        val source = SmtLibPolynomial.parse(
            "(declare-const a Real) (declare-const b Real) (declare-const c Real) " +
                "(declare-const m Real) (declare-const d Real) " +
                "(assert (>= (+ (- (+ c (* a b b)) (* a a a)) b) 0)) " +
                "(assert (< (+ (* (- (* a a a) b) d) c) 0)) " +
                "(assert (<= (* (- (* a a a) b) (- (* a a a) b)) 0)) " +
                "(assert (<= (* c c) 9)) " +
                "(assert (<= (* a a) 4)) " +
                "(assert (and (>= (* m m) 1) (<= (* m m) 4)))",
        )

        val assignment = source.satisfyingAssignment(QfNraParams(witnessWork = 0L))
        val a = assignment.realValue(0)
        val b = assignment.realValue(1)
        val c = assignment.realValue(2)
        val a3 = algebraic.multiply(algebraic.multiply(a, a), a)
        assertEquals(0, algebraic.compare(a3, b))
        assertTrue(algebraic.sign(c) < 0)
    }

    @Test
    fun `branch and bound with shared clauses proves multi Boolean nonlinear integer unsat`() {
        val unsatSource = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const y Int) (declare-const z Int) " +
                "(assert (and (>= x 1) (<= x 4) (>= y 1) (<= y 4) " +
                "(or (= (* x x) (* 2 (* y y))) (= (+ (* x x) (* y y)) 3)) " +
                "(or (>= z 0) (<= z (- 1)))))",
        ).integerSource()
        val unsatExec = OpenTheoryPipeline.execute(unsatSource.pipelineRequest(), engine = FiniteEngine.BACKTRACK)
        assertIs<OpenTheoryResult.Unsat>(unsatExec.result)
    }

    @Test
    fun `branch and bound with shared clauses finds witness on multi Boolean nonlinear integer sat`() {
        val satSource = SmtLibPolynomial.parse(
            "(declare-const x Int) (declare-const y Int) (declare-const b Bool) " +
                "(assert (or (and b (= (* x x) 2)) (and (not b) (= (* x y) 6) (>= x 2) (<= x 3))))",
        ).integerSource()
        val satExec = OpenTheoryPipeline.execute(satSource.pipelineRequest(), engine = FiniteEngine.BACKTRACK)
        val witness = assertIs<OpenTheoryResult.Sat>(satExec.result).assignment
        val xv = parseBigInt(witness.intValue(0))
        val yv = parseBigInt(witness.intValue(1))
        assertEquals(parseBigInt("6"), xv * yv)
    }

    @Test
    fun `equational conflict prefers real atom rejection over integer gap stepping`() {
        fun runGapVsAtom(upper: Long): Long {
            val x0 = Polynomial.variable(0)
            val x1 = Polynomial.variable(1)
            val bound = Polynomial.constant(BigFraction.ofLong(upper))
            val boundSq = Polynomial.constant(BigFraction.ofLong(upper * upper))
            val lowerX1 = Polynomial.constant(BigFraction.ofLong(upper))
            val atoms = listOf(
                PolynomialAtom(x0, PolynomialRelation.GE),
                PolynomialAtom(arithmetic.subtract(x0, bound), PolynomialRelation.LE),
                PolynomialAtom(arithmetic.subtract(arithmetic.power(x0, 2), boundSq), PolynomialRelation.LE),
                PolynomialAtom(
                    arithmetic.subtract(arithmetic.scale(x1, BigFraction.ofLong(2)), x0),
                    PolynomialRelation.EQ,
                ),
                PolynomialAtom(arithmetic.subtract(x1, lowerX1), PolynomialRelation.GE),
            )
            val formula = PolynomialFormula.conjunction(atoms, arithmetic)
            val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
            val work = QfNraWork(QfNraParams())
            val searchArith = PolynomialArithmetic(work)

            val outcome = prepareSingleCellCadSearch(
                formula = formula,
                region = region,
                realCount = 2,
                arithmetic = searchArith,
                algebraic = AlgebraicArithmetic(searchArith),
                work = work,
                fixed = emptyMap(),
                integerCoordinates = setOf(0, 1),
            ).complete()

            assertNull(outcome.point)
            return work.projectedPolynomials
        }

        val smallProj = runGapVsAtom(upper = 20L)
        val largeProj = runGapVsAtom(upper = 200L)
        assertTrue(smallProj > 0L)
        assertEquals(smallProj, largeProj)
    }

    private fun runQuery(
        source: SmtLibPolynomialProblem,
        params: QfNraParams,
        condition: PolynomialCondition,
        integers: Set<Int>,
        shared: PolynomialLearnedClauseStore?,
    ): QfNraResult = QfNraQuery(
        formula = source.formula,
        boolCount = source.boolCount,
        realCount = source.realCount,
        params = params,
        condition = condition,
        integerCoordinates = integers,
        sharedClauses = shared,
    ).use { query ->
        var done: QfNraResult? = null
        while (done == null) done = query.next()
        done
    }
}
