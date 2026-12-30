package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.exactInteger
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalPolynomial
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.complete
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PolynomialSingleCellSearchTest {
    private val algebraic = AlgebraicArithmetic()
    private val arithmetic = PolynomialArithmetic()

    @Test
    fun `a sample satisfies the predicates of both coordinates`() {
        val x = Polynomial.variable(0)
        val y = Polynomial.variable(1)
        val atoms = listOf(
            PolynomialAtom(arithmetic.subtract(arithmetic.power(x, 2), constant(2)), PolynomialRelation.EQ),
            PolynomialAtom(arithmetic.subtract(arithmetic.power(y, 2), x), PolynomialRelation.EQ),
            PolynomialAtom(y, PolynomialRelation.GT),
        )

        val point = assertNotNull(search(atoms).point)

        for (atom in atoms) assertTrue(atom.holds(algebraic.signAt(atom.polynomial, point)))
    }

    @Test
    fun `a predicate of constant sign refutes a region`() {
        val x = Polynomial.variable(0)
        val y = Polynomial.variable(1)
        val atoms = listOf(
            PolynomialAtom(arithmetic.subtract(arithmetic.power(x, 2), constant(2)), PolynomialRelation.EQ),
            PolynomialAtom(arithmetic.add(arithmetic.power(y, 2), constant(1)), PolynomialRelation.LT),
        )

        assertNull(search(atoms).point)
    }

    @Test
    fun `nullification on a section refutes an inconsistent bilinear system with exact core`() {
        val source = unprobedSource("(assert (and (= (* x0 x1) 0) (= (* x0 x2) 1) (= (* x1 x2) 1)))")

        val result = source.solve(QfNraParams(maximumWork = 100_000L))

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `nullification on a positive dimensional base preserves feasible sectors and refutes strict failure`() {
        val sat = unprobedSource(
            "(assert (and (= (* x0 x0) 0) (= (* x0 x1 x2) 0) (> x1 1) (> x2 1)))",
        ).satisfyingAssignment()
        assertEquals(0, algebraic.sign(sat.realValue(0)))
        assertTrue(algebraic.compare(sat.realValue(1), algebraic.rational(BigFraction.ONE)) > 0)
        assertTrue(algebraic.compare(sat.realValue(2), algebraic.rational(BigFraction.ONE)) > 0)

        val unsat = unprobedSource("(assert (and (= (* x0 x0) 0) (> (* x0 x1) 0)))").solve()
        assertIs<QfNraResult.Unsatisfiable>(unsat)
    }

    @Test
    fun `vanishing leading coefficient preserves lower degree root and rejects missing root`() {
        val sat = unprobedSource(
            "(assert (and (= (* x0 x0) 0) (= (+ (* x0 x1 x1) x1 (- 1)) 0)))",
        ).satisfyingAssignment()
        assertEquals(0, algebraic.sign(sat.realValue(0)))
        assertEquals(BigFraction.ONE, sat.realValue(1).rational)

        val unsat = unprobedSource(
            "(assert (and (= (* x0 x0) 0) (= (+ (* x0 x1 x1) 1) 0)))",
        ).solve()
        assertIs<QfNraResult.Unsatisfiable>(unsat)
    }

    @Test
    fun `tangent curves and multiple roots preserve exact delineability across singular points`() {
        // y^3 - 3*x*y + 2 = 0 has a double root y = 1 at x = 1 (discriminant 108*(x^3 - 1) vanishes at x = 1).
        val singularSat = unprobedSource(
            "(assert (and (= (+ (* x1 x1 x1) (- (* 3 x0 x1)) 2) 0) (= x0 1) (> x1 0)))",
        ).satisfyingAssignment()
        assertEquals(BigFraction.ONE, singularSat.realValue(0).rational)
        assertEquals(BigFraction.ONE, singularSat.realValue(1).rational)

        val singularUnsat = unprobedSource(
            "(assert (and (= (+ (* x1 x1 x1) (- (* 3 x0 x1)) 2) 0) (= x0 1) (> x1 1)))",
        ).solve()
        assertIs<QfNraResult.Unsatisfiable>(singularUnsat)

        // Tangent parabola and line meet only at (1, 1); excluding x = 1 must be UNSAT while weak bounds hit (1, 1).
        val tangentPoint = unprobedSource(
            "(assert (and (>= x1 (* x0 x0)) (<= x1 (- (* 2 x0) 1))))",
        ).satisfyingAssignment()
        assertEquals(BigFraction.ONE, tangentPoint.realValue(0).rational)
        assertEquals(BigFraction.ONE, tangentPoint.realValue(1).rational)

        val tangentExcluded = unprobedSource(
            "(assert (and (>= x1 (* x0 x0)) (<= x1 (- (* 2 x0) 1)) (distinct x0 1)))",
        ).solve()
        assertIs<QfNraResult.Unsatisfiable>(tangentExcluded)
    }

    @Test
    fun `triple root curve lifts exact irrational section and refutes strict exclusion`() {
        val sat = unprobedSource(
            "(assert (and (= (* (- x1 x0) (- x1 x0) (- x1 x0)) 0) (= (* x0 x0) 2) (> x0 0)))",
        ).satisfyingAssignment()
        assertEquals(0, algebraic.compare(sat.realValue(0), sat.realValue(1)))
        assertEquals(0, algebraic.signAt(RationalPolynomial.of(-2, 0, 1), sat.realValue(1)))
        assertTrue(algebraic.sign(sat.realValue(1)) > 0)

        val unsat = unprobedSource(
            "(assert (and (= (* (- x1 x0) (- x1 x0) (- x1 x0)) 0) (distinct x1 x0)))",
        ).solve()
        assertIs<QfNraResult.Unsatisfiable>(unsat)
    }

    @Test
    fun `strict weak and disequality boundaries handle coincident algebraic endpoints`() {
        val sat = unprobedSource(
            "(assert (and (= (* x0 x0) 2) (> x0 0) (<= x1 x0) (>= x1 x0)))",
        ).satisfyingAssignment()
        assertEquals(0, algebraic.compare(sat.realValue(0), sat.realValue(1)))

        val unsatDiseq = unprobedSource(
            "(assert (and (= (* x0 x0) 2) (> x0 0) (<= x1 x0) (>= x1 x0) (distinct x1 x0)))",
        ).solve()
        assertIs<QfNraResult.Unsatisfiable>(unsatDiseq)

        val unsatStrict = unprobedSource(
            "(assert (and (= (* x0 x0) 2) (> x0 0) (< x1 x0) (>= x1 x0)))",
        ).solve()
        assertIs<QfNraResult.Unsatisfiable>(unsatStrict)

        // Narrow open sector strictly between two irrational curves must yield an exact interior rational.
        val narrow = unprobedSource(
            "(assert (and (= (* x0 x0) 2) (> x0 0) (> x1 x0) (< (* 1000 (- x1 x0)) 1)))",
        ).satisfyingAssignment()
        assertTrue(algebraic.compare(narrow.realValue(1), narrow.realValue(0)) > 0)
        val diff = algebraic.subtract(narrow.realValue(1), narrow.realValue(0))
        assertTrue(algebraic.compare(diff, algebraic.rational(BigFraction.ofLong(1000).reciprocal())) < 0)
    }

    @Test
    fun `conflict driven cell learning backjumps across irrelevant intermediate variables`() {
        // Single connected component over 12 variables: x0..x10 form a satisfiable nonlinear chain, while x0 and x11
        // form an unsatisfiable coupled system (x0^2 + x11^2 = 1 and x0*x11 = 1). Single-cell CAD jumps directly
        // from x11 back to x0, skipping x1..x10 instead of enumerating their Cartesian CAD cells.
        val chain = (1..10).joinToString(" ") { i ->
            "(>= (+ (* x$i x$i) (* x${i - 1} x${i - 1})) 1) (<= (* x$i x$i) 9)"
        }
        val source = unprobedSource(
            "(assert (and $chain (>= (+ (* x10 x10) (* x11 x11)) 0) (= (+ (* x0 x0) (* x11 x11)) 1) (= (* x0 x11) 1)))",
        )

        val result = source.solve(QfNraParams(maximumWork = 250_000L))

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `sparse thirty seven real coupled martingale conflict refutes within bounded work`() {
        // Models the sparse 37-real nonnegative bilinear/quadratic shape of geom_offspring_0.5_PRAY.
        val count = 37
        val decls = (0 until count).joinToString(" ") { "(declare-const x$it Real)" }
        val nonneg = (0 until count).joinToString(" ") { "(>= x$it 0)" }
        val chain = (0 until count - 2).joinToString(" ") { i ->
            "(>= (+ (* x$i x${i + 1}) x${i + 1}) (/ 1 4))"
        }
        // Coupled nonlinear contradiction on (x35, x36) linked into the same connected component via x34.
        val conflict = "(= (+ (* x35 x35) (* x36 x36)) 1) (= (* x35 x36) 1) (>= (+ (* x34 x35) x36) 0)"
        val problem = SmtLibPolynomial.parse("$decls (assert (and $nonneg $chain $conflict))")

        val result = problem.solve(QfNraParams(maximumWork = 500_000L, witnessWork = 0L))

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `single cell conflict core excludes irrelevant satisfiable atoms and remains unsatisfiable`() {
        val arithmetic = PolynomialArithmetic()
        val x = Polynomial.variable(0)
        val y = Polynomial.variable(1)
        val z = Polynomial.variable(2)
        val w = Polynomial.variable(3)
        val one = Polynomial.ONE
        // Atoms 0 and 1 are mutually unsatisfiable (x^2 + y^2 = 1 and x*y = 1); atoms 2 and 3 are irrelevant.
        val atoms = listOf(
            PolynomialAtom(
                arithmetic.subtract(arithmetic.add(arithmetic.power(x, 2), arithmetic.power(y, 2)), one),
                PolynomialRelation.EQ,
            ),
            PolynomialAtom(arithmetic.subtract(arithmetic.multiply(x, y), one), PolynomialRelation.EQ),
            PolynomialAtom(arithmetic.subtract(arithmetic.power(z, 2), Polynomial.constant(BigFraction.ofLong(2))),
                PolynomialRelation.LE),
            PolynomialAtom(arithmetic.add(arithmetic.power(w, 2), one), PolynomialRelation.GT),
        )
        val formula = PolynomialFormula.conjunction(atoms, arithmetic)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
        val work = QfNraWork(QfNraParams())
        val searchArithmetic = PolynomialArithmetic(work)
        val searchAlgebraic = AlgebraicArithmetic(searchArithmetic)
        val cursor = prepareSingleCellCadSearch(
            formula, region, 4, searchArithmetic, searchAlgebraic, work, emptyMap(),
        )
        var outcome: PolynomialSingleCellSearch? = null
        while (outcome == null) outcome = cursor.next()

        assertNull(outcome.point)
        val core = assertNotNull(outcome.conflictCoreAtoms)
        assertEquals(setOf(0, 1), core.toSet())
    }

    @Test
    fun `cooperative cancellation charges work and withholds incomplete refutations`() {
        val source = unprobedSource("(assert (and (= (+ (* x0 x0) (* x1 x1)) 1) (= (* x0 x1) 1)))")
        val complete = assertIs<QfNraResult.Unsatisfiable>(source.solve())
        val limit = complete.stats.workSpent / 2
        var spent = 0L
        val control = ExecutionControl({ spent >= limit }, WorkMeter { spent += it })

        val stopped = source.solve(QfNraParams(cancellation = control))

        val unknown = assertIs<QfNraResult.Unknown>(stopped)
        assertEquals(QfNraReason.Interrupted, unknown.reason)
    }

    @Test
    fun `shared subresultant cache retains single cell projections across repeated queries`() {
        val source = unprobedSource("(assert (and (= (+ (* x0 x0) (* x1 x1)) 1) (= (* x0 x1) 1)))")
        val cache = ProjectionSubresultantCache()
        fun runOnce(): QfNraResult = QfNraQuery(
            source.formula,
            source.boolCount,
            source.realCount,
            QfNraParams(witnessWork = 0L),
            PolynomialCondition(),
            sharedSubresultantCache = cache,
        ).use { q ->
            var r: QfNraResult? = null
            while (r == null) r = q.next()
            r
        }

        assertIs<QfNraResult.Unsatisfiable>(runOnce())
        val cachedAfterFirst = cache.size
        assertTrue(cachedAfterFirst > 0)
        assertIs<QfNraResult.Unsatisfiable>(runOnce())
        assertEquals(cachedAfterFirst, cache.size)
    }

    @Test
    fun `single cell sampling picks an integer endpoint on a closed unit interval`() {
        val sat = unprobedSource(
            "(assert (and (= (* x1 x1) 2) (>= x0 32768) (<= x0 32769)))",
        ).satisfyingAssignment()

        assertNotNull(algebraic.exactInteger(sat.realValue(0)))
    }

    @Test
    fun `single cell sampling avoids premature half when integers are feasible`() {
        val sat = unprobedSource(
            "(assert (and (> x0 0) (distinct x0 1) (<= x0 10)))",
        ).satisfyingAssignment()

        assertNotNull(algebraic.exactInteger(sat.realValue(0)))
    }

    @Test
    fun `single cell sampling prefers an integer gap over an earlier fractional gap`() {
        val sat = unprobedSource(
            "(assert (and (> (* 10 x0) 1) (>= (* (- (* 5 x0) 1) (- x0 2)) 0) (< x0 5)))",
        ).satisfyingAssignment()

        assertNotNull(algebraic.exactInteger(sat.realValue(0)))
    }

    @Test
    fun `integer gap exclusion should refute bounded integer empty real strip`() {
        val source = unprobedSource(
            "(assert (and (>= x0 1) (<= x0 4) (>= x1 1) (<= x1 4) (= (* x0 x0) (* 2 (* x1 x1)))))",
        )
        val result = QfNraQuery(
            source.formula,
            source.boolCount,
            source.realCount,
            QfNraParams(witnessWork = 0L),
            PolynomialCondition(),
            integerCoordinates = setOf(0, 1),
        ).use { query ->
            var done: QfNraResult? = null
            while (done == null) done = query.next()
            done
        }

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `integer gap exclusion should jump across non integral range to find integer witness`() {
        val arithmetic = PolynomialArithmetic()
        val x0 = Polynomial.variable(0)
        val x1 = Polynomial.variable(1)
        val hundred = Polynomial.constant(BigFraction.ofLong(100))
        val fifty = Polynomial.constant(BigFraction.ofLong(50))
        val atoms = listOf(
            PolynomialAtom(x0, PolynomialRelation.GE),
            PolynomialAtom(arithmetic.subtract(x0, hundred), PolynomialRelation.LE),
            PolynomialAtom(
                arithmetic.subtract(arithmetic.multiply(hundred, x1), arithmetic.subtract(x0, fifty)),
                PolynomialRelation.EQ,
            ),
        )
        val formula = PolynomialFormula.conjunction(atoms, arithmetic)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
        val work = QfNraWork(QfNraParams())
        val searchArithmetic = PolynomialArithmetic(work)
        val searchAlgebraic = AlgebraicArithmetic(searchArithmetic)
        val cursor = prepareSingleCellCadSearch(
            formula,
            region,
            2,
            searchArithmetic,
            searchAlgebraic,
            work,
            emptyMap(),
            integerCoordinates = setOf(0, 1),
        )
        var outcome: PolynomialSingleCellSearch? = null
        while (outcome == null) outcome = cursor.next()

        val point = assertNotNull(outcome.point)
        assertEquals(BigFraction.ofLong(50), point[0]?.rational)
        assertEquals(BigFraction.ZERO, point[1]?.rational)
    }

    @Test
    fun `repeated independent components across Boolean regions reuse cached component outcomes`() {
        val shared = "(>= (+ (* x0 x0) (* x1 x1)) 5) (<= (+ (* x0 x0) (* x1 x1)) 6)"
        val fewRegions = unprobedSource(
            "(assert (and $shared " +
                "(or (and (>= x2 1) (<= x2 2) (>= x2 3)) " +
                "(and (>= x2 4) (<= x2 5) (>= x2 6)))))",
        ).solve()
        val manyRegions = unprobedSource(
            "(assert (and $shared " +
                "(or (and (>= x2 1) (<= x2 2) (>= x2 3)) " +
                "(and (>= x2 4) (<= x2 5) (>= x2 6)) " +
                "(and (>= x2 7) (<= x2 8) (>= x2 9)) " +
                "(and (>= x2 10) (<= x2 11) (>= x2 12)))))",
        ).solve()

        val fewUnsat = assertIs<QfNraResult.Unsatisfiable>(fewRegions)
        val manyUnsat = assertIs<QfNraResult.Unsatisfiable>(manyRegions)
        val fewLifted = assertNotNull(fewUnsat.stats.liftedCells)
        val manyLifted = assertNotNull(manyUnsat.stats.liftedCells)
        assertTrue(fewLifted > 0L)
        assertEquals(fewLifted, manyLifted)
    }

    @Test
    fun `conflict core survives integer tightening and affine reduction across Boolean splits`() {
        val core = "(> x0 0) (or (= x1 (+ x0 1)) (= x1 (+ x0 2))) (= (* x0 x1) 5)"
        val twoSource = unprobedSource("(assert (and $core (or (>= (+ x0 x2) 0) (>= (- x2 x0) 0))))")
        val fourSource = unprobedSource(
            "(assert (and $core (or (>= (+ x0 x2) 0) (>= (- x2 x0) 0)) " +
                "(or (>= (+ x0 x3) 0) (>= (- x3 x0) 0))))",
        )
        val params = QfNraParams(witnessWork = 0)
        val twoQuery = QfNraQuery(
            twoSource.formula, twoSource.boolCount, twoSource.realCount, params, PolynomialCondition(),
            integerCoordinates = setOf(0, 1, 2),
        )
        var twoBranches: QfNraResult? = null
        while (twoBranches == null) twoBranches = twoQuery.next()
        val fourQuery = QfNraQuery(
            fourSource.formula, fourSource.boolCount, fourSource.realCount, params, PolynomialCondition(),
            integerCoordinates = setOf(0, 1, 2, 3),
        )
        var fourBranches: QfNraResult? = null
        while (fourBranches == null) fourBranches = fourQuery.next()

        val twoUnsat = assertIs<QfNraResult.Unsatisfiable>(twoBranches)
        val fourUnsat = assertIs<QfNraResult.Unsatisfiable>(fourBranches)
        val twoRegions = assertNotNull(twoUnsat.stats.booleanTheoryRegions)
        val fourRegions = assertNotNull(fourUnsat.stats.booleanTheoryRegions)
        assertTrue(twoRegions > 0L)
        assertEquals(twoRegions, fourRegions)
    }

    @Test
    fun `quadratic discriminant projection isolates feasible region below vanishing leading coefficient boundary`() {
        // (x0 + 1)*x1^2 + 2*x1 + 1 < 0 with -1 < x0 <= 1 and x0^3 + 2 > 0 (keeps x0 at level 0 under Brown's order):
        // infeasible at x0 = 0 and x0 = 1, feasible on (-1, 0) where disc = -4*x0 > 0; dropping disc falsely refutes.
        val x0 = Polynomial.variable(0)
        val x1 = Polynomial.variable(1)
        val lead = arithmetic.add(x0, Polynomial.ONE)
        val quad = arithmetic.add(
            arithmetic.add(
                arithmetic.multiply(lead, arithmetic.power(x1, 2)),
                arithmetic.multiply(constant(2), x1),
            ),
            Polynomial.ONE,
        )
        val atoms = listOf(
            PolynomialAtom(arithmetic.add(x0, Polynomial.ONE), PolynomialRelation.GT),
            PolynomialAtom(arithmetic.subtract(Polynomial.ONE, x0), PolynomialRelation.GE),
            PolynomialAtom(arithmetic.add(arithmetic.power(x0, 3), constant(2)), PolynomialRelation.GT),
            PolynomialAtom(quad, PolynomialRelation.LT),
        )
        val formula = PolynomialFormula.conjunction(atoms, arithmetic)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
        val work = QfNraWork(QfNraParams())
        val searchArithmetic = PolynomialArithmetic(work)
        val searchAlgebraic = AlgebraicArithmetic(searchArithmetic)

        val outcome = prepareSingleCellCadSearch(
            formula, region, 2, searchArithmetic, searchAlgebraic, work, emptyMap(),
        ).complete()

        val point = assertNotNull(outcome.point)
        assertTrue(work.projectedPolynomials > 0L)
        assertTrue(searchAlgebraic.sign(assertNotNull(point[0])) < 0)
        for (atom in atoms) assertTrue(atom.holds(searchAlgebraic.signAt(atom.polynomial, point)))
    }

    @Test
    fun `quadratic discriminant division refutes positive quadratic with non monomial leading coefficient`() {
        val x0 = Polynomial.variable(0)
        val x1 = Polynomial.variable(1)
        val lead = arithmetic.add(arithmetic.power(x0, 4), Polynomial.ONE)
        val quad = arithmetic.add(
            arithmetic.add(arithmetic.multiply(lead, arithmetic.power(x1, 2)), x1),
            Polynomial.ONE,
        )
        val atoms = listOf(PolynomialAtom(quad, PolynomialRelation.LE))
        val formula = PolynomialFormula.conjunction(atoms, arithmetic)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
        val work = QfNraWork(QfNraParams())
        val searchArithmetic = PolynomialArithmetic(work)

        val outcome = prepareSingleCellCadSearch(
            formula, region, 2, searchArithmetic, AlgebraicArithmetic(searchArithmetic), work, emptyMap(),
        ).complete()

        assertNull(outcome.point)
        assertTrue(work.projectedPolynomials > 0L)
    }

    @Test
    fun `section projection omits redundant leading coefficient when resultant is nonzero`() {
        // maxDeg(x0) = 2 > maxDeg(x1) = 1 places x0 at level 0 and x1 at level 1 under Brown's order.
        // At x0 = 0, x1 = x0 + 1 fails both inequalities; (x0^2 - 4)*x1 - 5 has ldcf root 2 strictly inside (-inf, r),
        // so omitting ldcf when res != 0 matches the constant-lead projection and lifted-cell counts.
        val x0 = Polynomial.variable(0)
        val x1 = Polynomial.variable(1)
        val x0Sq = arithmetic.power(x0, 2)
        val eq = PolynomialAtom(arithmetic.subtract(x1, arithmetic.add(x0, Polynomial.ONE)), PolynomialRelation.EQ)
        val nonNeg = PolynomialAtom(x0, PolynomialRelation.GE)
        val vanishingLead = PolynomialAtom(
            arithmetic.subtract(
                arithmetic.multiply(arithmetic.subtract(x0Sq, constant(4)), x1),
                constant(5),
            ),
            PolynomialRelation.GT,
        )
        val constantLead = PolynomialAtom(
            arithmetic.subtract(arithmetic.add(x1, x0Sq), constant(10)),
            PolynomialRelation.GT,
        )

        fun runDirect(atoms: List<PolynomialAtom>): Pair<PolynomialSingleCellSearch, QfNraWork> {
            val formula = PolynomialFormula.conjunction(atoms, arithmetic)
            val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
            val work = QfNraWork(QfNraParams())
            val searchArithmetic = PolynomialArithmetic(work)
            val searchAlgebraic = AlgebraicArithmetic(searchArithmetic)
            val outcome = prepareSingleCellCadSearch(
                formula, region, 2, searchArithmetic, searchAlgebraic, work, emptyMap(),
            ).complete()
            val point = assertNotNull(outcome.point)
            for (atom in atoms) assertTrue(atom.holds(searchAlgebraic.signAt(atom.polynomial, point)))
            return outcome to work
        }

        val (_, vanishingWork) = runDirect(listOf(nonNeg, eq, vanishingLead))
        val (_, constantWork) = runDirect(listOf(nonNeg, eq, constantLead))

        assertTrue(vanishingWork.projectedPolynomials > 0L)
        assertEquals(constantWork.projectedPolynomials, vanishingWork.projectedPolynomials)
        assertEquals(constantWork.liftedCells, vanishingWork.liftedCells)
    }

    @Test
    fun `section projection without redundant leading coefficient refutes coupled conflict`() {
        val x0 = Polynomial.variable(0)
        val x1 = Polynomial.variable(1)
        val circle = arithmetic.subtract(
            arithmetic.add(arithmetic.power(x0, 2), arithmetic.power(x1, 2)),
            Polynomial.ONE,
        )
        val bound = arithmetic.subtract(
            arithmetic.add(
                arithmetic.multiply(x0, arithmetic.power(x1, 2)),
                arithmetic.power(x0, 2),
            ),
            constant(3),
        )
        val atoms = listOf(
            PolynomialAtom(circle, PolynomialRelation.EQ),
            PolynomialAtom(bound, PolynomialRelation.GT),
        )
        val formula = PolynomialFormula.conjunction(atoms, arithmetic)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
        val work = QfNraWork(QfNraParams())
        val searchArithmetic = PolynomialArithmetic(work)

        val outcome = prepareSingleCellCadSearch(
            formula, region, 2, searchArithmetic, AlgebraicArithmetic(searchArithmetic), work, emptyMap(),
        ).complete()

        assertNull(outcome.point)
        assertTrue(work.projectedPolynomials > 0L)
    }

    @Test
    fun `multi level guard tower reuse refutes coupled three variable system`() {
        val x0 = Polynomial.variable(0)
        val x1 = Polynomial.variable(1)
        val x2 = Polynomial.variable(2)
        val sphere = arithmetic.subtract(
            arithmetic.add(arithmetic.add(arithmetic.power(x0, 2), arithmetic.power(x1, 2)), arithmetic.power(x2, 2)),
            Polynomial.ONE,
        )
        val plane = arithmetic.subtract(arithmetic.add(arithmetic.add(x0, x1), x2), constant(2))
        val atoms = listOf(
            PolynomialAtom(sphere, PolynomialRelation.LE),
            PolynomialAtom(plane, PolynomialRelation.GE),
        )
        val formula = PolynomialFormula.conjunction(atoms, arithmetic)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
        val work = QfNraWork(QfNraParams())
        val searchArithmetic = PolynomialArithmetic(work)

        val outcome = prepareSingleCellCadSearch(
            formula, region, 3, searchArithmetic, AlgebraicArithmetic(searchArithmetic), work, emptyMap(),
        ).complete()

        assertNull(outcome.point)
        assertTrue(work.projectedPolynomials > 0L)
    }

    @Test
    fun `multi level guard tower reuse finds witness after backtracking across three levels`() {
        val x0 = Polynomial.variable(0)
        val x1 = Polynomial.variable(1)
        val x2 = Polynomial.variable(2)
        val sphere = arithmetic.subtract(
            arithmetic.add(arithmetic.add(arithmetic.power(x0, 2), arithmetic.power(x1, 2)), arithmetic.power(x2, 2)),
            constant(4),
        )
        val plane = arithmetic.subtract(arithmetic.add(arithmetic.add(x0, x1), x2), constant(3))
        val atoms = listOf(
            PolynomialAtom(sphere, PolynomialRelation.LE),
            PolynomialAtom(plane, PolynomialRelation.GE),
        )
        val formula = PolynomialFormula.conjunction(atoms, arithmetic)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
        val work = QfNraWork(QfNraParams())
        val searchArithmetic = PolynomialArithmetic(work)
        val searchAlgebraic = AlgebraicArithmetic(searchArithmetic)

        val outcome = prepareSingleCellCadSearch(
            formula, region, 3, searchArithmetic, searchAlgebraic, work, emptyMap(),
        ).complete()

        val point = assertNotNull(outcome.point)
        assertTrue(work.projectedPolynomials > 0L)
        for (atom in atoms) assertTrue(atom.holds(searchAlgebraic.signAt(atom.polynomial, point)))
    }

    @Test
    fun `guard check validates lower delineability guard before higher dependent roots`() {
        // Single conjunction whose first branch (x0 = 1, x1 = 0, x2 = 0) conflicts at x3 and learns a level-2 cell
        // guarded by x0 > 0 and x1 in (-sqrt(x0), sqrt(x0)). Backtracking to x0 = -1 makes x1^2 - x0 root-free,
        // so ascending guard validation must reject the x0 > 0 guard before indexing x1^2 - x0 roots.
        val sat = unprobedSource(
            "(assert (and (>= x0 (- 2)) (<= x0 2) (distinct x0 0) (<= (* x0 x0) 4) " +
                "(<= (* 2 x1 x1) 1) (<= x2 0) (> x3 0) (< x3 (+ (* x1 x1) (- x0) x2))))",
        ).satisfyingAssignment()

        assertTrue(algebraic.sign(sat.realValue(0)) < 0)
    }

    @Test
    fun `guard section retains vanishing leading coefficients of matching reductum in real search`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const a Real) (declare-const b Real) (declare-const c Real) (declare-const d Real) " +
                "(assert (>= (+ (- (+ c (* a b b)) (* a a a)) b) 0)) " +
                "(assert (< (+ (* (- (* a a a) b) d) c) 0)) " +
                "(assert (<= (* (- (* a a a) b) (- (* a a a) b)) 0)) " +
                "(assert (<= (* c c) 9)) " +
                "(assert (<= (* a a) 4))",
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
    fun `guard section retains multiple vanishing leading coefficients on cubic degree drop`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const a Real) (declare-const b Real) (declare-const c Real) (declare-const d Real) " +
                "(assert (>= (+ (- (+ c (* a b b b) (* a b b)) (* a a a)) b) 0)) " +
                "(assert (< (+ (* (- (* a a a) b) d) c) 0)) " +
                "(assert (<= (* (- (* a a a) b) (- (* a a a) b)) 0)) " +
                "(assert (<= (* c c) 9)) " +
                "(assert (<= (* a a) 4))",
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
    fun `guard section retains vanishing leading coefficients under integer coordinates`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const a Real) (declare-const b Real) (declare-const c Real) (declare-const d Real) " +
                "(assert (>= (+ (- (+ c (* a b b)) (* a a a)) b) 0)) " +
                "(assert (<= (+ (* (- (* a a a) b) d) c) 0)) " +
                "(assert (distinct (+ (* (- (* a a a) b) d) c) 0)) " +
                "(assert (<= (* (- (* a a a) b) (- (* a a a) b)) 0)) " +
                "(assert (<= (* c c) 9)) " +
                "(assert (<= (* a a) 4))",
        )
        val result = QfNraQuery(
            source.formula,
            source.boolCount,
            source.realCount,
            QfNraParams(witnessWork = 0L),
            PolynomialCondition(),
            integerCoordinates = setOf(0, 1, 2, 3),
        ).use { query ->
            var done: QfNraResult? = null
            while (done == null) done = query.next()
            done
        }

        val assignment = assertIs<QfNraResult.Satisfiable>(result).assignment
        for (i in 0 until 4) assertNotNull(algebraic.exactInteger(assignment.realValue(i)))
        val a = assignment.realValue(0)
        val b = assignment.realValue(1)
        val a3 = algebraic.multiply(algebraic.multiply(a, a), a)
        assertEquals(0, algebraic.compare(a3, b))
        assertTrue(algebraic.sign(assignment.realValue(2)) < 0)
    }

    private fun search(atoms: List<PolynomialAtom>): PolynomialSingleCellSearch {
        val formula = PolynomialFormula.conjunction(atoms, arithmetic)
        val region = PolynomialBooleanRegion(formula.atoms.indices.associateWith { true }, emptyMap())
        val work = QfNraWork(QfNraParams())
        val searchArithmetic = PolynomialArithmetic(work)
        return prepareSingleCellCadSearch(
            formula, region, 2, searchArithmetic, AlgebraicArithmetic(searchArithmetic), work, emptyMap(),
        ).complete()
    }

    private fun constant(value: Long): Polynomial = Polynomial.constant(BigFraction.ofLong(value))
}
