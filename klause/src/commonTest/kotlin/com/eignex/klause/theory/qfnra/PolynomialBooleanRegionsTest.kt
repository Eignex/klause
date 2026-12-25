package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResource
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.SmtLibPolynomialProblem
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PolynomialBooleanRegionsTest {
    @Test
    fun `disjoint pairs cover every minimal region through repeated backtracking`() {
        for (length in listOf(1, 2, 3)) {
            val source = disjointPairs(length)

            val regions = source.booleanRegions()

            val expected = orderedPairRegions(length)
            assertEquals(expected.size, regions.size)
            assertEquals(expected.toSet(), regions.map { it.bools }.toSet())
            assertTrue(regions.all { it.atoms.isEmpty() })
        }
    }

    @Test
    fun `numeric pairs cover every minimal region through signed premise retraction`() {
        for (length in listOf(1, 2)) {
            val declarations = (0 until 2 * length).joinToString(" ") { "(declare-const x$it Real)" }
            val pairs = (0 until length).joinToString(" ") { "(or (> x${2 * it} 0) (> x${2 * it + 1} 0))" }
            val source = SmtLibPolynomial.parse("$declarations (assert (and $pairs))")

            val regions = source.booleanRegions()

            val expected = orderedPairRegions(length)
            assertEquals(expected.size, regions.size)
            assertEquals(expected.toSet(), regions.map { it.atoms }.toSet())
            assertTrue(regions.all { it.bools.isEmpty() })
        }
    }

    @Test
    fun `charged first region work grows linearly across disjoint pair families`() {
        val work = listOf(8, 16, 32, 64).map { length ->
            val source = disjointPairs(length)
            val formula = PolynomialFormula.normalize(source.formula, PolynomialArithmetic())
            var spent = 0L
            val meter = WorkMeter { spent += it }
            val cancellation = ExecutionControl(accounting = meter)

            val first = formula.booleanRegions(PolynomialArithmetic(cancellation))
                .asSequence().filterNotNull().first()

            assertEquals((0 until length).associate { (2 * it + 1) to true }, first.bools)
            spent
        }

        for ((smaller, larger) in work.zipWithNext()) {
            assertTrue(larger <= 2 * smaller + 32, "first region work: $work")
        }
        assertTrue(work.last() < 10_000, "first region work: $work")
    }

    @Test
    fun `enumerating many disjoint pair regions stays within bounded exclusion work`() {
        val length = 8
        val source = disjointPairs(length)
        val formula = PolynomialFormula.normalize(source.formula, PolynomialArithmetic())
        var spent = 0L
        val meter = WorkMeter { spent += it }
        val cancellation = ExecutionControl({ spent >= 500_000L }, meter)

        val regions = formula.booleanRegions(PolynomialArithmetic(cancellation))
            .asSequence().filterNotNull().toList()

        assertEquals(1 shl length, regions.size)
        assertEquals(1 shl length, regions.map { it.bools }.toSet().size)
    }

    @Test
    fun `shared compound supports cover every minimal region after retraction`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const a Bool) (declare-const b Bool) (declare-const c Bool) (declare-const d Bool) " +
                "(assert (or (and (or a b) c) (and (or a b) d)))",
        )

        val regions = source.booleanRegions()

        val expected = setOf(
            mapOf(1 to true, 3 to true),
            mapOf(1 to true, 2 to true),
            mapOf(0 to true, 3 to true),
            mapOf(0 to true, 2 to true),
        )
        assertEquals(expected.size, regions.size)
        assertEquals(expected, regions.map { it.bools }.toSet())
    }

    @Test
    fun `negated conjunction support retains false premises through retraction`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const a Bool) (declare-const b Bool) (assert (not (and a b)))",
        )

        val regions = source.booleanRegions()

        assertEquals(listOf(mapOf(0 to false), mapOf(1 to false)), regions.map { it.bools })
    }

    @Test
    fun `simultaneously supported children retain their first source premise`() {
        for ((assertion, truth) in listOf(
            "(or (< (- 1) 0) (> 2 0))" to true,
            "(not (and (= 1 0) (< 2 0)))" to false,
        )) {
            val source = SmtLibPolynomial.parse("(assert $assertion)")

            val regions = source.booleanRegions()

            assertEquals(listOf(PolynomialBooleanRegion(mapOf(0 to truth), emptyMap())), regions)
        }
    }

    @Test
    fun `Boolean leaves retain priority over earlier numeric leaves`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const b Bool) (assert (or (> x 0) b))",
        )

        val regions = source.booleanRegions()

        assertEquals(listOf(PolynomialBooleanRegion(mapOf(0 to true), emptyMap()),
            PolynomialBooleanRegion(emptyMap(), mapOf(0 to true))), regions)
    }

    @Test
    fun `cancelling pending witness work leaves fresh region traversal intact`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const a Bool) (declare-const b Bool) (declare-const c Bool) (declare-const d Bool) " +
                "(assert (and (or a b) (or c d)))",
        )
        val formula = PolynomialFormula.normalize(source.formula, PolynomialArithmetic())
        var stopped = false
        val pending = formula.booleanRegions(PolynomialArithmetic(ExecutionControl { stopped }))
        assertNull(pending.next())

        stopped = true

        assertFailsWith<PolynomialInterrupted> { pending.next() }
        val regions = formula.booleanRegions(PolynomialArithmetic()).asSequence().filterNotNull().toList()
        val expected = setOf(
            mapOf(1 to true, 3 to true),
            mapOf(1 to true, 2 to true),
            mapOf(0 to true, 3 to true),
            mapOf(0 to true, 2 to true),
        )
        assertEquals(expected.size, regions.size)
        assertEquals(expected, regions.map { it.bools }.toSet())
    }

    @Test
    fun `numeric sign retraction retains guarded zero and positive regions`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const gate Bool) " +
                "(assert (or (and gate (> x 0)) (and (not gate) (= x 0))))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)

        val regions = formula.booleanRegions(arithmetic).asSequence().filterNotNull().toList()

        val algebraic = AlgebraicArithmetic()
        for ((gate, value) in listOf(false to BigFraction.ZERO, true to BigFraction.ONE)) {
            val point = mapOf(0 to algebraic.rational(value))
            assertTrue(regions.any { region ->
                region.bools[0] == gate && region.atoms.all { (index, required) ->
                    val atom = formula.atoms[index]
                    atom.holds(algebraic.signAt(atom.polynomial, point)) == required
                }
            })
        }
    }

    @Test
    fun `partial numeric conflicts exclude a guarded branch before its unrelated obligations`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) " +
                "(declare-const gate Bool) (declare-const a Bool) (declare-const b Bool) " +
                "(assert (and (or gate (and (not (<= x 0)) (> y 0) (not (>= (* x y) 0)))) (or a b)))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)
        val progress = PolynomialQueryProgress()
        val conflicts = ArrayList<List<PolynomialAtom>>()

        val regions = formula.booleanRegions(arithmetic, progress) { conflicts.add(it) }
            .asSequence().filterNotNull().toList()

        assertTrue(regions.isNotEmpty())
        assertTrue(regions.all { it.bools.getValue(0) && it.atoms.isEmpty() })
        assertEquals(1L, progress.partialConflicts)
        assertEquals(mapOf(PolynomialRelation.GT to 2, PolynomialRelation.LT to 1),
            conflicts.single().groupingBy { it.relation }.eachCount())
    }

    @Test
    fun `numeric exclusions are reused across unrelated Boolean prefixes`() {
        for (length in listOf(1, 2, 4)) {
            val declarations = (0 until length).joinToString(" ") {
                "(declare-const a$it Bool) (declare-const b$it Bool)"
            }
            val prefix = (0 until length).joinToString(" ") { "(or a$it b$it)" }
            val source = SmtLibPolynomial.parse(
                "(declare-const x Real) (declare-const y Real) $declarations (declare-const gate Bool) " +
                    "(assert (and $prefix (or gate (and (> x 0) (> y 0) (< (* x y) 0)))))",
            )
            val arithmetic = PolynomialArithmetic()
            val formula = PolynomialFormula.normalize(source.formula, arithmetic)
            val progress = PolynomialQueryProgress()

            val regions = formula.booleanRegions(arithmetic, progress).asSequence().filterNotNull().toList()

            assertTrue(regions.isNotEmpty())
            assertTrue(regions.all { it.bools.getValue(2 * length) })
            assertEquals(1L, progress.partialChecks)
            assertEquals(1L, progress.partialConflicts)
        }
    }

    @Test
    fun `replacement snapshots discard exclusions over reused atom identities`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) (declare-const gate Bool) " +
                "(assert (or gate (and (> x 0) (> y 0) (< (* x y) 0))))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)
        val progress = PolynomialQueryProgress()
        val original = formula.booleanRegions(arithmetic, progress).asSequence().filterNotNull().toList()
        val replacement = formula.withAtoms(formula.atoms.map { atom ->
            if (atom.relation == PolynomialRelation.LT) atom.copy(relation = PolynomialRelation.GT) else atom
        }, arithmetic)

        val regions = replacement.booleanRegions(arithmetic).asSequence().filterNotNull().toList()

        assertEquals(1L, progress.partialConflicts)
        assertTrue(original.all { it.atoms.isEmpty() && it.bools.getValue(0) })
        assertTrue(regions.any { it.atoms.isNotEmpty() })
        assertTrue(regions.any { it.bools[0] == true })
        assertTrue(formula.atoms.any { it.relation == PolynomialRelation.LT })
    }

    @Test
    fun `partial conflicts can exhaust both numeric guard alternatives`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) (declare-const gate Bool) " +
                "(assert (or (and (not gate) (> x 0) (> y 0) (< (* x y) 0)) " +
                "(and gate (< x 0) (< y 0) (< (* x y) 0))))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)
        val progress = PolynomialQueryProgress()

        val regions = formula.booleanRegions(arithmetic, progress).asSequence().filterNotNull().toList()

        assertTrue(regions.isEmpty())
        assertTrue(progress.partialConflicts > 0)
    }

    @Test
    fun `interrupted partial sign checks publish no numeric exclusion`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) (declare-const gate Bool) " +
                "(assert (or gate (and (> x 0) (> y 0) (< (* x y) 0))))",
        )
        val formula = PolynomialFormula.normalize(source.formula, PolynomialArithmetic())
        var stopped = false
        val arithmetic = PolynomialArithmetic(ExecutionControl { stopped })
        val progress = PolynomialQueryProgress()
        val pending = formula.booleanRegions(arithmetic, progress)
        while (progress.partialChecks == 0L) assertNull(pending.next())

        stopped = true

        assertFailsWith<PolynomialInterrupted> { pending.next() }
        assertEquals(0L, progress.partialConflicts)
        assertEquals(0L, progress.partialExclusionUses)
    }

    @Test
    fun `partial exclusions retain a zero boundary through retracted guard pins`() {
        val source = unprobedSource(
            "(declare-const gate Bool) " +
                "(assert (or (and (not gate) (> x0 0) (> x1 0) (< (* x0 x1) 0)) (and gate (= x0 0) (= x1 (- 1)))))",
        )

        source.invocation().use { invocation ->
            val unconditioned = assertIs<QfNraResult.Satisfiable>(invocation.check()).assignment
            assertTrue(unconditioned.boolValue(0))
            for (pin in listOf(true, false, true)) {
                val result = invocation.check(PolynomialCondition(bools = mapOf(0 to pin)))

                if (pin) {
                    val witness = assertIs<QfNraResult.Satisfiable>(result).assignment
                    assertTrue(witness.boolValue(0))
                    assertEquals(BigFraction.ZERO, witness.realValue(0).rational)
                    assertEquals(BigFraction.MINUS_ONE, witness.realValue(1).rational)
                    assertEquals(33, witness.realCount)
                } else assertIs<QfNraResult.Unsatisfiable>(result)
            }
        }
    }

    @Test
    fun `observing partial conflict premises preserves native work`() {
        val source = unprobedSource(
            "(declare-const gate Bool) (assert (or gate (and (> x0 0) (> x1 0) (< (* x0 x1) 0))))",
        )
        val plain = source.solve()
        val query = source.query()
        val conflicts = ArrayList<List<PolynomialAtom>>()
        query.partialConflictObserver = { conflicts.add(it) }

        var observed: QfNraResult? = null
        while (observed == null) observed = query.next()

        assertIs<QfNraResult.Satisfiable>(observed)
        assertEquals(plain.stats, observed.stats)
        assertTrue(conflicts.isNotEmpty())
    }

    @Test
    fun `constant atom truth preserves strict disequal and negated comparison polarity`() {
        val fixed = mapOf(0 to BigFraction.ZERO)
        for ((operator, rhs, truth) in listOf(
            Triple("=", "0", true), Triple("distinct", "0", false),
            Triple("<", "1", true), Triple("<=", "(- 1)", false),
            Triple(">", "(- 1)", true), Triple(">=", "1", false),
        )) {
            val source = unprobedSource(
                "(declare-const b Bool) (assert (or (not ($operator x0 $rhs)) (and b (= x1 3))))",
            )

            val witness = source.satisfyingAssignment(
                QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)),
                PolynomialCondition(lower = fixed, upper = fixed),
            )

            assertEquals(truth, witness.boolValue(0), operator)
            assertEquals(BigFraction.ofLong(if (truth) 3L else 0L), witness.realValue(1).rational, operator)
        }
    }

    @Test
    fun `constant facts retract with numeric source pins`() {
        val source = unprobedSource("(declare-const b Bool) (assert (or (not (= x0 0)) (and b (= x1 3))))")

        source.invocation().use { invocation ->
            for ((pin, coordinate, bool) in listOf(Triple(0L, 3L, true), Triple(1L, 0L, false), Triple(0L, 3L, true))) {
                val fixed = mapOf(0 to BigFraction.ofLong(pin))
                val result = invocation.check(PolynomialCondition(lower = fixed, upper = fixed))

                val witness = assertIs<QfNraResult.Satisfiable>(result).assignment
                assertEquals(BigFraction.ofLong(coordinate), witness.realValue(1).rational)
                assertEquals(bool, witness.boolValue(0))
            }
        }
    }

    @Test
    fun `a refuted first region does not hide a later numeric root`() {
        val source = unprobedSource(
            "(declare-const b Bool) (assert (or (and (not b) (= x0 0) (= x0 1)) (and b (= x0 3))))",
        )

        val witness = source.satisfyingAssignment(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

        assertTrue(witness.boolValue(0))
        assertEquals(BigFraction.ofLong(3), witness.realValue(0).rational)
    }

    @Test
    fun `all numeric regions must be refuted before source exhaustion`() {
        val source = unprobedSource(
            "(declare-const b Bool) (assert (or (and (not b) (= x0 0) (= x0 1)) (and b (> x0 0) (< x0 0))))",
        )

        val result = source.solve(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `an indeterminate numeric region withholds source exhaustion`() {
        val source = unprobedSource(
            "(declare-const b Bool) " +
                "(assert (or (and (not b) (= (+ (* x0 x0) (* x1 x1)) 1) (= (* x0 x1) 1)) (and b (> x0 0) (< x0 0))))",
        )

        val result = source.solve(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

        val stopped = assertIs<QfNraResult.Unknown>(result)
        assertEquals(QfNraReason.ResourceLimit, stopped.reason)
        assertEquals(PolynomialResource.MATRIX_CELLS, stopped.resource)
    }

    @Test
    fun `a refused first region permits a later checked numeric witness`() {
        val source = unprobedSource(
            "(declare-const b Bool) " +
                "(assert (or (and (not b) (= (+ (* x0 x0) (* x1 x1)) 1) (= (* x0 x1) 1)) (and b (= x0 3))))",
        )

        val result = source.solve(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

        val witness = assertIs<QfNraResult.Satisfiable>(result).assignment
        assertTrue(witness.boolValue(0))
        assertEquals(BigFraction.ofLong(3), witness.realValue(0).rational)
        assertEquals(1L, result.stats.booleanTheoryResourceRefusals)
        assertEquals(PolynomialResource.MATRIX_CELLS, result.stats.lastBooleanTheoryResource)
    }

    @Test
    fun `numeric disjunctions preserve alternatives without source Boolean variables`() {
        val source = unprobedSource("(assert (or (and (= x0 0) (= x0 1)) (= x0 3)))")

        val result = source.solve(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

        assertEquals(BigFraction.ofLong(3), assertIs<QfNraResult.Satisfiable>(result).assignment.realValue(0).rational)
    }

    @Test
    fun `shared predicates retain their correlation across Boolean regions`() {
        val source = unprobedSource(
            "(declare-const b Bool) (assert (and (or b (= x0 3)) (or (not b) (= x0 3)) (not (= x0 3))))",
        )

        val result = source.solve(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `region checkpoints resume without repeating native work`() {
        val source = unprobedSource(
            "(declare-const b Bool) (assert (or (and (not b) (= x0 0) (= x0 1)) (and b (= x0 3))))",
        )
        val complete = source.invocation().use { it.check() }

        source.invocation().use { invocation ->
            val pending = invocation.prepareCheck()
            var result: QfNraResult? = null
            while (result == null) result = pending.next()

            assertIs<QfNraResult.Satisfiable>(result)
            assertEquals(complete.stats, result.stats)
        }
    }

    @Test
    fun `numeric regions share the containing work limit`() {
        val source = unprobedSource(
            "(declare-const b Bool) (assert (or (and (not b) (= x0 0) (= x0 1)) (and b (= x0 3))))",
        )
        val complete = source.solve()

        val stopped = source.solve(QfNraParams(maximumWork = complete.stats.workSpent - 1))

        assertEquals(QfNraReason.WorkLimit, assertIs<QfNraResult.Unknown>(stopped).reason)
    }

    @Test
    fun `empty Boolean gates preserve their source truth`() {
        for ((formula, feasible) in listOf(
            PolynomialRealFormula.And(emptyList()) to true,
            PolynomialRealFormula.Or(emptyList()) to false,
        )) {
            val result = formula.solve(0, 33)

            if (feasible) assertIs<QfNraResult.Satisfiable>(result)
            else assertIs<QfNraResult.Unsatisfiable>(result)
        }
    }

    @Test
    fun `fixed guards remove inactive boundaries while retaining every source coordinate`() {
        val booleans = (0..64).joinToString(" ") { "(declare-const b$it Bool)" }
        for (truth in listOf(false, true)) {
            val guard = if (truth) "b0" else "(not b0)"
            val source = unprobedSource("$booleans (assert (and $guard (or $guard (= (+ (* x0 x0) (* x1 x1)) 1))))")

            val result = source.solve(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

            val witness = assertIs<QfNraResult.Satisfiable>(result).assignment
            assertEquals(33, witness.realCount)
            assertEquals(65, witness.boolCount)
            assertEquals(truth, witness.boolValue(0))
            assertTrue(result.stats.liftedCells > 0)
        }
    }

    @Test
    fun `negated compounds can entail Boolean guards without choosing a branch`() {
        val source = unprobedSource(
            "(declare-const a Bool) (declare-const b Bool) " +
                "(assert (and (not (or (not a) (not b))) (or a (= (+ (* x0 x0) (* x1 x1)) 1))))",
        )

        val witness = source.satisfyingAssignment(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

        assertTrue(witness.boolValue(0))
        assertTrue(witness.boolValue(1))
    }

    @Test
    fun `a refused numeric region does not suppress a feasible Boolean alternative`() {
        val source = unprobedSource(
            "(declare-const b Bool) (assert (or b (and (= (+ (* x0 x0) (* x1 x1)) 1) (= (* x0 x1) 1))))",
        )

        val result = source.solve(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

        assertTrue(assertIs<QfNraResult.Satisfiable>(result).assignment.boolValue(0))
    }

    @Test
    fun `reduced projection still solves every active numeric source constraint`() {
        val source = unprobedSource(
            "(declare-const b Bool) (assert (and b (= x0 3) (or b (= (+ (* x1 x1) (* x2 x2)) 1))))",
        )

        val result = source.solve(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

        assertEquals(BigFraction.ofLong(3), assertIs<QfNraResult.Satisfiable>(result).assignment.realValue(0).rational)
    }

    @Test
    fun `Boolean facts derived from numeric requirements retain those requirements`() {
        val source = unprobedSource(
            "(declare-const b Bool) (assert (and (= x0 3) (= b (= x0 3)) (or b (= (+ (* x1 x1) (* x2 x2)) 1))))",
        )

        val witness = source.satisfyingAssignment(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

        assertEquals(BigFraction.ofLong(3), witness.realValue(0).rational)
        assertTrue(witness.boolValue(0))
    }

    @Test
    fun `active numeric contradictions remain refutable after inactive boundaries are removed`() {
        val source = unprobedSource(
            "(declare-const b Bool) (assert (and b (> x0 0) (< x0 0) (or b (= (+ (* x1 x1) (* x2 x2)) 1))))",
        )

        val result = source.solve(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `retracted Boolean pins restore the guarded projection family`() {
        val source = unprobedSource(
            "(declare-const b Bool) (assert (or b (and (= (+ (* x0 x0) (* x1 x1)) 1) (= (* x0 x1) 1))))",
        )

        source.invocation(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0))).use { invocation ->
            assertIs<QfNraResult.Satisfiable>(invocation.check(PolynomialCondition(bools = mapOf(0 to true))))
            val unmasked = invocation.check(PolynomialCondition(bools = mapOf(0 to false)))
            assertEquals(PolynomialResource.MATRIX_CELLS, assertIs<QfNraResult.Unknown>(unmasked).resource)
            assertIs<QfNraResult.Satisfiable>(invocation.check(PolynomialCondition(bools = mapOf(0 to true))))
        }
    }

    @Test
    fun `inactive boundaries do not discard fixed source coordinates`() {
        val source = unprobedSource("(declare-const b Bool) (assert (and b (or b (= (+ (* x0 x0) (* x1 x1)) 1))))")
        val fixed = mapOf(1 to BigFraction.ofLong(7))

        val result = source.solve(
            QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)),
            PolynomialCondition(lower = fixed, upper = fixed),
        )

        assertEquals(BigFraction.ofLong(7), assertIs<QfNraResult.Satisfiable>(result).assignment.realValue(1).rational)
    }

    @Test
    fun `interruption exposes no incomplete region coverage`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const b Bool) (declare-const x Real) (assert (and b (or b (= (* x x) 2))))",
        )
        val normalized = PolynomialFormula.normalize(source.formula, PolynomialArithmetic())
        val stopped = PolynomialArithmetic(ExecutionControl { true })

        assertFailsWith<PolynomialInterrupted> { normalized.booleanRegions(stopped).hasNext() }
    }

    @Test
    fun `the containing work limit withholds a reduced projection witness`() {
        val source = unprobedSource("(declare-const b Bool) (assert (and b (or b (= (+ (* x0 x0) (* x1 x1)) 1))))")
        val complete = source.solve(QfNraParams(polynomialLimits = PolynomialLimits(maxMatrixCells = 0)))

        val stopped = source.solve(
            QfNraParams(maximumWork = complete.stats.workSpent - 1,
                polynomialLimits = PolynomialLimits(maxMatrixCells = 0)),
        )

        assertEquals(QfNraReason.WorkLimit, assertIs<QfNraResult.Unknown>(stopped).reason)
    }

    @Test
    fun `backtracking past a sign prefix restores retracted domains and keeps branch regions`() {
        val xDecls = (0..3).joinToString(" ") { "(declare-const x$it Real)" }
        val yDecls = (0..1).joinToString(" ") { "(declare-const y$it Real)" }
        val chain = "(> x0 0) " + (0..2).joinToString(" ") { "(= x${it + 1} (* x$it x$it))" }
        val branches = (0..1).joinToString(" ") { "(or g$it (and (> y$it 0) (< (* x3 y$it) 0)))" }
        val source = SmtLibPolynomial.parse(
            "$xDecls $yDecls (declare-const p Bool) (declare-const g0 Bool) (declare-const g1 Bool) " +
                "(assert (and (or p (and $chain)) $branches))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)

        val regions = formula.booleanRegions(arithmetic).asSequence().filterNotNull().toList()

        assertEquals(5, regions.size)
        val prefixRegions = regions.filter { it.bools[0] != true }
        assertEquals(1, prefixRegions.size)
        assertEquals(mapOf(1 to true, 2 to true), prefixRegions.single().bools)
        val retractedRegions = regions.filter { it.bools[0] == true }
        assertEquals(4, retractedRegions.size)
        val algebraic = AlgebraicArithmetic()
        val negativePoint = mapOf(
            0 to algebraic.rational(BigFraction.MINUS_ONE),
            1 to algebraic.rational(BigFraction.ONE),
            2 to algebraic.rational(BigFraction.ONE),
            3 to algebraic.rational(BigFraction.MINUS_ONE),
            4 to algebraic.rational(BigFraction.ONE),
            5 to algebraic.rational(BigFraction.ONE),
        )
        assertTrue(retractedRegions.any { region ->
            region.bools[1] != true && region.bools[2] != true && region.atoms.all { (index, required) ->
                val atom = formula.atoms[index]
                atom.holds(algebraic.signAt(atom.polynomial, negativePoint)) == required
            }
        })
    }

    @Test
    fun `retained sign propagation bounds work across repeated branch conflicts under one prefix`() {
        val chainLength = 60
        val branchCount = 30
        val xDecls = (0 until chainLength).joinToString(" ") { "(declare-const x$it Real)" }
        val yDecls = (0 until branchCount).joinToString(" ") { "(declare-const y$it Real)" }
        val gDecls = (0 until branchCount).joinToString(" ") { "(declare-const g$it Bool)" }
        val chain = "(> x0 0) " + (0 until chainLength - 1).joinToString(" ") { "(= x${it + 1} (* x$it x$it))" }
        val last = chainLength - 1
        val branches = (0 until branchCount).joinToString(" ") { "(or g$it (and (> y$it 0) (< (* x$last y$it) 0)))" }
        val source = SmtLibPolynomial.parse(
            "$xDecls $yDecls (declare-const p Bool) $gDecls (assert (and (or p (and $chain)) $branches))",
        )
        val formula = PolynomialFormula.normalize(source.formula, PolynomialArithmetic())
        var spent = 0L
        val meter = WorkMeter { spent += it }
        val cancellation = ExecutionControl({ spent >= 80_000L }, meter)

        val first = formula.booleanRegions(PolynomialArithmetic(cancellation))
            .asSequence().filterNotNull().first()

        assertEquals((1..branchCount).associateWith { true }, first.bools)
        assertEquals(chainLength, first.atoms.size)
    }

    @Test
    fun `CDCL backjumps past irrelevant Boolean pairs to refute a buried conflict`() {
        val pairCount = 20
        val pairs = (0 until pairCount).joinToString(" ") { "(or d$it e$it)" }
        val decls = (0 until pairCount).joinToString(" ") { "(declare-const d$it Bool) (declare-const e$it Bool)" }
        val coreDecls = "(declare-const c0 Bool) (declare-const c1 Bool) (declare-const c2 Bool)"
        val unsatCore = "(or c0 c1 c2) (or c0 c1 (not c2)) (or c0 (not c1) c2) (or c0 (not c1) (not c2)) " +
            "(or (not c0) c1 c2) (or (not c0) c1 (not c2)) (or (not c0) (not c1) c2) (or (not c0) (not c1) (not c2))"
        val source = SmtLibPolynomial.parse("$decls $coreDecls (assert (and $pairs $unsatCore))")
        val formula = PolynomialFormula.normalize(source.formula, PolynomialArithmetic())
        var spent = 0L
        val meter = WorkMeter { spent += it }
        val cancellation = ExecutionControl({ spent >= 50_000L }, meter)

        val regions = formula.booleanRegions(PolynomialArithmetic(cancellation))
            .asSequence().filterNotNull().toList()

        assertTrue(regions.isEmpty())
    }

    @Test
    fun `CDCL escapes an exponential dead-end guard branch to reach a real witness`() {
        val pairCount = 18
        val decls = (0 until pairCount).joinToString(" ") { "(declare-const d$it Bool) (declare-const e$it Bool)" }
        val pairs = (0 until pairCount).joinToString(" ") { "(or d$it e$it)" }
        val coreDecls = "(declare-const c0 Bool) (declare-const c1 Bool) (declare-const c2 Bool)"
        val unsatCore = "(or c0 c1 c2) (or c0 c1 (not c2)) (or c0 (not c1) c2) (or c0 (not c1) (not c2)) " +
            "(or (not c0) c1 c2) (or (not c0) c1 (not c2)) (or (not c0) (not c1) c2) (or (not c0) (not c1) (not c2))"
        val source = unprobedSource(
            "(declare-const gate Bool) $decls $coreDecls " +
                "(assert (or (and (not gate) $pairs $unsatCore) (and gate (= x0 3))))",
        )

        val result = source.solve(QfNraParams(maximumWork = 100_000L))

        val witness = assertIs<QfNraResult.Satisfiable>(result).assignment
        assertTrue(witness.boolValue(0))
        assertEquals(BigFraction.ofLong(3), witness.realValue(0).rational)
    }

    @Test
    fun `CDCL backjumps past irrelevant branches on a buried sign conflict`() {
        val pairCount = 18
        val decls = (0 until pairCount).joinToString(" ") { "(declare-const d$it Bool) (declare-const e$it Bool)" }
        val pairs = (0 until pairCount).joinToString(" ") { "(or d$it e$it)" }
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const y Real) $decls " +
                "(assert (and $pairs (or (and (> x 0) (> y 0) (< (* x y) 0)) (and (< x 0) (< y 0) (< (* x y) 0)))))",
        )
        val formula = PolynomialFormula.normalize(source.formula, PolynomialArithmetic())
        var spent = 0L
        val meter = WorkMeter { spent += it }
        val cancellation = ExecutionControl({ spent >= 80_000L }, meter)

        val regions = formula.booleanRegions(PolynomialArithmetic(cancellation))
            .asSequence().filterNotNull().toList()

        assertTrue(regions.isEmpty())
    }

    @Test
    fun `CDCL restarts terminate cleanly across multiple Luby restart boundaries`() {
        // PHP(6, 5) forces > 300 conflicts so CDCL crosses restartIndex >= 4 while staying fast.
        val pigeons = 6
        val holes = 5
        val decls = (0 until pigeons).joinToString(" ") { p ->
            (0 until holes).joinToString(" ") { h -> "(declare-const p${p}_$h Bool)" }
        }
        val atLeastOne = (0 until pigeons).joinToString(" ") { p ->
            "(or " + (0 until holes).joinToString(" ") { h -> "p${p}_$h" } + ")"
        }
        val atMostOne = buildString {
            for (h in 0 until holes) {
                for (p1 in 0 until pigeons) {
                    for (p2 in p1 + 1 until pigeons) {
                        append(" (or (not p${p1}_$h) (not p${p2}_$h))")
                    }
                }
            }
        }
        val source = SmtLibPolynomial.parse("$decls (assert (and $atLeastOne$atMostOne))")
        val formula = PolynomialFormula.normalize(source.formula, PolynomialArithmetic())

        val regions = formula.booleanRegions(PolynomialArithmetic()).asSequence().filterNotNull().toList()

        assertTrue(regions.isEmpty())
    }

    @Test
    fun `exhausted Boolean heap does not rescan Boolean leaves during numeric decisions`() {
        val boolPairs = 120
        val atomPairs = 120
        val boolDecls = (0 until boolPairs).joinToString(" ") {
            "(declare-const b${it}_0 Bool) (declare-const b${it}_1 Bool)"
        }
        val realDecls = (0 until atomPairs).joinToString(" ") { "(declare-const x$it Real)" }
        val boolClauses = (0 until boolPairs).joinToString(" ") { "(or b${it}_0 b${it}_1)" }
        val atomClauses = (0 until atomPairs).joinToString(" ") { "(or (> x$it 0) (< x$it 0))" }
        val source = SmtLibPolynomial.parse("$boolDecls $realDecls (assert (and $boolClauses $atomClauses))")
        val formula = PolynomialFormula.normalize(source.formula, PolynomialArithmetic())
        var spent = 0L
        val meter = WorkMeter { spent += it }
        val cancellation = ExecutionControl({ spent >= 25_000L }, meter)

        val first = formula.booleanRegions(PolynomialArithmetic(cancellation), arithmeticPruning = false)
            .asSequence().filterNotNull().first()

        assertEquals(boolPairs, first.bools.size)
        assertEquals(atomPairs, first.atoms.size)
    }

    @Test
    fun `projection conflict core retains nonzero premises to reach the alternate branch`() {
        val source = unprobedSource(
            "(declare-const y Real) (declare-const z Real) (declare-const g Bool) " +
                "(assert (and (= (+ (* x0 y) 1) 0) (= (+ (* x0 y) (* y z) 1) 0) " +
                "(or (and (not g) (not (= z 0))) (and g (= z 0)))))",
        )

        val result = source.solve(QfNraParams(maximumWork = 200_000L))

        val witness = assertIs<QfNraResult.Satisfiable>(result).assignment
        assertTrue(witness.boolValue(0))
        assertEquals(BigFraction.ZERO, witness.realValue(2).rational)
    }

    // A conjunction of `length` choices, the one at i between the Booleans 2i and 2i + 1.
    private fun disjointPairs(length: Int): SmtLibPolynomialProblem {
        val declarations = (0 until 2 * length).joinToString(" ") { "(declare-const b$it Bool)" }
        val pairs = (0 until length).joinToString(" ") { "(or b${2 * it} b${2 * it + 1})" }
        return SmtLibPolynomial.parse("$declarations (assert (and $pairs))")
    }

    // The premises of every region of `length` pairs, in which the last pair alternates fastest and its second child
    // comes first.
    private fun orderedPairRegions(length: Int): List<Map<Int, Boolean>> = (0 until (1 shl length)).map { mask ->
        (0 until length).associate { pair ->
            val first = mask and (1 shl (length - pair - 1)) != 0
            (2 * pair + if (first) 0 else 1) to true
        }
    }
}
