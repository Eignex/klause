package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.solver.search.BooleanRegionResult
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.FALSE
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.TRUE
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class PolynomialBooleanPropagationTest {
    @Test
    fun `tiered decisions keep Boolean leaves ahead of numeric atoms after conflicts`() {
        // First branch forces a Boolean conflict so VSIDS becomes active before the second branch decides.
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const g Bool) (declare-const a Bool) (declare-const b Bool) " +
                "(assert (or (and (not g) a (not a)) (and g (or (> x 0) b))))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)

        val regions = formula.booleanRegions(arithmetic, arithmeticPruning = false)
            .asSequence().filterNotNull().toList()

        assertEquals(
            listOf(
                PolynomialBooleanRegion(mapOf(0 to true), mapOf(0 to true)),
                PolynomialBooleanRegion(emptyMap(), mapOf(0 to true, 2 to true)),
            ),
            regions,
        )
    }

    @Test
    fun `assumption refutation extracts only participating assumptions across learned conflicts`() {
        // Unrelated assumption b0 must not appear in the conflict core of (b1 and b2) against (not b1 or not b2).
        val source = SmtLibPolynomial.parse(
            "(declare-const b0 Bool) (declare-const b1 Bool) (declare-const b2 Bool) (declare-const b3 Bool) " +
                "(assert (and (or b0 b3) (or (not b1) (not b2))))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)
        val conditioned = formula.conditionedAssumptions(
            PolynomialCondition(bools = mapOf(0 to true, 1 to true, 2 to true)),
            arithmetic,
        )

        val core = conditioned.refuteBooleanWithCore(arithmetic)

        assertEquals(setOf(1, 2), core?.bools)
    }

    @Test
    fun `permanent external blocking lemmas stay enforced across EMA restarts and conflicts`() {
        // First exclude (g = false) externally, then refute the remaining branch via PHP(5, 4) conflicts.
        val pigeons = 5
        val holes = 4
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
        val source = SmtLibPolynomial.parse(
            "(declare-const g Bool) $decls (assert (or (not g) (and $atLeastOne$atMostOne)))",
        )
        val arithmetic = PolynomialArithmetic()
        val formula = PolynomialFormula.normalize(source.formula, arithmetic)

        val regions = formula.booleanRegions(arithmetic, arithmeticPruning = false)
            .asSequence().filterNotNull().toList()

        assertEquals(1, regions.size)
        assertEquals(mapOf(0 to false), regions.single().bools)
    }

    @Test
    fun `cooperative cancellation interrupts standalone Boolean CDCL search`() {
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
        var spent = 0L
        val control = ExecutionControl({ spent >= 2_000L }, WorkMeter { spent += it })
        val arithmetic = PolynomialArithmetic(control)

        assertFailsWith<PolynomialInterrupted> {
            formula.booleanRegions(arithmetic, arithmeticPruning = false).asSequence().toList()
        }
    }

    @Test
    fun `standalone Boolean CDCL decides satisfiable and unsatisfiable Tseitin DAGs`() {
        val nodes = listOf(
            FormulaNode.BooleanVariable(0),
            FormulaNode.BooleanVariable(1),
            FormulaNode.Not(0),
            FormulaNode.Junction(conjunction = false, children = intArrayOf(0, 1)),
            FormulaNode.Junction(conjunction = false, children = intArrayOf(2, 1)),
            FormulaNode.Not(1),
            FormulaNode.Junction(conjunction = true, children = intArrayOf(3, 4, 5)),
        )
        val arithmetic = PolynomialArithmetic()

        val sat = PolynomialBooleanPropagation(nodes, root = 3, arithmetic = arithmetic)
        val unsat = PolynomialBooleanPropagation(nodes, root = 6, arithmetic = arithmetic)

        assertTrue(sat.solveBoolean())
        assertEquals(TRUE, sat.value(3))
        assertFalse(unsat.solveBoolean())
    }

    @Test
    fun `standalone Boolean CDCL deduplicates large repeated junction children within bounded work`() {
        val count = 10
        val repeats = 200
        val nodes = ArrayList<FormulaNode>(count + 1)
        for (i in 0 until count) nodes.add(FormulaNode.BooleanVariable(i))
        val children = IntArray(count * repeats) { it % count }
        nodes.add(FormulaNode.Junction(children = children, conjunction = true))
        var spent = 0L
        val control = ExecutionControl({ spent >= 6_000L }, WorkMeter { spent += it })
        val propagation = PolynomialBooleanPropagation(nodes, root = count, arithmetic = PolynomialArithmetic(control))

        assertTrue(propagation.solveBoolean())
        for (i in 0 until count) assertEquals(TRUE, propagation.value(i))
    }

    @Test
    fun `cooperative cancellation interrupts clause construction on repeated junction children`() {
        val count = 10
        val repeats = 500
        val nodes = ArrayList<FormulaNode>(count + 1)
        for (i in 0 until count) nodes.add(FormulaNode.BooleanVariable(i))
        val children = IntArray(count * repeats) { it % count }
        nodes.add(FormulaNode.Junction(children = children, conjunction = true))
        var spent = 0L
        val control = ExecutionControl({ spent >= 500L }, WorkMeter { spent += it })
        val propagation = PolynomialBooleanPropagation(nodes, root = count, arithmetic = PolynomialArithmetic(control))

        assertFailsWith<PolynomialInterrupted> {
            propagation.solveBoolean()
        }
    }

    @Test
    fun `tautological opposite polarity literals in base clauses are ignored`() {
        val nodes = listOf(
            FormulaNode.BooleanVariable(0),
            FormulaNode.Junction(children = intArrayOf(0, 1), conjunction = false),
        )
        val propagation = PolynomialBooleanPropagation(nodes, root = 1, arithmetic = PolynomialArithmetic())

        assertTrue(propagation.solveBoolean())
        assertEquals(TRUE, propagation.value(1))
        assertEquals(FALSE, propagation.value(0))
    }

    @Test
    fun `tiered VSIDS decides open numeric atoms after a conflict within linear work`() {
        val (nodes, root) = pinnedBooleansWithConflictAndAtoms(pinnedBoolCount = 400, atomCount = 400)
        var spent = 0L
        var limit = Long.MAX_VALUE
        val control = ExecutionControl({ spent >= limit }, WorkMeter { spent += it })
        val propagation = PolynomialBooleanPropagation(nodes, root = root, arithmetic = PolynomialArithmetic(control))

        assertTrue(propagation.initialize())
        assertTrue(propagation.propagate())
        limit = spent + 10_000L

        assertEquals(BooleanRegionResult.Witness, propagation.search())
    }

    @Test
    fun `cooperative cancellation interrupts tiered VSIDS probes under tight work budget`() {
        val (nodes, root) = pinnedBooleansWithConflictAndAtoms(pinnedBoolCount = 1_000, atomCount = 1)
        var spent = 0L
        var limit = Long.MAX_VALUE
        val control = ExecutionControl({ spent >= limit }, WorkMeter { spent += it })
        val propagation = PolynomialBooleanPropagation(nodes, root = root, arithmetic = PolynomialArithmetic(control))

        assertTrue(propagation.initialize())
        assertTrue(propagation.propagate())
        limit = spent + 300L

        assertFailsWith<PolynomialInterrupted> {
            propagation.search()
        }
    }

    @Test
    fun `learned clause watch batch charges work proportional to watch visits`() {
        val measured = LongArray(2)
        val counts = intArrayOf(1, 256)
        for (idx in counts.indices) {
            val watchCount = counts[idx]
            var spent = 0L
            val control = ExecutionControl({ false }, WorkMeter { spent += it })
            val nodes = ArrayList<FormulaNode>(watchCount + 2)
            for (i in 0..watchCount) nodes.add(FormulaNode.BooleanVariable(i))
            val root = nodes.size
            nodes.add(FormulaNode.Constant(true))
            val propagation = PolynomialBooleanPropagation(
                nodes,
                root = root,
                arithmetic = PolynomialArithmetic(control),
            )
            assertTrue(propagation.initialize())
            assertTrue(propagation.propagate())
            for (i in 1..watchCount) {
                propagation.enter(PolynomialBooleanPropagation.lit(0, TRUE), implied = false)
                propagation.enter(PolynomialBooleanPropagation.lit(i, FALSE), implied = false)
                assertTrue(
                    propagation.addExternalConflict(
                        intArrayOf(
                            PolynomialBooleanPropagation.lit(0, FALSE),
                            PolynomialBooleanPropagation.lit(i, TRUE),
                        ),
                    ),
                )
                propagation.backtrackTo(0)
            }
            assertTrue(propagation.propagate())
            for (i in 1..watchCount) {
                propagation.enter(PolynomialBooleanPropagation.lit(i, TRUE), implied = false)
            }
            assertTrue(propagation.propagate())
            val before = spent
            propagation.enter(PolynomialBooleanPropagation.lit(0, TRUE), implied = false)
            assertTrue(propagation.propagate())
            measured[idx] = spent - before
        }

        assertTrue(measured[1] > measured[0] * 50L)
    }

    @Test
    fun `learned clause watch batch interrupts when work budget is exhausted`() {
        val watchCount = 256
        var spent = 0L
        var limit = Long.MAX_VALUE
        val control = ExecutionControl({ spent >= limit }, WorkMeter { spent += it })
        val nodes = ArrayList<FormulaNode>(watchCount + 2)
        for (i in 0..watchCount) nodes.add(FormulaNode.BooleanVariable(i))
        val root = nodes.size
        nodes.add(FormulaNode.Constant(true))
        val propagation = PolynomialBooleanPropagation(nodes, root = root, arithmetic = PolynomialArithmetic(control))
        assertTrue(propagation.initialize())
        assertTrue(propagation.propagate())
        for (i in 1..watchCount) {
            propagation.enter(PolynomialBooleanPropagation.lit(0, TRUE), implied = false)
            propagation.enter(PolynomialBooleanPropagation.lit(i, FALSE), implied = false)
            assertTrue(
                propagation.addExternalConflict(
                    intArrayOf(
                        PolynomialBooleanPropagation.lit(0, FALSE),
                        PolynomialBooleanPropagation.lit(i, TRUE),
                    ),
                ),
            )
            propagation.backtrackTo(0)
        }
        assertTrue(propagation.propagate())
        for (i in 1..watchCount) {
            propagation.enter(PolynomialBooleanPropagation.lit(i, TRUE), implied = false)
        }
        assertTrue(propagation.propagate())
        limit = spent + 50L

        assertFailsWith<PolynomialInterrupted> {
            propagation.enter(PolynomialBooleanPropagation.lit(0, TRUE), implied = false)
            propagation.propagate()
        }
    }

    @Test
    fun `numeric atom initial phase prefers closed and disequality sides regardless of sign mirroring`() {
        val arithmetic = PolynomialArithmetic()
        val variants = listOf(
            "(declare-const x Real) (declare-const y Real) (declare-const m Real) " +
                "(assert (or (< (- x y) 0) (> m 0)))",
            "(declare-const x Real) (declare-const y Real) (declare-const m Real) " +
                "(assert (or (not (<= (- y x) 0)) (not (<= m 0))))",
            "(declare-const x Real) (declare-const y Real) (declare-const m Real) " +
                "(assert (or (= (- x y) 0) (> m 0)))",
        )
        for (smt in variants) {
            val source = SmtLibPolynomial.parse(smt)
            val formula = PolynomialFormula.normalize(source.formula, arithmetic)
            val first = formula.booleanRegions(arithmetic, arithmeticPruning = false)
                .asSequence().filterNotNull().first()
            val witness = first.atoms.entries.single().let { (id, truth) -> formula.atoms[id].asserted(truth) }
            assertEquals(listOf(2), witness.polynomial.variables)
            assertEquals(PolynomialRelation.GT, witness.relation)
        }
    }

    @Test
    fun `negated strict disjunction matches direct strict disjunction on nonlinear regions`() {
        val base = "(assert (>= x2 0)) (assert (= (+ (* x0 x0) (* (- 2) x0) 2) x3))"
        val direct = unprobedSource("$base (assert (or (< x3 0) (> x2 0)))")
        // (-x3 <= 0) is x3 >= 0, so (not (<= (- x3) 0)) is the same unsatisfiable (x3 < 0) branch.
        val mirroredLe = unprobedSource("$base (assert (or (not (<= (- x3) 0)) (not (<= x2 0))))")
        val mirroredGe = unprobedSource("$base (assert (or (not (>= x3 0)) (not (<= x2 0))))")

        assertIs<QfNraResult.Unsatisfiable>(unprobedSource("$base (assert (not (<= (- x3) 0)))").solve())
        val directResult = assertIs<QfNraResult.Satisfiable>(direct.solve())
        for (mirrored in listOf(mirroredLe, mirroredGe)) {
            val mirroredResult = assertIs<QfNraResult.Satisfiable>(mirrored.solve())
            assertEquals(directResult.stats.booleanTheoryRegions, mirroredResult.stats.booleanTheoryRegions)
            assertEquals(directResult.stats.projectedPolynomials, mirroredResult.stats.projectedPolynomials)
            assertEquals(1, mirroredResult.assignment.realValue(2).rational?.signum())
        }
    }

    private fun pinnedBooleansWithConflictAndAtoms(pinnedBoolCount: Int, atomCount: Int): Pair<List<FormulaNode>, Int> {
        val nodes = ArrayList<FormulaNode>(pinnedBoolCount + atomCount + 7)
        // Guard g (0) and conflict variable c (1) come before pinned Booleans so the initial scan hits g first.
        nodes.add(FormulaNode.BooleanVariable(0))
        nodes.add(FormulaNode.BooleanVariable(1))
        for (i in 0 until pinnedBoolCount) nodes.add(FormulaNode.BooleanVariable(i + 2))
        val notG = nodes.size
        nodes.add(FormulaNode.Not(0))
        val notC = nodes.size
        nodes.add(FormulaNode.Not(1))
        val badBranch = nodes.size
        nodes.add(FormulaNode.Junction(conjunction = true, children = intArrayOf(notG, 1, notC)))
        val guardClause = nodes.size
        nodes.add(FormulaNode.Junction(conjunction = false, children = intArrayOf(badBranch, 0)))
        for (i in 0 until atomCount) nodes.add(FormulaNode.Atom(i))
        val rootChildren = IntArray(pinnedBoolCount + 1) { if (it < pinnedBoolCount) it + 2 else guardClause }
        val root = nodes.size
        nodes.add(FormulaNode.Junction(conjunction = true, children = rootChildren))
        return nodes to root
    }
}
