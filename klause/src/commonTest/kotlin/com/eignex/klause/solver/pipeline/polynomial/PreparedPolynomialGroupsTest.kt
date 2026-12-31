package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.solver.plan.default
import com.eignex.klause.solver.plan.extractGroupLayout
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class PreparedPolynomialGroupsTest {
    @Test
    fun `trivial pure clause blocks should resolve directly and remaining tiny finite blocks should coalesce`() {
        val trivialBlocks = 60
        val batchedBlocks = 40
        val factors = ArrayList<Factor>()
        var nextBool = 0
        for (i in 0 until trivialBlocks) {
            val a = nextBool++
            val b = nextBool++
            factors.add(Clause(intArrayOf(Lit.make(a, true), Lit.make(b, false))))
        }
        for (i in 0 until batchedBlocks) {
            val a = nextBool++
            val b = nextBool++
            factors.add(Clause(intArrayOf(Lit.make(a, true), Lit.make(b, true))))
            factors.add(Clause(intArrayOf(Lit.make(a, false), Lit.make(b, false))))
        }
        factors.add(Product.real(0, 0, 1))
        val model = realProblem(nextBool, factors)
        val selection = FactorProjectionProviders.default().prepare(model)
        val layout = selection.independentLayout(ExecutionControl.Never)
        val groupLayout = assertNotNull(selection.extractGroupLayout(layout.groups, ExecutionControl.Never))

        val prepared = preparePolynomialGroups(
            model, selection, groupLayout.groups, allowRefutation = true, stop = ExecutionControl.Never,
        )

        assertFalse(prepared.stopped)
        assertFalse(prepared.refuted)
        assertTrue(prepared.directCount > 0)
        assertTrue(prepared.batchedCount > 0)
        assertTrue(prepared.groups.size < groupLayout.groups.size)
        val witness = assertNotNull(prepared.directWitness)
        val assigned = BooleanArray(model.numBoolVars)
        val hasAssignment = BooleanArray(model.numBoolVars)
        for (i in witness.bools.indices) {
            val id = witness.bools[i]
            assertFalse(hasAssignment[id])
            hasAssignment[id] = true
            assigned[id] = witness.values[i]
        }
        val covered = BooleanArray(model.numFactors)
        for (fi in witness.factors) {
            assertFalse(covered[fi])
            covered[fi] = true
            val clause = model.factors[fi] as Clause
            assertTrue(
                clause.tautological || clause.literals.any { lit ->
                    val id = Lit.variable(lit)
                    hasAssignment[id] && Lit.evaluate(lit, assigned[id])
                },
            )
        }
        for (group in prepared.groups) {
            for (fi in group.factors) {
                assertFalse(covered[fi])
                covered[fi] = true
            }
        }
        assertTrue(covered.all { it })
    }

    @Test
    fun `contradictory single variable clause block should refute only when refutation is allowed`() {
        val model = realProblem(
            numBoolVars = 1,
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, true))),
                Clause(intArrayOf(Lit.make(0, false))),
                Product.real(0, 0, 1),
            ),
        )
        val selection = FactorProjectionProviders.default().prepare(model)
        val layout = selection.independentLayout(ExecutionControl.Never)
        val groupLayout = assertNotNull(selection.extractGroupLayout(layout.groups, ExecutionControl.Never))

        val complete = preparePolynomialGroups(
            model, selection, groupLayout.groups, allowRefutation = true, stop = ExecutionControl.Never,
        )
        val witnessOnly = preparePolynomialGroups(
            model, selection, groupLayout.groups, allowRefutation = false, stop = ExecutionControl.Never,
        )

        assertTrue(complete.refuted)
        assertFalse(witnessOnly.refuted)
        val remainingFactors = witnessOnly.groups.flatMap { it.factors.asList() }.toSet()
        assertTrue(0 in remainingFactors && 1 in remainingFactors && 2 in remainingFactors)
    }

    @Test
    fun `batching should stop promptly when cancellation triggers across many trivial clause blocks`() {
        val blockCount = 2_000
        val factors = ArrayList<Factor>(blockCount + 1)
        for (i in 0 until blockCount) {
            factors.add(Clause(intArrayOf(Lit.make(i, true))))
        }
        factors.add(Product.real(0, 0, 1))
        val model = realProblem(blockCount, factors)
        val selection = FactorProjectionProviders.default().prepare(model)
        val layout = selection.independentLayout(ExecutionControl.Never)
        val groupLayout = assertNotNull(selection.extractGroupLayout(layout.groups, ExecutionControl.Never))
        var polls = 0
        val cancelAfterTwo = ExecutionControl { ++polls > 2 }

        val prepared = preparePolynomialGroups(
            model, selection, groupLayout.groups, allowRefutation = true, stop = cancelAfterTwo,
        )

        assertTrue(prepared.stopped)
    }

    private fun realProblem(numBoolVars: Int, factors: List<Factor>): Problem = Problem.of(
        numBoolVars = numBoolVars,
        numIntVars = 0,
        intDomains = emptyArray(),
        factors = factors,
        numRealVars = 2,
        realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
        realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
    )
}
