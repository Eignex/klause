package com.eignex.klause.solver.plan

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.util.collections.CompactIntList
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PreparedExecutionTest {
    private fun unitModel(count: Int): Problem =
        boolProblem(maxOf(1, count), *Array(count) { Clause(intArrayOf(Lit.make(it, true))) })

    private fun descriptor(
        name: String,
        factors: List<Int>,
        responsibility: ComponentResponsibility = ComponentResponsibility.FINITE,
        participating: List<Int> = factors,
    ) = ExecutionComponentDescriptor(name, responsibility, factors, emptyList(), emptyList(),
        participatingFactorIndices = participating)

    private fun plan(model: Problem, vararg descriptors: ExecutionComponentDescriptor) = PreparedSourcePlan(
        model, PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true)),
        descriptors.toList(), model.numBoolVars, 0, 0,
    )

    @Test
    fun `multiple contiguous owners resolve regardless of descriptor order`() {
        val model = unitModel(6)
        val tail = descriptor("tail", listOf(4, 5), ComponentResponsibility.COMPLETION)
        val head = descriptor("head", listOf(0, 1))
        val middle = descriptor("middle", listOf(2, 3), ComponentResponsibility.BOOLEAN, listOf(0, 2, 3, 5))

        val result = plan(model, tail, head, middle)

        for (i in 0..1) assertSame(head, result.factorOwner(i))
        for (i in 2..3) assertSame(middle, result.factorOwner(i))
        for (i in 4..5) assertSame(tail, result.factorOwner(i))
    }

    @Test
    fun `non-contiguous and unsorted owners resolve every canonical factor`() {
        val model = unitModel(5)
        val evens = descriptor("finite", listOf(4, 0, 2))
        val odds = descriptor("boolean", listOf(1, 3), ComponentResponsibility.BOOLEAN)

        val result = plan(model, evens, odds)

        for (i in 0..4) assertSame(if (i % 2 == 0) evens else odds, result.factorOwner(i))
    }

    @Test
    fun `an empty model should reject stray ownership and participation`() {
        val model = unitModel(0)
        val valid = descriptor("finite", emptyList())

        for (invalid in listOf(
            descriptor("finite", listOf(0), participating = emptyList()),
            descriptor("finite", emptyList(), participating = listOf(0)),
        )) {
            assertFailsWith<IllegalArgumentException> { plan(model, invalid) }
        }
        plan(model, valid)
    }

    @Test
    fun `ownership validation should reject duplicate and overlapping primary owners`() {
        val model = unitModel(4)
        val cases = listOf(
            "2" to listOf(descriptor("a", listOf(0, 1, 2)), descriptor("b", listOf(2, 3))),
            "1" to listOf(descriptor("a", listOf(0, 1, 1, 2)), descriptor("b", listOf(3))),
            "3" to listOf(descriptor("a", listOf(0, 2, 3)), descriptor("b", listOf(1, 3))),
        )
        for ((duplicate, owners) in cases) {
            val failure = assertFailsWith<IllegalArgumentException> { plan(model, *owners.toTypedArray()) }
            assertTrue(duplicate in failure.message.orEmpty())
        }
    }

    @Test
    fun `invalid primary coverage and out-of-range indices should be rejected`() {
        val model = unitModel(4)
        val invalidSets = listOf(
            listOf(descriptor("a", emptyList())),
            listOf(descriptor("a", listOf(0, 1, 2))),
            listOf(descriptor("a", listOf(0, 1, 2, 4))),
            listOf(descriptor("a", listOf(-1, 0, 1, 2))),
            listOf(descriptor("a", listOf(0, 1)), descriptor("b", listOf(3))),
            listOf(descriptor("a", CompactIntList.range(4), participating = listOf(0, 4))),
        )
        for (invalid in invalidSets) {
            assertFailsWith<IllegalArgumentException> { plan(model, *invalid.toTypedArray()) }
        }
        val valid = plan(
            model,
            descriptor("a", listOf(0, 1)),
            descriptor("b", listOf(2, 3), ComponentResponsibility.BOOLEAN, listOf(0, 3)),
        )
        assertSame(valid.components[1], valid.factorOwner(2))
    }
}
