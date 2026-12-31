package com.eignex.klause.solver.plan

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.util.collections.CompactIntList
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PreparedExecutionTest {
    @Test
    fun `multiple contiguous owners resolve regardless of descriptor order`() {
        val model = boolProblem(6, *Array(6) { Clause(intArrayOf(Lit.make(it, true))) })
        val tail = ExecutionComponentDescriptor(
            "tail", ComponentResponsibility.COMPLETION, listOf(4, 5), emptyList(), emptyList(),
        )
        val head = ExecutionComponentDescriptor(
            "head", ComponentResponsibility.FINITE, listOf(0, 1), emptyList(), emptyList(),
        )
        val middle = ExecutionComponentDescriptor(
            "middle",
            ComponentResponsibility.BOOLEAN,
            listOf(2, 3),
            emptyList(),
            emptyList(),
            participatingFactorIndices = listOf(0, 2, 3, 5),
        )

        val plan = PreparedSourcePlan(
            model, PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true)),
            listOf(tail, head, middle), model.numBoolVars, 0, 0,
        )

        assertSame(head, plan.factorOwner(0))
        assertSame(head, plan.factorOwner(1))
        assertSame(middle, plan.factorOwner(2))
        assertSame(middle, plan.factorOwner(3))
        assertSame(tail, plan.factorOwner(4))
        assertSame(tail, plan.factorOwner(5))
    }

    @Test
    fun `non-contiguous and unsorted owners resolve every canonical factor`() {
        val model = boolProblem(5, *Array(5) { Clause(intArrayOf(Lit.make(it, true))) })
        val evens = ExecutionComponentDescriptor(
            "finite", ComponentResponsibility.FINITE, listOf(4, 0, 2), emptyList(), emptyList(),
        )
        val odds = ExecutionComponentDescriptor(
            "boolean", ComponentResponsibility.BOOLEAN, listOf(1, 3), emptyList(), emptyList(),
        )

        val plan = PreparedSourcePlan(
            model, PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true)),
            listOf(evens, odds), model.numBoolVars, 0, 0,
        )

        assertSame(evens, plan.factorOwner(0))
        assertSame(odds, plan.factorOwner(1))
        assertSame(evens, plan.factorOwner(2))
        assertSame(odds, plan.factorOwner(3))
        assertSame(evens, plan.factorOwner(4))
    }

    @Test
    fun `an empty model should reject stray ownership or participation`() {
        val model = boolProblem(1)
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        val none = emptyList<Int>()
        for ((owned, participating) in listOf(listOf(0) to none, none to listOf(0))) {
            val invalid = ExecutionComponentDescriptor(
                "finite", ComponentResponsibility.FINITE, owned, emptyList(), emptyList(),
                participatingFactorIndices = participating,
            )
            assertFailsWith<IllegalArgumentException> {
                PreparedSourcePlan(model, execution, listOf(invalid), model.numBoolVars, 0, 0)
            }
        }
        val empty = ExecutionComponentDescriptor(
            "finite", ComponentResponsibility.FINITE, emptyList(), emptyList(), emptyList(),
        )
        PreparedSourcePlan(model, execution, listOf(empty), model.numBoolVars, 0, 0)
    }

    @Test
    fun `a factor should not be owned twice`() {
        val model = boolProblem(4, *Array(4) { Clause(intArrayOf(Lit.make(it, true))) })
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        for ((first, second, duplicate) in listOf(
            Triple(listOf(0, 1, 2), listOf(2, 3), 2),
            Triple(listOf(0, 1, 1, 2), listOf(3), 1),
            Triple(listOf(0, 2, 3), listOf(1, 3), 3),
        )) {
            val owners = listOf(
                ExecutionComponentDescriptor(
                    "first", ComponentResponsibility.FINITE, first, emptyList(), emptyList(),
                ),
                ExecutionComponentDescriptor(
                    "second", ComponentResponsibility.BOOLEAN, second, emptyList(), emptyList(),
                ),
            )

            val failure = assertFailsWith<IllegalArgumentException> {
                PreparedSourcePlan(model, execution, owners, model.numBoolVars, 0, 0)
            }

            assertTrue(duplicate.toString() in failure.message.orEmpty())
        }
    }

    @Test
    fun `a sole owner should cover exactly the model factors`() {
        val model = boolProblem(4, *Array(4) { Clause(intArrayOf(Lit.make(it, true))) })
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        for (indices in listOf(emptyList(), listOf(0, 1, 2), listOf(0, 1, 2, 4), listOf(-1, 0, 1, 2))) {
            val invalid = ExecutionComponentDescriptor(
                "finite", ComponentResponsibility.FINITE, indices, emptyList(), emptyList(),
            )
            assertFailsWith<IllegalArgumentException>("indices=$indices") {
                PreparedSourcePlan(model, execution, listOf(invalid), model.numBoolVars, 0, 0)
            }
        }
        val owner = ExecutionComponentDescriptor(
            "finite", ComponentResponsibility.FINITE, CompactIntList.range(4), emptyList(), emptyList(),
        )
        PreparedSourcePlan(model, execution, listOf(owner), model.numBoolVars, 0, 0)
    }

    @Test
    fun `a gap between primary owners should be rejected`() {
        val model = boolProblem(4, *Array(4) { Clause(intArrayOf(Lit.make(it, true))) })
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))
        val first = ExecutionComponentDescriptor(
            "first", ComponentResponsibility.FINITE, listOf(0, 1), emptyList(), emptyList(),
        )
        val tail = ExecutionComponentDescriptor(
            "second", ComponentResponsibility.BOOLEAN, listOf(3), emptyList(), emptyList(),
        )

        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(model, execution, listOf(first, tail), model.numBoolVars, 0, 0)
        }
        val second = ExecutionComponentDescriptor(
            "second", ComponentResponsibility.BOOLEAN, listOf(2, 3), emptyList(), emptyList(),
        )
        val fixed = PreparedSourcePlan(model, execution, listOf(first, second), model.numBoolVars, 0, 0)
        assertSame(second, fixed.factorOwner(2))
    }

    @Test
    fun `participating factors should be inside the model`() {
        val model = boolProblem(4, *Array(4) { Clause(intArrayOf(Lit.make(it, true))) })
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))
        val invalid = ExecutionComponentDescriptor(
            "finite", ComponentResponsibility.FINITE, CompactIntList.range(4), emptyList(), emptyList(),
            participatingFactorIndices = listOf(0, 4),
        )

        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(model, execution, listOf(invalid), model.numBoolVars, 0, 0)
        }
        val owner = ExecutionComponentDescriptor(
            "finite", ComponentResponsibility.FINITE, CompactIntList.range(4), emptyList(), emptyList(),
            participatingFactorIndices = listOf(0, 3),
        )
        PreparedSourcePlan(model, execution, listOf(owner), model.numBoolVars, 0, 0)
    }
}
