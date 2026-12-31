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
            "middle", ComponentResponsibility.BOOLEAN, listOf(2, 3), emptyList(), emptyList(),
            participatingFactorIndices = listOf(0, 2, 3, 5),
        )
        val plan = PreparedSourcePlan(
            model, PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true)),
            listOf(tail, head, middle), model.numBoolVars, 0, 0,
        )

        for (i in 0..1) assertSame(head, plan.factorOwner(i))
        for (i in 2..3) assertSame(middle, plan.factorOwner(i))
        for (i in 4..5) assertSame(tail, plan.factorOwner(i))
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

        for (i in 0..4) assertSame(if (i % 2 == 0) evens else odds, plan.factorOwner(i))
    }

    @Test
    fun `an empty model should reject stray ownership`() {
        val model = boolProblem(1)
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))
        val invalid = ExecutionComponentDescriptor(
            "finite", ComponentResponsibility.FINITE, listOf(0), emptyList(), emptyList(),
            participatingFactorIndices = emptyList(),
        )
        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(model, execution, listOf(invalid), model.numBoolVars, 0, 0)
        }
        val empty = ExecutionComponentDescriptor(
            "finite", ComponentResponsibility.FINITE, emptyList(), emptyList(), emptyList(),
        )
        PreparedSourcePlan(model, execution, listOf(empty), model.numBoolVars, 0, 0)
    }

    @Test
    fun `an empty model should reject stray participation`() {
        val model = boolProblem(1)
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))
        val invalid = ExecutionComponentDescriptor(
            "finite", ComponentResponsibility.FINITE, emptyList(), emptyList(), emptyList(),
            participatingFactorIndices = listOf(0),
        )
        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(model, execution, listOf(invalid), model.numBoolVars, 0, 0)
        }
        val empty = ExecutionComponentDescriptor(
            "finite", ComponentResponsibility.FINITE, emptyList(), emptyList(), emptyList(),
        )
        PreparedSourcePlan(model, execution, listOf(empty), model.numBoolVars, 0, 0)
    }

    @Test
    fun `ownership validation should reject duplicate or overlapping primary owners`() {
        val model = boolProblem(4, *Array(4) { Clause(intArrayOf(Lit.make(it, true))) })
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))
        val cases = listOf(
            "2" to (listOf(0, 1, 2) to listOf(2, 3)),
            "1" to (listOf(0, 1, 1, 2) to listOf(3)),
            "3" to (listOf(0, 2, 3) to listOf(1, 3)),
        )
        for ((duplicate, pair) in cases) {
            val owners = listOf(
                ExecutionComponentDescriptor("a", ComponentResponsibility.FINITE, pair.first, emptyList(), emptyList()),
                ExecutionComponentDescriptor(
                    "b", ComponentResponsibility.BOOLEAN, pair.second, emptyList(), emptyList(),
                ),
            )
            val failure = assertFailsWith<IllegalArgumentException> {
                PreparedSourcePlan(model, execution, owners, model.numBoolVars, 0, 0)
            }
            assertTrue(duplicate in failure.message.orEmpty())
        }
    }

    @Test
    fun `a model should reject incomplete primary ownership`() {
        val model = boolProblem(4, *Array(4) { Clause(intArrayOf(Lit.make(it, true))) })
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))
        val incomplete = listOf(
            listOf(
                ExecutionComponentDescriptor(
                    "a", ComponentResponsibility.FINITE, emptyList(), emptyList(), emptyList(),
                ),
            ),
            listOf(
                ExecutionComponentDescriptor(
                    "a", ComponentResponsibility.FINITE, listOf(0, 1, 2), emptyList(), emptyList(),
                ),
            ),
            listOf(
                ExecutionComponentDescriptor(
                    "a", ComponentResponsibility.FINITE, listOf(0, 1), emptyList(), emptyList(),
                ),
                ExecutionComponentDescriptor(
                    "b", ComponentResponsibility.BOOLEAN, listOf(3), emptyList(), emptyList(),
                ),
            ),
        )
        for (owners in incomplete) {
            assertFailsWith<IllegalArgumentException> {
                PreparedSourcePlan(model, execution, owners, model.numBoolVars, 0, 0)
            }
        }
        val first = ExecutionComponentDescriptor(
            "a", ComponentResponsibility.FINITE, listOf(0, 1), emptyList(), emptyList(),
        )
        val second = ExecutionComponentDescriptor(
            "b", ComponentResponsibility.BOOLEAN, listOf(2, 3), emptyList(), emptyList(),
        )
        val fixed = PreparedSourcePlan(model, execution, listOf(first, second), model.numBoolVars, 0, 0)
        assertSame(second, fixed.factorOwner(2))
    }

    @Test
    fun `a model should reject primary indices outside the model`() {
        val model = boolProblem(4, *Array(4) { Clause(intArrayOf(Lit.make(it, true))) })
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))
        for (bad in listOf(listOf(0, 1, 2, 4), listOf(-1, 0, 1, 2))) {
            val invalid = ExecutionComponentDescriptor(
                "a", ComponentResponsibility.FINITE, bad, emptyList(), emptyList(),
            )
            assertFailsWith<IllegalArgumentException> {
                PreparedSourcePlan(model, execution, listOf(invalid), model.numBoolVars, 0, 0)
            }
        }
        val owner = ExecutionComponentDescriptor(
            "a", ComponentResponsibility.FINITE, CompactIntList.range(4), emptyList(), emptyList(),
        )
        PreparedSourcePlan(model, execution, listOf(owner), model.numBoolVars, 0, 0)
    }

    @Test
    fun `participating factors should be inside the model`() {
        val model = boolProblem(4, *Array(4) { Clause(intArrayOf(Lit.make(it, true))) })
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))
        val invalid = ExecutionComponentDescriptor(
            "a", ComponentResponsibility.FINITE, CompactIntList.range(4), emptyList(), emptyList(),
            participatingFactorIndices = listOf(0, 4),
        )
        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(model, execution, listOf(invalid), model.numBoolVars, 0, 0)
        }
        val owner = ExecutionComponentDescriptor(
            "a", ComponentResponsibility.FINITE, CompactIntList.range(4), emptyList(), emptyList(),
            participatingFactorIndices = listOf(0, 3),
        )
        PreparedSourcePlan(model, execution, listOf(owner), model.numBoolVars, 0, 0)
    }
}
