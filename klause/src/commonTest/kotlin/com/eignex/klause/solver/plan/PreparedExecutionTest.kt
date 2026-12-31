package com.eignex.klause.solver.plan

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.util.collections.CompactIntList
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PreparedExecutionTest {
    @Test
    fun `single contiguous owner resolves every canonical factor`() {
        val model = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
        )
        val empty = ExecutionComponentDescriptor(
            "finite", ComponentResponsibility.FINITE, CompactIntList.range(0), emptyList(), emptyList(),
        )
        val owner = ExecutionComponentDescriptor(
            "boolean", ComponentResponsibility.BOOLEAN, CompactIntList.range(4), emptyList(), emptyList(),
        )

        val plan = PreparedSourcePlan(
            model, PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true)),
            listOf(empty, owner), model.numBoolVars, 0, 0,
        )

        for (index in 0 until 4) {
            assertSame(owner, plan.factorOwner(index))
        }
    }

    @Test
    fun `factorOwner rejects indices outside the canonical model`() {
        val model = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
        )
        val owner = ExecutionComponentDescriptor(
            "boolean", ComponentResponsibility.BOOLEAN, CompactIntList.range(4), emptyList(), emptyList(),
        )
        val plan = PreparedSourcePlan(
            model, PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true)),
            listOf(owner), model.numBoolVars, 0, 0,
        )

        assertFailsWith<IllegalArgumentException> { plan.factorOwner(-1) }
        assertFailsWith<IllegalArgumentException> { plan.factorOwner(4) }
        assertSame(owner, plan.factorOwner(3))
    }

    @Test
    fun `multiple contiguous owners resolve regardless of descriptor order`() {
        val model = boolProblem(
            6,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(5, true))),
        )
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
        val model = boolProblem(
            5,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, true))),
        )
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
    fun `empty canonical model accepts empty ownership`() {
        val model = boolProblem(1)
        val empty = ExecutionComponentDescriptor(
            "finite", ComponentResponsibility.FINITE, emptyList(), emptyList(), emptyList(),
        )

        val plan = PreparedSourcePlan(
            model, PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true)),
            listOf(empty), model.numBoolVars, 0, 0,
        )

        assertFailsWith<IllegalArgumentException> { plan.factorOwner(0) }
    }

    @Test
    fun `empty canonical model rejects stray primary ownership`() {
        val model = boolProblem(1)
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(
                model,
                execution,
                listOf(
                    ExecutionComponentDescriptor(
                        "finite", ComponentResponsibility.FINITE, listOf(0), emptyList(), emptyList(),
                    ),
                ),
                model.numBoolVars,
                0,
                0,
            )
        }
        PreparedSourcePlan(
            model,
            execution,
            listOf(
                ExecutionComponentDescriptor(
                    "finite", ComponentResponsibility.FINITE, emptyList(), emptyList(), emptyList(),
                ),
            ),
            model.numBoolVars,
            0,
            0,
        )
    }

    @Test
    fun `empty canonical model rejects stray participating factors`() {
        val model = boolProblem(1)
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(
                model,
                execution,
                listOf(
                    ExecutionComponentDescriptor(
                        "finite",
                        ComponentResponsibility.FINITE,
                        emptyList(),
                        emptyList(),
                        emptyList(),
                        participatingFactorIndices = listOf(0),
                    ),
                ),
                model.numBoolVars,
                0,
                0,
            )
        }
        PreparedSourcePlan(
            model,
            execution,
            listOf(
                ExecutionComponentDescriptor(
                    "finite", ComponentResponsibility.FINITE, emptyList(), emptyList(), emptyList(),
                ),
            ),
            model.numBoolVars,
            0,
            0,
        )
    }

    @Test
    fun `ownership validation rejects overlapping contiguous primary owners`() {
        val model = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
        )
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        val failure = assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(
                model,
                execution,
                listOf(
                    ExecutionComponentDescriptor(
                        "first", ComponentResponsibility.FINITE, listOf(0, 1, 2), emptyList(), emptyList(),
                    ),
                    ExecutionComponentDescriptor(
                        "second", ComponentResponsibility.BOOLEAN, listOf(2, 3), emptyList(), emptyList(),
                    ),
                ),
                model.numBoolVars,
                0,
                0,
            )
        }

        assertTrue(failure.message.orEmpty().contains("2"))
    }

    @Test
    fun `ownership validation rejects duplicate factor indices within one component`() {
        val model = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
        )
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        val failure = assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(
                model,
                execution,
                listOf(
                    ExecutionComponentDescriptor(
                        "first", ComponentResponsibility.FINITE, listOf(0, 1, 1, 2), emptyList(), emptyList(),
                    ),
                    ExecutionComponentDescriptor(
                        "second", ComponentResponsibility.BOOLEAN, listOf(3), emptyList(), emptyList(),
                    ),
                ),
                model.numBoolVars,
                0,
                0,
            )
        }

        assertTrue(failure.message.orEmpty().contains("1"))
    }

    @Test
    fun `ownership validation rejects overlapping sparse primary owners`() {
        val model = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
        )
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        val failure = assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(
                model,
                execution,
                listOf(
                    ExecutionComponentDescriptor(
                        "first", ComponentResponsibility.FINITE, listOf(0, 2, 3), emptyList(), emptyList(),
                    ),
                    ExecutionComponentDescriptor(
                        "second", ComponentResponsibility.BOOLEAN, listOf(1, 3), emptyList(), emptyList(),
                    ),
                ),
                model.numBoolVars,
                0,
                0,
            )
        }

        assertTrue(failure.message.orEmpty().contains("3"))
    }

    @Test
    fun `ownership validation rejects models with no primary owners`() {
        val model = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
        )
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(
                model,
                execution,
                listOf(
                    ExecutionComponentDescriptor(
                        "finite", ComponentResponsibility.FINITE, emptyList(), emptyList(), emptyList(),
                    ),
                ),
                model.numBoolVars,
                0,
                0,
            )
        }
        val fixed = PreparedSourcePlan(
            model,
            execution,
            listOf(
                ExecutionComponentDescriptor(
                    "finite", ComponentResponsibility.FINITE, CompactIntList.range(4), emptyList(), emptyList(),
                ),
            ),
            model.numBoolVars,
            0,
            0,
        )
        assertEquals("finite", fixed.factorOwner(0).semantics)
    }

    @Test
    fun `ownership validation rejects partial contiguous primary coverage`() {
        val model = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
        )
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(
                model,
                execution,
                listOf(
                    ExecutionComponentDescriptor(
                        "finite", ComponentResponsibility.FINITE, listOf(0, 1, 2), emptyList(), emptyList(),
                    ),
                ),
                model.numBoolVars,
                0,
                0,
            )
        }
        val fixed = PreparedSourcePlan(
            model,
            execution,
            listOf(
                ExecutionComponentDescriptor(
                    "finite", ComponentResponsibility.FINITE, listOf(0, 1, 2, 3), emptyList(), emptyList(),
                ),
            ),
            model.numBoolVars,
            0,
            0,
        )
        assertEquals("finite", fixed.factorOwner(3).semantics)
    }

    @Test
    fun `ownership validation rejects a gap between contiguous primary owners`() {
        val model = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
        )
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(
                model,
                execution,
                listOf(
                    ExecutionComponentDescriptor(
                        "first", ComponentResponsibility.FINITE, listOf(0, 1), emptyList(), emptyList(),
                    ),
                    ExecutionComponentDescriptor(
                        "second", ComponentResponsibility.BOOLEAN, listOf(3), emptyList(), emptyList(),
                    ),
                ),
                model.numBoolVars,
                0,
                0,
            )
        }
        val fixed = PreparedSourcePlan(
            model,
            execution,
            listOf(
                ExecutionComponentDescriptor(
                    "first", ComponentResponsibility.FINITE, listOf(0, 1), emptyList(), emptyList(),
                ),
                ExecutionComponentDescriptor(
                    "second", ComponentResponsibility.BOOLEAN, listOf(2, 3), emptyList(), emptyList(),
                ),
            ),
            model.numBoolVars,
            0,
            0,
        )
        assertEquals("second", fixed.factorOwner(2).semantics)
    }

    @Test
    fun `ownership validation rejects primary factor indices above the model size`() {
        val model = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
        )
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(
                model,
                execution,
                listOf(
                    ExecutionComponentDescriptor(
                        "finite", ComponentResponsibility.FINITE, listOf(0, 1, 2, 4), emptyList(), emptyList(),
                    ),
                ),
                model.numBoolVars,
                0,
                0,
            )
        }
        val fixed = PreparedSourcePlan(
            model,
            execution,
            listOf(
                ExecutionComponentDescriptor(
                    "finite", ComponentResponsibility.FINITE, listOf(0, 1, 2, 3), emptyList(), emptyList(),
                ),
            ),
            model.numBoolVars,
            0,
            0,
        )
        assertEquals("finite", fixed.factorOwner(3).semantics)
    }

    @Test
    fun `ownership validation rejects negative primary factor indices`() {
        val model = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
        )
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(
                model,
                execution,
                listOf(
                    ExecutionComponentDescriptor(
                        "finite", ComponentResponsibility.FINITE, listOf(-1, 0, 1, 2), emptyList(), emptyList(),
                    ),
                ),
                model.numBoolVars,
                0,
                0,
            )
        }
        val fixed = PreparedSourcePlan(
            model,
            execution,
            listOf(
                ExecutionComponentDescriptor(
                    "finite", ComponentResponsibility.FINITE, listOf(0, 1, 2, 3), emptyList(), emptyList(),
                ),
            ),
            model.numBoolVars,
            0,
            0,
        )
        assertEquals("finite", fixed.factorOwner(0).semantics)
    }

    @Test
    fun `ownership validation rejects out-of-range participating factor indices`() {
        val model = boolProblem(
            4,
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(3, true))),
        )
        val execution = PreparedExecution.FiniteLinear(model, model.componentPlan(preferFinite = true))

        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(
                model,
                execution,
                listOf(
                    ExecutionComponentDescriptor(
                        "finite",
                        ComponentResponsibility.FINITE,
                        CompactIntList.range(4),
                        emptyList(),
                        emptyList(),
                        participatingFactorIndices = listOf(0, 4),
                    ),
                ),
                model.numBoolVars,
                0,
                0,
            )
        }
        val fixed = PreparedSourcePlan(
            model,
            execution,
            listOf(
                ExecutionComponentDescriptor(
                    "finite",
                    ComponentResponsibility.FINITE,
                    CompactIntList.range(4),
                    emptyList(),
                    emptyList(),
                    participatingFactorIndices = listOf(0, 3),
                ),
            ),
            model.numBoolVars,
            0,
            0,
        )
        assertEquals("finite", fixed.factorOwner(3).semantics)
    }
}
