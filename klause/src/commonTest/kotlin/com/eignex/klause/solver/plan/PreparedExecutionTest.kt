package com.eignex.klause.solver.plan

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PreparedExecutionTest {
    private fun clauseProblem(factorCount: Int): Problem {
        val factors = Array<Factor>(factorCount) { index ->
            Clause(intArrayOf(Lit.make(0, true), Lit.make(index + 1, false)))
        }
        return Problem(
            numBoolVars = factorCount + 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = factors,
        )
    }

    private fun descriptor(
        semantics: String,
        responsibility: ComponentResponsibility,
        factors: List<Int>,
        participating: List<Int> = factors,
    ): ExecutionComponentDescriptor = ExecutionComponentDescriptor(
        semantics = semantics,
        responsibility = responsibility,
        factorIndices = factors,
        integerCoordinates = emptyList(),
        realCoordinates = emptyList(),
        participatingFactorIndices = participating,
    )

    private fun structure(
        model: Problem,
        components: List<ExecutionComponentDescriptor>,
    ): PreparedSourceStructure {
        val ownership = model.componentPlan(preferFinite = true)
        return PreparedSourceStructure(
            originalSource = model,
            execution = PreparedExecution.FiniteLinear(model, ownership),
            components = components,
            sourceBoolCount = model.numBoolVars,
            sourceIntCount = 0,
            sourceRealCount = 0,
            integerCoordinates = emptyList(),
            realCoordinates = emptyList(),
            operations = finiteOperations,
            factorProjections = ownership.factorProjections,
        )
    }

    @Test
    fun `single contiguous owner validates and resolves every canonical factor`() {
        val model = clauseProblem(4)
        val empty = descriptor("finite", ComponentResponsibility.FINITE, ComponentIndices.range(0))
        val owner = descriptor("boolean", ComponentResponsibility.BOOLEAN, ComponentIndices.range(4))

        val prepared = structure(model, listOf(empty, owner))

        for (index in 0 until 4) {
            assertSame(owner, prepared.factorOwner(index))
        }
        assertFailsWith<IllegalArgumentException> { prepared.factorOwner(-1) }
        assertFailsWith<IllegalArgumentException> { prepared.factorOwner(4) }
    }

    @Test
    fun `multiple contiguous owners validate regardless of descriptor order`() {
        val model = clauseProblem(6)
        val tail = descriptor("tail", ComponentResponsibility.COMPLETION, listOf(4, 5))
        val head = descriptor("head", ComponentResponsibility.FINITE, listOf(0, 1))
        val middle = descriptor(
            "middle",
            ComponentResponsibility.BOOLEAN,
            listOf(2, 3),
            participating = listOf(0, 2, 3, 5),
        )

        val prepared = structure(model, listOf(tail, head, middle))

        assertSame(head, prepared.factorOwner(0))
        assertSame(head, prepared.factorOwner(1))
        assertSame(middle, prepared.factorOwner(2))
        assertSame(middle, prepared.factorOwner(3))
        assertSame(tail, prepared.factorOwner(4))
        assertSame(tail, prepared.factorOwner(5))
    }

    @Test
    fun `non-contiguous and unsorted owners validate and resolve factor owners`() {
        val model = clauseProblem(5)
        val evens = descriptor("finite", ComponentResponsibility.FINITE, listOf(4, 0, 2))
        val odds = descriptor("boolean", ComponentResponsibility.BOOLEAN, listOf(1, 3))

        val prepared = structure(model, listOf(evens, odds))

        assertSame(evens, prepared.factorOwner(0))
        assertSame(odds, prepared.factorOwner(1))
        assertSame(evens, prepared.factorOwner(2))
        assertSame(odds, prepared.factorOwner(3))
        assertSame(evens, prepared.factorOwner(4))
    }

    @Test
    fun `empty canonical model accepts empty ownership and rejects stray factors`() {
        val model = clauseProblem(0)
        val empty = descriptor("finite", ComponentResponsibility.FINITE, emptyList())
        val prepared = structure(model, listOf(empty))
        assertFailsWith<IllegalArgumentException> { prepared.factorOwner(0) }

        assertFailsWith<IllegalArgumentException> {
            structure(model, listOf(descriptor("finite", ComponentResponsibility.FINITE, listOf(0))))
        }
        assertFailsWith<IllegalArgumentException> {
            structure(
                model,
                listOf(descriptor("finite", ComponentResponsibility.FINITE, emptyList(), participating = listOf(0))),
            )
        }
    }

    @Test
    fun `ownership validation rejects duplicate primary owners across contiguous and sparse sets`() {
        val model = clauseProblem(4)

        val contiguousOverlap = assertFailsWith<IllegalArgumentException> {
            structure(
                model,
                listOf(
                    descriptor("first", ComponentResponsibility.FINITE, listOf(0, 1, 2)),
                    descriptor("second", ComponentResponsibility.BOOLEAN, listOf(2, 3)),
                ),
            )
        }
        assertTrue(contiguousOverlap.message.orEmpty().contains("2"))

        val internalDuplicate = assertFailsWith<IllegalArgumentException> {
            structure(
                model,
                listOf(
                    descriptor("first", ComponentResponsibility.FINITE, listOf(0, 1, 1, 2)),
                    descriptor("second", ComponentResponsibility.BOOLEAN, listOf(3)),
                ),
            )
        }
        assertTrue(internalDuplicate.message.orEmpty().contains("1"))

        val sparseOverlap = assertFailsWith<IllegalArgumentException> {
            structure(
                model,
                listOf(
                    descriptor("first", ComponentResponsibility.FINITE, listOf(0, 2, 3)),
                    descriptor("second", ComponentResponsibility.BOOLEAN, listOf(1, 3)),
                ),
            )
        }
        assertTrue(sparseOverlap.message.orEmpty().contains("3"))

        val valid = structure(
            model,
            listOf(
                descriptor("first", ComponentResponsibility.FINITE, listOf(0, 2)),
                descriptor("second", ComponentResponsibility.BOOLEAN, listOf(1, 3)),
            ),
        )
        assertEquals("second", valid.factorOwner(3).semantics)
    }

    @Test
    fun `ownership validation rejects uncovered factors and out-of-range indices`() {
        val model = clauseProblem(4)

        assertFailsWith<IllegalArgumentException> {
            structure(model, listOf(descriptor("finite", ComponentResponsibility.FINITE, emptyList())))
        }
        assertFailsWith<IllegalArgumentException> {
            structure(model, listOf(descriptor("finite", ComponentResponsibility.FINITE, listOf(0, 1, 2))))
        }
        assertFailsWith<IllegalArgumentException> {
            structure(
                model,
                listOf(
                    descriptor("first", ComponentResponsibility.FINITE, listOf(0, 1)),
                    descriptor("second", ComponentResponsibility.BOOLEAN, listOf(3)),
                ),
            )
        }
        assertFailsWith<IllegalArgumentException> {
            structure(
                model,
                listOf(descriptor("finite", ComponentResponsibility.FINITE, listOf(0, 1, 2, 4))),
            )
        }
        assertFailsWith<IllegalArgumentException> {
            structure(
                model,
                listOf(descriptor("finite", ComponentResponsibility.FINITE, listOf(-1, 0, 1, 2))),
            )
        }
        assertFailsWith<IllegalArgumentException> {
            structure(
                model,
                listOf(
                    descriptor(
                        "finite",
                        ComponentResponsibility.FINITE,
                        ComponentIndices.range(4),
                        participating = listOf(0, 4),
                    ),
                ),
            )
        }

        val fixed = structure(
            model,
            listOf(
                descriptor(
                    "finite",
                    ComponentResponsibility.FINITE,
                    ComponentIndices.range(4),
                    participating = listOf(0, 3),
                ),
            ),
        )
        assertEquals("finite", fixed.factorOwner(3).semantics)
    }
}
