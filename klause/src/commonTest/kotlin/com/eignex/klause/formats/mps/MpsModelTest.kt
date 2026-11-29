package com.eignex.klause.formats.mps

import com.eignex.klause.ir.ObjectiveSense
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class MpsModelTest {
    @Test
    fun `edited copies should preserve provenance from the first occurrence of each reference`() {
        val parsed = Mps.parse(
            "ROWS\n N COST\n L R1\n L R2\n L R3\nCOLUMNS\n" +
                " X R1 9007199254740993 R2 9007199254740992\n Y R3 9007199254740992\n Z COST 1\n" +
                "RHS\n RHS R1 9007199254740993 R2 9007199254740992\n RHS R3 9007199254740992\n" +
                "BOUNDS\n UP B X 9007199254740993\n UP B Y 9007199254740992\nENDATA",
        )
        val firstRow = parsed.constraints.first()
        val firstVariable = parsed.variables.first()
        val equalRow = firstRow.copy()
        val equalVariable = firstVariable.copy()
        val original = MpsModel(
            parsed.name, parsed.sense, parsed.objective,
            listOf(firstVariable, firstVariable, equalVariable), listOf(firstRow, firstRow, equalRow), parsed.semantics,
        ).withSourceNumbers(parsed.sourceNumbers())

        val numbers = original.copy(
            variables = listOf(equalVariable, firstVariable, firstVariable),
            constraints = listOf(equalRow, firstRow, firstRow),
        ).sourceNumbers()

        assertEquals(listOf(null, "9007199254740993", "9007199254740993"),
            numbers.variableBounds.map { it.second?.fraction?.toString() })
        assertEquals(listOf(false, true, true), numbers.explicitVariableRanges)
        val exact = listOf("9007199254740992", "9007199254740993", "9007199254740993")
        assertEquals(exact, numbers.constraintCoefficients.map { it.single().fraction.toString() })
        assertEquals(exact, numbers.constraintBounds.map { it.second?.fraction?.toString() })
    }

    @Test
    fun `a coefficient edit that changes only the sign bit should drop parsed authority`() {
        val parsed = Mps.parse("ROWS\n N COST\n L R\nCOLUMNS\n X R -1e-400\nENDATA")
        parsed.constraints.single().coeffs[0] = 0.0

        val coefficient = parsed.copy().sourceNumbers().constraintCoefficients.single().single()

        assertEquals("0", coefficient.fraction.toString())
    }

    @Test
    fun `one replacement should require only linear source list visits`() {
        val size = 64
        val objective = MpsObjective("", intArrayOf(), doubleArrayOf(), 0.0)
        val variables = List(size) { MpsVar("X$it", false, null, null) }
        val rows = List(size) { MpsConstraint("R$it", intArrayOf(), doubleArrayOf(), null, null) }
        val originalVariables = ReadCountingList(variables)
        val originalRows = ReadCountingList(rows)
        val snapshot = MpsSourceSnapshot(
            objective, intArrayOf(), longArrayOf(), originalVariables, originalRows,
            List(size) { intArrayOf() }, List(size) { longArrayOf() },
        )
        val source = MpsSourceNumbers(
            List(size) { null to null }, List(size) { emptyList() }, List(size) { null to null },
            emptyList(), MpsSourceNumber.ieee(0.0), snapshot = snapshot,
        )
        val editedRows = rows.toMutableList().apply { this[size / 2] = this[size / 2].copy() }

        source.reconciled(objective, variables, editedRows)

        assertTrue(originalVariables.reads <= 2 * size, "Original variables read ${originalVariables.reads} times")
        assertTrue(originalRows.reads <= 2 * size, "Original rows read ${originalRows.reads} times")
    }

    private class ReadCountingList<T>(private val entries: List<T>) : AbstractList<T>() {
        override val size: Int get() = entries.size
        var reads = 0
            private set

        override fun get(index: Int): T {
            reads++
            return entries[index]
        }
    }
}
