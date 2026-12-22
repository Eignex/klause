package com.eignex.klause.formats.mps

import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class MpsModelTest {
    private val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())

    @Test
    fun `edited copies should preserve provenance from the first occurrence of each reference`() {
        val parsed = Mps.parse(
            "ROWS\n N COST\n L R1\n L R2\n L R3\nCOLUMNS\n" +
                " X R1 9007199254740993 R2 9007199254740992\n Y R3 9007199254740992\n Z COST 1\n W COST 1\n" +
                "RHS\n RHS R1 9007199254740993 R2 9007199254740992\n RHS R3 9007199254740992\n" +
                "BOUNDS\n UP B X 9007199254740993\n UP B Y 9007199254740992\n UP B Z 9007199254740992\nENDATA",
            exact,
        )
        val firstRow = parsed.constraints.first()
        val firstVariable = parsed.variables.first()
        val equalRow = firstRow.copy()
        val equalVariable = firstVariable.copy()
        val unrangedVariable = parsed.variables.last()
        // The aliased positions have the same binary64 projection and different exact source values.
        val original = MpsModel(
            parsed.name,
            parsed.sense,
            parsed.objective,
            listOf(firstVariable, firstVariable, equalVariable, unrangedVariable),
            listOf(firstRow, firstRow, equalRow),
            parsed.declaredSemantics,
        ).withSourceNumbers(assertNotNull(parsed.sourceNumbers()))

        val numbers = assertNotNull(original.copy(
            variables = listOf(unrangedVariable, equalVariable, firstVariable, firstVariable),
            constraints = listOf(equalRow, firstRow, firstRow),
        ).sourceNumbers())

        val exact = listOf("9007199254740992", "9007199254740993", "9007199254740993")
        assertEquals(listOf(null) + exact, numbers.variableBounds.map { it.second?.fraction?.toString() })
        assertEquals(listOf(false, true, true, true), numbers.explicitVariableRanges)
        assertEquals(exact, numbers.constraintCoefficients.map { it.single().fraction.toString() })
        assertEquals(exact, numbers.constraintBounds.map { it.second?.fraction?.toString() })
    }

    @Test
    fun `equal replacement entries should use their supplied doubles`() {
        val parsed = Mps.parse(
            "ROWS\n N COST\n L R\nCOLUMNS\n X R 9007199254740993\n" +
                "RHS\n RHS R 9007199254740993\nBOUNDS\n UP B X 9007199254740993\nENDATA",
            exact,
        )

        val numbers = assertNotNull(parsed.copy(
            variables = listOf(parsed.variables.single().copy()),
            constraints = listOf(parsed.constraints.single().copy()),
        ).sourceNumbers())

        val binary64 = "9007199254740992"
        val upper = numbers.variableBounds.single().second
        assertEquals(binary64, upper?.fraction?.toString())
        assertEquals(true, upper?.literalBound)
        assertEquals(binary64, numbers.constraintCoefficients.single().single().fraction.toString())
        assertEquals(binary64, numbers.constraintBounds.single().second?.fraction?.toString())
    }

    @Test
    fun `a coefficient edit that changes only the sign bit should drop parsed authority`() {
        val parsed = Mps.parse("ROWS\n N COST\n L R\nCOLUMNS\n X R -1e-400\nENDATA", exact)
        parsed.constraints.single().coeffs[0] = 0.0

        val coefficient = assertNotNull(parsed.copy().sourceNumbers()).constraintCoefficients.single().single()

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

        assertTrue(originalVariables.reads <= 3 * size, "Original variables read ${originalVariables.reads} times")
        assertTrue(originalRows.reads <= 3 * size, "Original rows read ${originalRows.reads} times")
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
