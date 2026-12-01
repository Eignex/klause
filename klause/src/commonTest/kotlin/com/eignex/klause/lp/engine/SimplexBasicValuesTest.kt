package com.eignex.klause.lp.engine

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull

class SimplexBasicValuesTest {
    @Test
    fun `retaining borrowed values should fund a private copy before writing`() {
        val builder = LpBuilder()
        val column = builder.addVar(0, 3)
        builder.addRow(intArrayOf(column), longArrayOf(1), Relation.LE, 3)
        val model = assertNotNull(LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            .ownerWorkingModel())
        val numerical = LpScalingView.create(model)
        val originalValues = doubleArrayOf(1.0)
        val originalSeats = arrayOf(VarStatus.BASIC, VarStatus.AT_LOWER)
        val nextValues = doubleArrayOf(2.0)
        val nextSeats = arrayOf(VarStatus.AT_UPPER, VarStatus.BASIC)
        val copyWork = model.m.toLong() + model.numVars

        for (writeParent in listOf(false, true)) {
            val parent = SimplexBasicValues()
            val child = SimplexBasicValues()
            parent.seed(model, numerical, originalValues.copyOf(), originalSeats.copyOf())
            parent.shareWith(child)
            val writer = if (writeParent) parent else child
            val reader = if (writeParent) child else parent
            val work = LpWork().also { it.reset(copyWork - 1L) }

            assertFailsWith<LpWorkExhausted> { writer.retain(model, numerical, nextSeats, nextValues, work) }
            assertContentEquals(originalValues, assertNotNull(writer.values))
            work.reset(copyWork)
            writer.retain(model, numerical, nextSeats, nextValues, work)

            assertEquals(copyWork, work.ops)
            assertContentEquals(nextValues, assertNotNull(writer.values))
            assertContentEquals(nextSeats, assertNotNull(writer.status))
            assertContentEquals(originalValues, assertNotNull(reader.values))
            assertContentEquals(originalSeats, assertNotNull(reader.status))
        }
    }
}
