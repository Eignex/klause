package com.eignex.klause.schema

import com.eignex.klause.model.IntExpr
import com.eignex.skema.SchemaJson
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFails
import kotlin.test.assertFailsWith

class BuildersTest {
    @Test
    fun `all different should reject a pigeonhole violation`() {
        class S : VariableSchema() {
            val a by intVar(min = 0, max = 1)
            val b by intVar(min = 0, max = 1)
            val c by intVar(min = 0, max = 1)

            val pin by constraint { allDifferent(a, b, c) }
        }
        assertFails { S() }
    }

    @Test
    fun `portable helpers should encode to the shared expression keys`() {
        val a = IntHandle("a", -9, 9)
        val b = IntHandle("b", -9, 9)

        val encoded = listOf(a.abs(), a.min(b), a.max(b), a.pow(3), ifThenElse(a gt 0, a, b))
            .map { SchemaJson.encodeToString(IntExpr.serializer(), it) }

        assertEquals(
            listOf(
                """{"abs":{"ref":"a"}}""",
                """{"min":[{"ref":"a"},{"ref":"b"}]}""",
                """{"max":[{"ref":"a"},{"ref":"b"}]}""",
                """{"pow":[{"ref":"a"},3]}""",
                """{"if":[{"gt":[{"ref":"a"},0]},{"ref":"a"},{"ref":"b"}]}""",
            ),
            encoded,
        )
    }

    @Test
    fun `channel should reject an offset and index range that overflows Int`() {
        class Overflow : VariableSchema() {
            val x by intVar(Int.MIN_VALUE + 1, Int.MIN_VALUE + 1)
            val a by boolVar()
            val b by boolVar()
            val forceB by constraint { b.toExpr() }
            val link by constraint { channel(x - 1, listOf(a, b), Int.MAX_VALUE) }
        }

        assertFailsWith<IllegalArgumentException> { Overflow() }
    }
}
