package com.eignex.klause.compile

import com.eignex.klause.model.FloatLinearConstraint
import com.eignex.klause.model.FloatSpec
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.SchemaEntry
import com.eignex.skema.SchemaDef
import kotlin.test.Test
import kotlin.test.assertFailsWith

class SchemaFloatPolicyTest {
    @Test
    fun `a constant strict contradiction should remain false beside an exact component`() {
        val definition = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to FloatSpec(0.0, 1.0),
                "row" to NamedConstraint(FloatLinearConstraint(doubleArrayOf(), emptyList(), IntCmpOp.LT, 0.0)),
            ),
        )

        assertFailsWith<IllegalArgumentException> { definition.compile() }
    }
}
