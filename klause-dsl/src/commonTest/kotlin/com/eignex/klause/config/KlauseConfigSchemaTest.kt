package com.eignex.klause.config

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class KlauseConfigSchemaTest {
    @Test
    fun `global source policy keys should reject overrides`() {
        val names = listOf("pinAbsentOptVars", "unboundedIntLo", "unboundedIntHi", "floatBuckets", "floatScale",
            "unboundedFloatLo", "unboundedFloatHi")
        val keys = KlauseConfigSchema.keys.map { it.name }.toSet()

        for (name in names) {
            val property = klausePropertyKey(name)
            val error = assertFailsWith<IllegalArgumentException> {
                KlauseConfig.fromProps(KlauseConfig.DEFAULT) { if (it == property) "1" else null }
            }

            assertTrue(name !in keys)
            assertTrue(property in error.message.orEmpty())
        }
    }

    @Test
    fun `config schema property keys match core config keys`() {
        assertEquals(KlauseConfig.propertyKeys, KlauseConfigSchema.keys.map { it.propertyKey })
    }
}
