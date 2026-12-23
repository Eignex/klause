package com.eignex.klause.formats.smtlib

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertFailsWith

@RunWith(Parameterized::class)
class SmtGroundDatatypesParameterNamesTest(private val name: String) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun names(): List<Array<String>> = listOf(
            "Int",
            "Bool",
            "Real",
            "Array",
            "BitVec",
            "@private",
            ".private",
        ).map { arrayOf(it) }
    }

    @Test
    fun `datatype parameters cannot shadow theory sorts or reserved names`() {
        assertFailsWith<UnsupportedSmtException> {
            admitSmt("(declare-datatype D (par ($name) ((ctor))))")
        }
    }
}
