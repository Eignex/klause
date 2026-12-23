package com.eignex.klause.formats.smtlib

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertFailsWith

@RunWith(Parameterized::class)
class SmtGroundDatatypesNamespaceTest(private val source: String) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun sources(): List<Array<String>> = listOf(
            "(declare-datatypes ((A 0) (B 0)) (((same)) ((same))))",
            "(declare-datatype A ((a (field Int)) (b (field Bool))))",
            "(declare-const ctor Int) (declare-datatype A ((ctor)))",
        ).map { arrayOf(it) }
    }

    @Test
    fun `datatype function names share one global namespace`() {
        assertFailsWith<UnsupportedSmtException> { admitSmt(source) }
    }
}
