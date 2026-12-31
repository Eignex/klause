package com.eignex.klause.formats.xcsp3

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class XmlElementTest {

    @Test
    fun `predefined entities should decode in text and attributes`() {
        val e = parseXml("""<e note="a &lt; b &amp; c">x &gt; 0 &apos;ok&apos;</e>""")
        assertEquals("a < b & c", e.attr("note"))
        assertEquals("x > 0 'ok'", e.textContent)
    }

    @Test
    fun `CDATA should be read verbatim`() {
        val e = parseXml("<e><![CDATA[ raw < & > text ]]></e>")
        assertEquals(" raw < & > text ", e.textContent)
    }

    @Test
    fun `substituteParams should expand placeholders and reuse percent-free text verbatim`() {
        val template = parseXml("<t><a>%0 %1</a><b>no placeholder</b></t>")
        val out = template.substituteParams(listOf("x", "y"))
        assertEquals("x y", out.child("a")!!.textContent)
        assertEquals("no placeholder", out.child("b")!!.textContent)
    }

    @Test
    fun `explicitParamIndices should not merge parameter digits across element borders`() {
        assertEquals(setOf(0, 1), parseXml("<sum><list>%0 %1</list><coeffs>1 2</coeffs></sum>").explicitParamIndices())
        assertEquals(
            setOf(0),
            parseXml("<element><list>%...</list><index>%0</index><value>2</value></element>").explicitParamIndices(),
        )
        assertEquals(setOf(0, 2), parseXml("<t><a>%0</a><b>..%2</b></t>").explicitParamIndices())
    }

    @Test
    fun `malformed XML must fail before model interpretation`() {
        for ((invalid, valid) in listOf(
            "<a><b>1</c></a>" to "<a><b>1</b></a>",
            "<a/> trailing" to "<a/> ",
            "<a>&unknown;</a>" to "<a>&amp;</a>",
        )) {
            assertFailsWith<IllegalArgumentException>(invalid) { parseXml(invalid) }
            parseXml(valid)
        }
    }
}
