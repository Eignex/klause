package com.eignex.klause.bench.source

import java.io.StringWriter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class NetlibEmpsTest {
    private val sampleMpc = """
        NAME          TINY
                2        2        2        3        1        1        0        0
                1        1        2
        de
        NOBJ
        LR1
        8X1
        99;c
        8X2
        ;;
        8RHS
        ;e
        8BND
        99e
         /w]_"`OTyDw
    """.trimIndent() + "\n"

    @Test
    fun `expanding valid Netlib MPC produces standard MPS`() {
        val out = StringWriter()

        NetlibEmps.expand(sampleMpc.reader().buffered(), out)

        val expected = """
            NAME          TINY
            ROWS
             N  OBJ
             L  R1
            COLUMNS
                X1        OBJ                 2.   R1                  1.
                X2        R1                  3.
            RHS
                RHS       R1                  3.
            BOUNDS
             UP BND       X1                  3.
            ENDATA
        """.trimIndent() + "\n"
        assertEquals(expected, out.toString())
    }

    @Test
    fun `corrupted MPC checksum is rejected`() {
        val broken = sampleMpc.replace(""" /w]_"`OTyDw""", " 00000000000")

        assertFailsWith<IllegalStateException> {
            NetlibEmps.expand(broken.reader().buffered(), StringWriter())
        }
    }
}
