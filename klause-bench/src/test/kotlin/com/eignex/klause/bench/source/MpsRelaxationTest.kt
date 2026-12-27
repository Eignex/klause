package com.eignex.klause.bench.source

import com.eignex.klause.formats.mps.Mps
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse

class MpsRelaxationTest {
    @Test
    fun `relaxing integrality preserves continuous bounds and default binary bounds`() {
        val source = """
NAME mip
OBJSENSE
 MIN
ROWS
 N cost
 L limit
COLUMNS
 MARK0 'MARKER' 'INTORG'
 x_def cost 1 limit 2
 x_ui cost 2 limit 1
 x_neg_ui cost 3 limit 1
 x_li cost 4 limit 1
 MARK1 'MARKER' 'INTEND'
 x_bv cost 5 limit 1
 x_cont cost 6 limit 1
RHS
 rhs limit 10
BOUNDS
 UI bnd x_ui 7
 UI bnd x_neg_ui -2
 LI bnd x_li 3
 BV bnd x_bv
 FR bnd x_cont
ENDATA
        """.trimIndent()
        val baseline = Mps.parse(source)

        val relaxed = MpsRelaxation.transform(source)
        val model = Mps.parse(relaxed)

        assertEquals(baseline.variables.size, model.variables.size)
        for ((expected, actual) in baseline.variables.zip(model.variables)) {
            assertEquals(expected.name, actual.name)
            assertFalse(actual.integer, actual.name)
            assertEquals(expected.lower, actual.lower, actual.name)
            assertEquals(expected.upper, actual.upper, actual.name)
        }
        assertEquals(baseline.objective.indices.toList(), model.objective.indices.toList())
        assertEquals(baseline.objective.coeffs.toList(), model.objective.coeffs.toList())
        assertEquals(baseline.objective.constant, model.objective.constant)
        assertEquals(relaxed, MpsRelaxation.transform(relaxed))
    }

    @Test
    fun `relaxing marker binary columns without a bounds section creates bounds`() {
        val source = """
            NAME no_bounds
            ROWS
             N obj
             L row
            COLUMNS
             M0 'MARKER' 'INTORG'
             x obj 1 row 1
             M1 'MARKER' 'INTEND'
            RHS
             rhs row 1
            ENDATA
        """.trimIndent()

        val model = Mps.parse(MpsRelaxation.transform(source))

        assertEquals(1, model.variables.size)
        assertFalse(model.variables.single().integer)
        assertEquals(0.0, model.variables.single().lower)
        assertEquals(1.0, model.variables.single().upper)
    }

    @Test
    fun `relaxing should not promote an alternative bound set`() {
        val source = """
            ROWS
             N obj
             L row
            COLUMNS
             x obj 1 row 1
            RHS
             rhs row 5
            BOUNDS
             UI first x 4
             UI second x 9
            ENDATA
        """.trimIndent()

        val model = Mps.parse(MpsRelaxation.transform(source))

        assertFalse(model.variables.single().integer)
        assertEquals(0.0, model.variables.single().lower)
        assertEquals(4.0, model.variables.single().upper)
    }

    @Test
    fun `relaxing rejects models with indicator sections`() {
        val source = """
            ROWS
             N obj
             L row
            COLUMNS
             M0 'MARKER' 'INTORG'
             b obj 1 row 1
             M1 'MARKER' 'INTEND'
            RHS
             rhs row 1
            INDICATORS
             IF row b 1
            ENDATA
        """.trimIndent()

        assertFailsWith<IllegalArgumentException> { MpsRelaxation.transform(source) }
    }

    @Test
    fun `relaxing semi-variables includes zero regardless of bound record order`() {
        val source = """
            ROWS
             N obj
             L row
            COLUMNS
             x_lo_then_si obj 1 row 1
             x_si_then_lo obj 1 row 1
             x_neg_lo obj 1 row 1
             x_default_sc obj 1 row 1
             x_fx_then_sc obj 1 row 1
            RHS
             rhs row 20
            BOUNDS
             LO bnd x_lo_then_si 3
             SI bnd x_lo_then_si 5
             SI bnd x_si_then_lo 5
             LO bnd x_si_then_lo 3
             LO bnd x_neg_lo -2
             SC bnd x_neg_lo 5
             SC bnd x_default_sc 6
             FX bnd x_fx_then_sc 4
             SC bnd x_fx_then_sc 8
            ENDATA
        """.trimIndent()

        val relaxed = MpsRelaxation.transform(source)
        val model = Mps.parse(relaxed)
        val byName = model.variables.associateBy { it.name }

        for (v in model.variables) {
            assertFalse(v.integer, v.name)
        }
        assertEquals(0.0 to 5.0, byName.getValue("x_lo_then_si").let { it.lower to it.upper })
        assertEquals(0.0 to 5.0, byName.getValue("x_si_then_lo").let { it.lower to it.upper })
        assertEquals(-2.0 to 5.0, byName.getValue("x_neg_lo").let { it.lower to it.upper })
        assertEquals(0.0 to 6.0, byName.getValue("x_default_sc").let { it.lower to it.upper })
        assertEquals(0.0 to 8.0, byName.getValue("x_fx_then_sc").let { it.lower to it.upper })
        assertEquals(relaxed, MpsRelaxation.transform(relaxed))
    }

    @Test
    fun `relaxing normalizes MPS D exponent notation before checking bound signs`() {
        val source = """
            ROWS
             N obj
             L row
            COLUMNS
             x_neg_ui obj 1 row 1
             x_semi_d obj 1 row 1
             x_fx_d obj 1 row 1
            RHS
             rhs row 20
            BOUNDS
             UI bnd x_neg_ui -2D0
             LO bnd x_semi_d 3d0
             SI bnd x_semi_d 5D0
             FX bnd x_fx_d 4D0
             SC bnd x_fx_d 8d0
            ENDATA
        """.trimIndent()

        val relaxed = MpsRelaxation.transform(source)
        val model = Mps.parse(relaxed)
        val byName = model.variables.associateBy { it.name }

        assertEquals(null to -2.0, byName.getValue("x_neg_ui").let { it.lower to it.upper })
        assertEquals(0.0 to 5.0, byName.getValue("x_semi_d").let { it.lower to it.upper })
        assertEquals(0.0 to 8.0, byName.getValue("x_fx_d").let { it.lower to it.upper })
        assertEquals(relaxed, MpsRelaxation.transform(relaxed))
    }
}
