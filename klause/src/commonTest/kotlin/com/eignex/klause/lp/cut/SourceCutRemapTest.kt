package com.eignex.klause.lp.cut

import com.eignex.klause.lp.engine.CutAuxiliaryDefinition
import com.eignex.klause.lp.engine.CutExpression
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.CutPremise
import com.eignex.klause.lp.engine.CutProofFact
import com.eignex.klause.lp.engine.CutProvenance
import com.eignex.klause.lp.engine.CutSource
import com.eignex.klause.lp.engine.CutSourceKind
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.CutColumnSource
import com.eignex.klause.lp.relaxation.CutSourceMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SourceCutRemapTest {
    private val modelToken = Any()

    @Test
    fun `remapping should choose the first matching column and fold fixed sources into rhs and provenance`() {
        val x = CutSource(CutSourceKind.INTEGER, 0)
        val y = CutSource(CutSourceKind.INTEGER, 1)
        val z = CutSource(CutSourceKind.INTEGER, 2)
        val f1 = CutSource(CutSourceKind.INTEGER, 3)
        val f2 = CutSource(CutSourceKind.INTEGER, 4)
        val globalFixed = CutPremise.Fixed(f1, BigFraction.ofLong(5))
        val localFixed = CutPremise.Fixed(f2, BigFraction.ofLong(-2))
        val source = SourceCut(
            CutExpression(
                mapOf(
                    y to BigFraction.ofLong(6),
                    f1 to BigFraction.ofLong(2),
                    x to BigFraction.ofLong(-4),
                    f2 to BigFraction.ofLong(3),
                    z to BigFraction.ofLong(5),
                ),
                constant = BigFraction.ofLong(1),
            ),
            Relation.LE,
            BigFraction.ofLong(20),
            CutProvenance(modelToken, 0, emptyList()),
            family = CutFamily.GOMORY,
        )
        val map = CutSourceMap(
            modelToken,
            1,
            listOf(
                null,
                CutColumnSource(z, scale = BigFraction.ONE, offset = BigFraction.ZERO),
                CutColumnSource(x, scale = BigFraction.ofLong(2), offset = BigFraction.ofLong(3)),
                CutColumnSource(x, scale = BigFraction.ofLong(7), offset = BigFraction.ofLong(11)),
                CutColumnSource(y, scale = BigFraction.ofLong(3), offset = BigFraction.ofLong(-1)),
                CutColumnSource(y, scale = BigFraction.ofLong(5), offset = BigFraction.ofLong(9)),
            ),
            globalPremises = setOf(globalFixed),
            activePremises = setOf(localFixed),
            fixed = mapOf(
                f1 to BigFraction.ofLong(5),
                f2 to BigFraction.ofLong(-2),
            ),
        )

        val mapped = assertNotNull(source.toCut(map).orNull())

        assertContentEquals(intArrayOf(1, 2, 4), mapped.cols)
        assertContentEquals(longArrayOf(5L, -2L, 2L), mapped.coeffs)
        // bound = (20 - 1) + (6/3)*(-1) - 2*5 + (-4/2)*3 - 3*(-2) + 5*0 = 19 - 2 - 10 - 6 + 6 = 7
        assertEquals(7L, mapped.rhs)
        assertFalse(mapped.global)
        assertEquals(
            listOf(CutProofFact(globalFixed, true), CutProofFact(localFixed, false)),
            assertNotNull(mapped.provenance).facts,
        )
    }

    @Test
    fun `remapping should merge duplicate auxiliary sources mapped to the same column`() {
        val aux0 = CutSource(CutSourceKind.AUXILIARY, 0)
        val aux1 = CutSource(CutSourceKind.AUXILIARY, 1)
        val target = CutSource(CutSourceKind.AUXILIARY, 2)
        val x = CutSource(CutSourceKind.INTEGER, 0)
        val definition = CutAuxiliaryDefinition(listOf(1L), emptyList(), 1L, true)
        val mergedCut = SourceCut(
            CutExpression(mapOf(aux0 to BigFraction.ofLong(2), aux1 to BigFraction.ofLong(3), x to BigFraction.ONE)),
            Relation.LE,
            BigFraction.ofLong(4),
            CutProvenance(
                modelToken,
                0,
                emptyList(),
                auxiliaryDefinitions = mapOf(aux0 to definition, aux1 to definition),
            ),
        )
        val cancelledCut = SourceCut(
            CutExpression(mapOf(aux0 to BigFraction.ofLong(2), aux1 to BigFraction.ofLong(-2), x to BigFraction.ONE)),
            Relation.LE,
            BigFraction.ofLong(4),
            CutProvenance(
                modelToken,
                0,
                emptyList(),
                auxiliaryDefinitions = mapOf(aux0 to definition, aux1 to definition),
            ),
        )
        val map = CutSourceMap(
            modelToken,
            1,
            listOf(CutColumnSource(x), CutColumnSource(target)),
            auxiliaryDefinitions = mapOf(target to definition),
        )

        val merged = assertNotNull(mergedCut.toCut(map).orNull())
        val cancelled = assertNotNull(cancelledCut.toCut(map).orNull())

        assertContentEquals(intArrayOf(0, 1), merged.cols)
        assertContentEquals(longArrayOf(1L, 5L), merged.coeffs)
        assertEquals(4L, merged.rhs)
        assertContentEquals(intArrayOf(0), cancelled.cols)
        assertContentEquals(longArrayOf(1L), cancelled.coeffs)
        assertEquals(4L, cancelled.rhs)
    }

    @Test
    fun `remapping should decline with missing source when a term is absent from both columns and fixed map`() {
        val x = CutSource(CutSourceKind.INTEGER, 0)
        val missing = CutSource(CutSourceKind.INTEGER, 1)
        val otherFixed = CutSource(CutSourceKind.INTEGER, 2)
        val source = SourceCut(
            CutExpression(mapOf(x to BigFraction.ONE, missing to BigFraction.ofLong(2))),
            Relation.LE,
            BigFraction.ofLong(3),
            CutProvenance(modelToken, 0, emptyList()),
        )
        val map = CutSourceMap(
            modelToken,
            1,
            listOf(CutColumnSource(x)),
            fixed = mapOf(otherFixed to BigFraction.ONE),
            activePremises = setOf(CutPremise.Fixed(otherFixed, BigFraction.ONE)),
        )

        assertEquals(CutMapping.Declined(CutMappingDecline.MISSING_SOURCE), source.toCut(map))
    }

    @Test
    fun `remapping should decline when scaled coefficient or accumulated bound exceeds bit limit`() {
        val x = CutSource(CutSourceKind.INTEGER, 0)
        val y = CutSource(CutSourceKind.INTEGER, 1)
        val limits = CutMappingLimits(bits = 16)
        val wideFactor = BigFraction.ofInteger(BIG_ONE.shl(10))
        val coeffSource = SourceCut(
            CutExpression(mapOf(x to wideFactor)),
            Relation.LE,
            BigFraction.ONE,
            CutProvenance(modelToken, 0, emptyList()),
        )
        val wideCoeffMap = CutSourceMap(
            modelToken,
            1,
            listOf(CutColumnSource(x, scale = BigFraction.of(BIG_ONE, BIG_ONE.shl(10)))),
        )
        val boundSource = SourceCut(
            CutExpression(mapOf(x to BigFraction.ONE, y to wideFactor)),
            Relation.LE,
            BigFraction.ONE,
            CutProvenance(modelToken, 0, emptyList()),
        )
        val fixedVal = BigFraction.ofInteger(BIG_ONE.shl(10))
        val wideBoundMap = CutSourceMap(
            modelToken,
            1,
            listOf(CutColumnSource(x)),
            fixed = mapOf(y to fixedVal),
            globalPremises = setOf(CutPremise.Fixed(y, fixedVal)),
        )

        assertEquals(CutMapping.Declined(CutMappingDecline.ARITHMETIC_LIMIT), coeffSource.toCut(wideCoeffMap, limits))
        assertEquals(CutMapping.Declined(CutMappingDecline.ARITHMETIC_LIMIT), boundSource.toCut(wideBoundMap, limits))
    }

    @Test
    fun `remapping a large cut with mapped and fixed terms should stay linear and exact`() {
        val mappedCount = 2048
        val fixedCount = 512
        val terms = LinkedHashMap<CutSource, BigFraction>(mappedCount + fixedCount)
        val columns = ArrayList<CutColumnSource?>(mappedCount)
        val fixed = HashMap<CutSource, BigFraction>(fixedCount)
        val globalFixed = HashSet<CutPremise>(fixedCount)
        for (i in 0 until mappedCount) {
            val s = CutSource(CutSourceKind.INTEGER, i)
            terms[s] = BigFraction.ofLong(if (i % 2 == 0) 1L else -1L)
        }
        // Place columns in reversed order to verify sorting and first-column index lookup.
        for (i in mappedCount - 1 downTo 0) {
            columns.add(CutColumnSource(CutSource(CutSourceKind.INTEGER, i)))
        }
        var expectedRhs = 1000L
        for (j in 0 until fixedCount) {
            val s = CutSource(CutSourceKind.INTEGER, mappedCount + j)
            val coeff = if (j % 3 == 0) 2L else -1L
            val value = BigFraction.ofLong((j % 5 + 1).toLong())
            terms[s] = BigFraction.ofLong(coeff)
            fixed[s] = value
            globalFixed.add(CutPremise.Fixed(s, value))
            expectedRhs -= coeff * (j % 5 + 1).toLong()
        }
        val source = SourceCut(
            CutExpression(terms),
            Relation.LE,
            BigFraction.ofLong(1000L),
            CutProvenance(modelToken, 0, emptyList()),
            family = CutFamily.GOMORY,
        )
        val map = CutSourceMap(
            modelToken,
            1,
            columns,
            globalPremises = globalFixed,
            fixed = fixed,
        )
        val limits = CutMappingLimits(terms = mappedCount + fixedCount + 1024)

        val mapped = assertNotNull(source.toCut(map, limits).orNull())

        assertEquals(mappedCount, mapped.cols.size)
        for (col in 0 until mappedCount) {
            assertEquals(col, mapped.cols[col])
            val sourceId = mappedCount - 1 - col
            assertEquals(if (sourceId % 2 == 0) 1L else -1L, mapped.coeffs[col])
        }
        assertEquals(expectedRhs, mapped.rhs)
        assertTrue(mapped.global)
        assertEquals(fixedCount, assertNotNull(mapped.provenance).facts.size)
    }
}
