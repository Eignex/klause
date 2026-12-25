package com.eignex.klause.solver.search

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SourceBoundAtomTest {
    @Test
    fun `integer branches should exactly partition negative fractional and beyond Long values`() {
        val cases = listOf(
            "3" to "1",
            "-3" to "-2",
            "-18446744073709551619" to "-9223372036854775810",
        )
        for ((numerator, floorText) in cases) {
            val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
            val value = BigFraction.of(parseBigInt(numerator), BIG_TWO)
            val floor = parseBigInt(floorText)
            val atom = assertNotNull(
                SourceBoundAtom.integerSplit(
                    session,
                    listOf(SourceBoundTerm(SearchIntValue(0), BigFraction.ONE)),
                    value,
                ),
            )
            val upper = atom.positive.payload as SourceBoundAtom
            val lower = atom.negative.payload as SourceBoundAtom

            assertEquals(BigFraction.of(floor, BIG_ONE), upper.threshold)
            assertEquals(BigFraction.of(floor + BIG_ONE, BIG_ONE), lower.threshold)
            for (offset in -2L..3L) {
                val point = BigFraction.of(floor + bigIntOf(offset), BIG_ONE)
                assertEquals(1, listOf(upper, lower).count { holds(it, mapOf(SearchIntValue(0) to point)) })
            }
        }
    }

    @Test
    fun `rational complements should retain strictness at and around a transformed threshold`() {
        for (strict in listOf(false, true)) {
            val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
            val half = BigFraction.of(BIG_ONE, BIG_TWO)
            val atom = assertNotNull(
                SourceBoundAtom.rationalSplit(
                    session,
                    listOf(
                        SourceBoundTerm(SearchRealValue(0), half),
                        SourceBoundTerm(SearchIntValue(0), BigFraction.ONE),
                    ),
                    half,
                    strict,
                    constant = BigFraction.ONE,
                ),
            )
            val upper = atom.positive.payload as SourceBoundAtom
            val lower = atom.negative.payload as SourceBoundAtom

            assertEquals(half.negated(), upper.threshold)
            for (real in -3L..1L) {
                val point = mapOf<SearchValueKey, BigFraction>(
                    SearchRealValue(0) to BigFraction.ofLong(real),
                    SearchIntValue(0) to BigFraction.ZERO,
                )
                assertEquals(1, listOf(upper, lower).count { holds(it, point) })
                if (real == -1L) assertEquals(!strict, holds(upper, point))
            }
        }
    }

    @Test
    fun `normalization should preserve source meaning after input mutation and reordered duplicate terms`() {
        val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
        val x = SearchIntValue(0)
        val y = SearchIntValue(1)
        val input = mutableListOf(
            SourceBoundTerm(x, BigFraction.ONE),
            SourceBoundTerm(y, BigFraction.ONE),
            SourceBoundTerm(x, BigFraction.ONE),
        )
        val first = assertNotNull(
            SourceBoundAtom.integerSplit(session, input, BigFraction.ofLong(7), constant = BigFraction.ofLong(3)),
        )
        input.clear()
        val reordered = listOf(SourceBoundTerm(y, BigFraction.ONE), SourceBoundTerm(x, BigFraction.ofLong(2)))
        val second = assertNotNull(SourceBoundAtom.integerSplit(session, reordered, BigFraction.ofLong(4)))

        assertSame(first.positive, second.positive)
        val upper = first.positive.payload as SourceBoundAtom
        for (a in -2L..3L) {
            for (b in -2L..3L) {
                val point = mapOf<SearchValueKey, BigFraction>(x to BigFraction.ofLong(a), y to BigFraction.ofLong(b))
                assertEquals(2 * a + b + 3 <= 7, holds(upper, point))
            }
        }
    }

    @Test
    fun `unsupported lattices source keys and normalization budgets should allocate no atoms`() {
        val unsupported = object : SearchValueKey {}
        val cases = listOf(
            listOf(SourceBoundTerm(SearchRealValue(0), BigFraction.ONE)) to SourceBoundLimits(),
            listOf(
                SourceBoundTerm(SearchIntValue(0), BigFraction.of(BIG_ONE, BIG_TWO)),
            ) to SourceBoundLimits(),
            listOf(SourceBoundTerm(unsupported, BigFraction.ONE)) to SourceBoundLimits(),
            listOf(SourceBoundTerm(SearchIntValue(-1), BigFraction.ONE)) to SourceBoundLimits(),
            listOf(SourceBoundTerm(SearchIntValue(0), BigFraction.ONE)) to SourceBoundLimits(maxTerms = 0),
            listOf(SourceBoundTerm(SearchIntValue(0), BigFraction.ofLong(4))) to SourceBoundLimits(maxBits = 2),
            List(2) { SourceBoundTerm(SearchIntValue(0), BigFraction.ofLong(3)) } to SourceBoundLimits(maxBits = 2),
        )
        for ((terms, limits) in cases) {
            val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(2))
            assertNull(SourceBoundAtom.integerSplit(session, terms, BigFraction.ZERO, limits = limits))
            val accepted = assertNotNull(SourceBoundAtom.integerSplit(session, emptyList(), BigFraction.ZERO))
            assertEquals(4, accepted.positive.literal)
            assertEquals(0, session.decisionLevel)
        }
    }

    @Test
    fun `threshold growth and fractional integer constants should decline before registration`() {
        val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
        val narrow = SourceBoundLimits(maxBits = 2)

        assertNull(SourceBoundAtom.integerSplit(session, emptyList(), BigFraction.ofLong(3), limits = narrow))
        val half = BigFraction.of(BIG_ONE, BIG_TWO)
        assertNull(SourceBoundAtom.integerSplit(session, emptyList(), BigFraction.ONE, constant = half))
        assertNull(
            SourceBoundAtom.rationalSplit(
                session,
                emptyList(),
                BigFraction.ofLong(3),
                constant = BigFraction.ofLong(-3),
                limits = narrow,
            ),
        )
        val accepted = assertNotNull(SourceBoundAtom.integerSplit(session, emptyList(), BigFraction.ZERO))
        assertEquals(0, accepted.positive.literal)
    }

    @Test
    fun `integer normalization should cancel nonintegral terms before checking the lattice`() {
        val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
        val half = BigFraction.of(BIG_ONE, BIG_TWO)
        val atom = SourceBoundAtom.integerSplit(
            session,
            listOf(SourceBoundTerm(SearchIntValue(0), half), SourceBoundTerm(SearchIntValue(0), half)),
            BigFraction.ZERO,
        )
        assertTrue(assertNotNull(atom).positive.payload is SourceBoundAtom)
    }

    @Test
    fun `restart should retain registered source meaning after scoped retraction`() {
        val session = SearchSession(emptyList(), atoms = SearchAtomRegistry(1))
        val source = listOf(SourceBoundTerm(SearchRealValue(0), BigFraction.ONE))
        val split = assertNotNull(SourceBoundAtom.rationalSplit(session, source, BigFraction.ONE, strict = true))
        assertIs<ComponentResult.Consistent>(session.initialize())

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(split.positive)))
        assertEquals(true, session.boolValue(1))
        assertIs<ComponentResult.Consistent>(session.restart())

        assertNull(session.boolValue(1))
        val reused = assertNotNull(SourceBoundAtom.rationalSplit(session, source, BigFraction.ONE, strict = true))
        assertSame(split.positive, reused.positive)
        assertSame(split.negative, reused.negative)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Theory(reused.negative)))
        assertEquals(false, session.boolValue(1))
    }

    @Test
    fun `default limits should admit more than 256 terms and coefficients wider than 4096 bits`() {
        val integerSession = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
        val rationalSession = SearchSession(emptyList(), atoms = SearchAtomRegistry(0))
        val wide = BigFraction.of(BIG_ONE shl 5000, BIG_ONE)
        val terms = List(300) { index ->
            SourceBoundTerm(SearchIntValue(index), if (index == 0) wide else BigFraction.ONE)
        }

        val integerAtom = assertNotNull(SourceBoundAtom.integerSplit(integerSession, terms, wide))
        val rationalAtom = assertNotNull(SourceBoundAtom.rationalSplit(rationalSession, terms, wide))

        val bound = integerAtom.positive.payload as SourceBoundAtom
        assertEquals(300, bound.terms.size)
        assertEquals(wide, bound.threshold)
        assertEquals(300, (rationalAtom.positive.payload as SourceBoundAtom).terms.size)
    }

    @Test
    fun `caller work budget should decline normalization without allocating atoms`() {
        var spent = 0L
        var budget = 10L
        val control = ExecutionControl({ spent >= budget }, WorkMeter { spent += it })
        val session = SearchSession(
            emptyList(),
            atoms = SearchAtomRegistry(2),
            executionControls = SearchExecutionControlAdapter(control),
        )
        val terms = List(50) { index -> SourceBoundTerm(SearchIntValue(index), BigFraction.ONE) }

        val declined = SourceBoundAtom.rationalSplit(session, terms, BigFraction.ZERO)

        assertNull(declined)
        assertTrue(spent >= 10L)
        budget = Long.MAX_VALUE
        val accepted = assertNotNull(SourceBoundAtom.integerSplit(session, emptyList(), BigFraction.ZERO))
        assertEquals(4, accepted.positive.literal)
    }

    private fun holds(bound: SourceBoundAtom, point: Map<SearchValueKey, BigFraction>): Boolean {
        var activity = BigFraction.ZERO
        for (term in bound.terms) activity += term.coefficient * point.getValue(term.source)
        val comparison = activity.compareTo(bound.threshold)
        return if (bound.upper) {
            comparison < 0 || (comparison == 0 && !bound.strict)
        } else {
            comparison > 0 || (comparison == 0 && !bound.strict)
        }
    }
}
