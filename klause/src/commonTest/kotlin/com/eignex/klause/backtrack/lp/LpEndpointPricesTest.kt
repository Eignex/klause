package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundTrail
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LpEndpointPricesTest {
    private val variable = VarRef.IntVar(0)
    private val ordinary = SearchDecision.IntAtMost(0, 0)
    private val alternatives = listOf(ordinary, SearchDecision.IntAtLeast(0, 1))

    @Test
    fun `withheld endpoint advice keeps ordinary order`() {
        val events = ArrayList<String>()
        val prices = LpEndpointPrices(1, 0, events::add)
        prices.select(variable, 0.5, alternatives, 0L) { true }
        observeSeparatedPrices(prices)

        val selected = prices.select(variable, 0.5, alternatives, 5L) { true }
        prices.commit(selected.first()) { true }

        assertEquals(alternatives, selected)
        assertEquals(1, events.count { it == "ENDPOINT_PRICE_COMMIT_WITHHELD_CHANGED" })
    }

    @Test
    fun `separated endpoint prices commit the lower gain child first`() {
        val events = ArrayList<String>()
        val prices = LpEndpointPrices(1, 0, events::add, applyAdvice = true)
        prices.select(variable, 0.5, alternatives, 0L) { true }
        observeSeparatedPrices(prices)

        val selected = prices.select(variable, 0.5, alternatives, 5L) { true }
        prices.commit(selected.first()) { true }

        assertEquals(alternatives.reversed(), selected)
        assertEquals(1, events.count { it == "ENDPOINT_PRICE_COMMIT_CHANGED" })
    }

    @Test
    fun `endpoint samples require a prior eligible split`() {
        val prices = LpEndpointPrices(1, 0, {}, applyAdvice = true)
        observeSeparatedPrices(prices)
        prices.select(variable, 0.5, alternatives, 5L) { true }

        assertEquals(alternatives, prices.select(variable, 0.5, alternatives, 6L) { true })
    }

    @Test
    fun `directional price projects the distance to its own endpoint`() {
        val prices = LpEndpointPrices(1, 0, {})
        prices.select(variable, 0.5, alternatives, 0L) { true }
        observeSeparatedPrices(prices)

        val up = assertNotNull(prices.projectedGain(variable, 0.25, 5L, upward = true))
        val down = assertNotNull(prices.projectedGain(variable, 0.25, 5L, upward = false))

        assertEquals(1.5, up.lower)
        assertEquals(2.25, up.upper)
        assertEquals(2.25, down.lower)
        assertEquals(2.5, down.upper)
    }

    @Test
    fun `scope marks and restored numerical boxes supply no second sample`() {
        val events = ArrayList<String>()
        val prices = LpEndpointPrices(1, 0, events::add)
        prices.select(variable, 0.5, alternatives, 0L) { true }
        val trail = priceTrail()
        val sample = prices.sampleIndex(0, false)

        prices.stage(sample, 0L, true, 2.0)
        prices.acceptPoint(trail.state, 1L)
        assertTrue(trail.push())
        prices.stage(sample, 0L, true, 2.0)
        prices.acceptPoint(trail.state, 2L)
        tightenWitness(trail, 1L)
        prices.stage(sample, 0L, false, 9.0)
        prices.acceptPoint(trail.state, 3L)
        assertTrue(trail.pop(0))
        prices.stage(sample, 0L, true, 2.0)
        prices.acceptPoint(trail.state, 4L)
        tightenWitness(trail, 2L)
        prices.stage(sample, 0L, false, 9.0)
        prices.acceptPoint(trail.state, 5L)

        prices.select(variable, 0.5, alternatives, 6L) { true }
        prices.commit(ordinary) { true }

        assertEquals(1, events.count { it == "ENDPOINT_PRICE_UP_SAMPLE" })
        assertFalse("ENDPOINT_PRICE_COMMIT_WITHHELD_CHANGED" in events)
    }

    private fun observeSeparatedPrices(prices: LpEndpointPrices) {
        val trail = priceTrail()
        val sample = prices.sampleIndex(0, false)
        for (i in 0L..1L) {
            tightenWitness(trail, 2 * i + 1)
            prices.stage(sample, 0L, true, 2.0 + i)
            prices.acceptPoint(trail.state, 2 * i + 1)
            tightenWitness(trail, 2 * i + 2)
            prices.stage(sample, 0L, false, 9.0 + i)
            prices.acceptPoint(trail.state, 2 * i + 2)
        }
    }

    private fun tightenWitness(trail: LpBoundTrail, bound: Long) {
        assertTrue(trail.assertBound(1, false, ExactLpSide(ExactLpNumber.of(bound)), bound))
    }

    private fun priceTrail(): LpBoundTrail {
        val zero = ExactLpNumber.of(0L)
        val lower = ExactLpSide(zero)
        val unit = ExactLpColumn(ExactLpBounds(lower, ExactLpSide(ExactLpNumber.of(1L))))
        val witness = ExactLpColumn(ExactLpBounds(lower, ExactLpSide(ExactLpNumber.of(10L))))
        return LpBoundTrail(ExactLpModel(listOf(emptyList(), emptyList()), emptyList(),
            listOf(unit, witness), emptyList(), ExactLpObjective(listOf(zero, zero))))
    }
}
