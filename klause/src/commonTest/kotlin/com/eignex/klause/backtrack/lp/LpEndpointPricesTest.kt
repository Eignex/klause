package com.eignex.klause.backtrack.lp

import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse

class LpEndpointPricesTest {
    private val variable = VarRef.IntVar(0)
    private val ordinary = SearchDecision.IntAtMost(0, 0)
    private val alternatives = listOf(ordinary, SearchDecision.IntAtLeast(0, 1))

    @Test
    fun `withheld endpoint advice keeps ordinary order`() {
        val events = ArrayList<String>()
        val prices = LpEndpointPrices(1, 0, events::add)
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
        observeSeparatedPrices(prices)

        val selected = prices.select(variable, 0.5, alternatives, 5L) { true }
        prices.commit(selected.first()) { true }

        assertEquals(alternatives.reversed(), selected)
        assertEquals(1, events.count { it == "ENDPOINT_PRICE_COMMIT_CHANGED" })
    }

    @Test
    fun `revisiting the same exact bound supplies only a single sample`() {
        val events = ArrayList<String>()
        val prices = LpEndpointPrices(1, 0, events::add)
        val sameBounds = Any()
        for (i in 0L..1L) {
            prices.stage(0, false, 0L, true, 2.0 + i)
            prices.acceptPoint(sameBounds, 2 * i)
            prices.stage(0, false, 0L, false, 9.0 + i)
            prices.acceptPoint(Any(), 2 * i + 1)
        }

        prices.select(variable, 0.5, alternatives, 5L) { true }
        prices.commit(ordinary) { true }

        assertFalse("ENDPOINT_PRICE_COMMIT_WITHHELD_CHANGED" in events)
    }

    private fun observeSeparatedPrices(prices: LpEndpointPrices) {
        for (i in 0L..1L) {
            prices.stage(0, false, 0L, true, 2.0 + i)
            prices.acceptPoint(Any(), 2 * i)
            prices.stage(0, false, 0L, false, 9.0 + i)
            prices.acceptPoint(Any(), 2 * i + 1)
        }
    }
}
