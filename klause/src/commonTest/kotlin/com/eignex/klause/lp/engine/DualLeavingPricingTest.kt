package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import kotlin.test.Test
import kotlin.test.assertEquals

class DualLeavingPricingTest {
    @Test
    fun `equal scores should follow row order after sparse membership changes`() {
        val fixture = Fixture()
        fixture.beta[5] = -8.0
        fixture.beta[7] = -4.0
        assertEquals(5, fixture.select(refresh = true))
        fixture.beta[5] = 0.0
        fixture.beta[2] = -4.0

        fixture.update(5, 2)

        assertEquals(2, fixture.select())
    }

    @Test
    fun `a verified Devex weight should change the next leaving choice`() {
        val fixture = Fixture()
        fixture.beta[3] = -4.0
        fixture.beta[4] = -2.0
        assertEquals(3, fixture.select(refresh = true))
        fixture.gamma[3] = 16.0

        fixture.pricing.correctWeight(3)

        assertEquals(4, fixture.select())
    }

    @Test
    fun `a dense spike should price new violations on the next selection`() {
        val fixture = Fixture()
        fixture.beta[1] = -4.0
        assertEquals(1, fixture.select(refresh = true))
        fixture.beta[8] = -5.0

        fixture.update(*IntArray(9) { it })

        assertEquals(8, fixture.select())
        assertEquals(128L, fixture.observations.dualLeavingRowsInspected)
    }

    @Test
    fun `dense violations should keep selecting from every row`() {
        val fixture = Fixture()
        repeat(9) { fixture.beta[it] = -1.0 }
        assertEquals(0, fixture.select(refresh = true))
        fixture.beta[12] = -2.0

        fixture.update(12)

        assertEquals(12, fixture.select())
        assertEquals(128L, fixture.observations.dualLeavingRowsInspected)
    }

    @Test
    fun `a new pass should scan a row that acquired a finite side`() {
        val fixture = Fixture()
        fixture.beta[3] = -8.0
        fixture.beta[7] = -4.0
        fixture.beginWithBounds(7)
        assertEquals(7, fixture.select(refresh = true))

        fixture.beginWithBounds(3, 7)

        assertEquals(3, fixture.select(refresh = true))
        assertEquals(3L, fixture.observations.dualLeavingRowsInspected)
    }

    private class Fixture {
        val beta = DoubleArray(64)
        val gamma = DoubleArray(beta.size) { 1.0 }
        private val model = LpBuilder().apply {
            val x = addVar(0L, 10L)
            repeat(beta.size) {
                addRow(intArrayOf(x), longArrayOf(1L), Relation.EQ, 1L)
            }
        }.build(Sense.MINIMIZE)
        private var lower: BooleanArray? = null
        private var upper: BooleanArray? = null
        private val numerical = LpScalingView.create(model, LpScalingOptions(enabled = false))
        val observations = SimplexObservations()
        val pricing = DualLeavingPricing(
            IntArray(model.m) { model.n + it }, gamma,
            SimplexArtificialBounds(Array(model.numVars) { VarStatus.BASIC }, observations),
            observations, 1e-7,
        ).also { it.begin(carryValues = true) }

        fun beginWithBounds(vararg rows: Int) {
            lower = BooleanArray(model.numVars).apply { for (row in rows) this[model.n + row] = true }
            upper = BooleanArray(model.numVars)
            pricing.begin(carryValues = true, lower, upper)
        }

        fun select(refresh: Boolean = false): Int = pricing.select(numerical, beta, null, lower, upper, refresh)

        fun update(vararg rows: Int) {
            val spike = IndexedVector(beta.size)
            for (row in rows) spike.store(row, 1.0)
            pricing.update(spike, numerical, beta, null, null, null)
        }
    }
}
