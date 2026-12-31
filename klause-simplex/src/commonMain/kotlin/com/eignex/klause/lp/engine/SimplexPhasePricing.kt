package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
interface SimplexPhasePricing {
    fun objectiveDuals(): DoubleArray
    fun dotColumn(values: DoubleArray, column: Int): Double
    fun columnNnz(column: Int): Int

    // Every column's product with values in one sparse pass, uncharged; the next call reuses the array.
    fun columnProducts(values: DoubleArray): DoubleArray

    // What a single column dot charges, so a pass reading `columnProducts` spends the same work budget.
    fun chargeColumn(column: Int)
}
