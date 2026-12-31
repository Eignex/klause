package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.Lit
import com.eignex.util.numbers.addExactOrNull

@InternalKlauseApi
class WeightedUnitCosts(width: Int, fixedCost: Long) {
    private var weights = LongArray(width)
    private var constant = fixedCost

    // An overflowing unit keeps its own violation indicator and must leave both sums unchanged.
    fun fold(literal: Int, weight: Long): Boolean {
        val variable = Lit.variable(literal)
        val positive = Lit.isPositive(literal)
        val nextConstant = if (positive) addExactOrNull(constant, weight) ?: return false else constant
        val coefficient = addExactOrNull(weights[variable], if (positive) -weight else weight) ?: return false
        constant = nextConstant
        weights[variable] = coefficient
        return true
    }

    fun reserveColumns(width: Int) {
        if (width > weights.size) weights = weights.copyOf(width)
    }

    fun priceGuard(variable: Int, weight: Long) {
        weights[variable] = weight
    }

    fun objective(): LinearObjectiveSpec = LinearObjectiveSpec.takeBoolWeights(weights, constant)
}
