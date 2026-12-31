package com.eignex.klause.localsearch

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep.Companion.buildIntDef
import com.eignex.klause.localsearch.DefinitionalSweep.SweepNode
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ScanMeter

@InternalKlauseApi
fun unhintedDefinitionSweep(problem: Problem, cancellation: ExecutionControl): DefinitionalSweep? {
    return ScanMeter(cancellation).use { scan ->
        if (!scan.check()) return@use null
        val nodes = ArrayList<SweepNode>()
        var hasDivision = false
        var hasWideDivision = false
        for (factor in problem.factors) {
            if (!scan.visit(1L)) return@use null
            val node = when (factor) {
                is Abs -> if (factor.isSimpleInteger) buildIntDef(factor.result, factor) else null
                is Product -> if (factor.isInteger) buildIntDef(factor.result, factor) else null
                is Power -> if (factor.base is Power.Coordinate.Integer) {
                    buildIntDef((factor.result as Power.Coordinate.Integer).id.index, factor)
                } else null
                is DivMod -> {
                    if (factor.isWide) hasWideDivision = true else hasDivision = true
                    null
                }
                else -> null
            }
            if (node != null) nodes += node
        }
        if (!scan.check()) return@use null
        if (hasDivision) nodes += divModDefinitions(problem, cancellation)
        if (!scan.check()) return@use null
        if (hasWideDivision) nodes += wideDivModDefinitions(problem, cancellation)
        for (node in nodes) {
            if (!scan.visit(5L + 3L * (node.intInputs.size + node.boolInputs.size))) return@use null
        }
        if (!scan.check()) return@use null
        val ordered = orderedDefinitions(problem, nodes, cancellation)
        if (!scan.check() || ordered.isEmpty()) null else DefinitionalSweep(ordered)
    }
}
