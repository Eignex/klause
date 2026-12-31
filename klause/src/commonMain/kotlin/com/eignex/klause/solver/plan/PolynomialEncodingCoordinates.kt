package com.eignex.klause.solver.plan

import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ScanMeter

internal fun validatePolynomialEncodingCoordinates(
    formula: PolynomialRealFormula?,
    expression: PolynomialExpression?,
    realIds: Set<Int>,
    booleanIds: Set<Int>,
    cancellation: ExecutionControl,
) {
    ScanMeter(cancellation).use { scan ->
        if (!scan.check()) throw PolynomialSourceInterrupted()
        val pending = ArrayDeque<Any>()
        formula?.let(pending::addLast)
        expression?.let(pending::addLast)
        while (pending.isNotEmpty() && scan.visit(1L)) {
            when (val node = pending.removeLast()) {
                is PolynomialRealFormula -> {
                    if (node is PolynomialRealFormula.BooleanVariable) {
                        require(node.id.index in booleanIds) { "foreign Boolean coordinate in polynomial encoding" }
                    }
                    if (node is PolynomialSelection) {
                        require(node.result.index in realIds) { "unattributed polynomial selection result" }
                    }
                    pending.addAll(node.children())
                    pending.addAll(node.expressionChildren())
                }
                is PolynomialExpression -> {
                    if (node is PolynomialExpression.Variable) {
                        require(node.id.index in realIds) { "unattributed coordinate in polynomial encoding" }
                    }
                    pending.addAll(node.children())
                }
            }
        }
        if (pending.isNotEmpty() || !scan.check()) throw PolynomialSourceInterrupted()
    }
}
