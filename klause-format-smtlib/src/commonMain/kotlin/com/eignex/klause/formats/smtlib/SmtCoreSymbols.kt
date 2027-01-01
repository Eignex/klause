package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.graph.foldTree

internal fun canonicalSmtCore(root: SExpr, cancellation: ExecutionControl): SExpr {
    val step = { cancellation.polynomialSourceCheckpoint(1) }
    return foldTree(root, step, { (it as? SExpr.SList)?.items.orEmpty() }) { node, operands ->
        when (node) {
            is SExpr.Atom -> when (val name = smtSymbol(node.text)) {
                "Bool", "Int", "Real", "true", "false" -> SExpr.Atom(name)
                else -> node
            }
            is SExpr.SList -> SExpr.SList(operands)
        }
    }
}
