package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.tree.RootedTree

internal fun FlatZincCompiler.emitRootedTree(c: FznConstraint) {
    expectArity(c, 5)
    val from = evalIntConstArray(c.args[0])
    val to = evalIntConstArray(c.args[1])
    val nodes = evalBoolVarArray(c.args[3])
    val edges = evalBoolVarArray(c.args[4])
    if (from.size != edges.size || to.size != edges.size) failHere("tree edge arrays differ in length")
    if (from.any { it !in 1..nodes.size } || to.any { it !in 1..nodes.size }) failHere("invalid tree endpoint")
    if (nodes.isEmpty()) {
        postFalseFactor()
        return
    }
    val rootExpr = c.args[2]
    val rootConst = evalIntConstOrNull(rootExpr)
    val root = resolveIntVar(if (rootConst == null) rootExpr else FznExpr.IntLit(rootConst))
    for (i in edges.indices) {
        from[i]--
        to[i]--
    }
    factors.add(RootedTree(from, to, root, nodes, edges))
}
