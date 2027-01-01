package com.eignex.klause.localsearch

import com.eignex.klause.localsearch.factor.arithmetic.FloatLinearInvariant
import com.eignex.klause.solution.Move
import com.eignex.util.collections.IntArrayList

internal fun LocalSearchState.applyWithDefinitions(move: Move, affected: IntArrayList?) =
    applyWithDefinitions(move, affected, ::applyIntSet, afterPart = { probe.checkWork() }, pause = {})

internal fun LocalSearchState.applyStepsImpl(move: Move): Sequence<Unit> = sequence {
    commitMove {
        applyWithDefinitions(
            move,
            affected = null,
            setInt = { v, value -> applyIntSetSteps(this@applyStepsImpl, v, value) },
            afterPart = {},
            pause = { yield(Unit) },
        )
    }
}

private inline fun LocalSearchState.applyWithDefinitions(
    move: Move,
    affected: IntArrayList?,
    setInt: (Int, Long) -> Unit,
    afterPart: () -> Unit,
    pause: () -> Unit,
) {
    move.forEachPart { part ->
        when (part) {
            is Move.BoolFlip -> applyBoolFlip(part.varId)
            is Move.IntSet -> setInt(part.varId, part.newValue)
            is Move.RealSet -> applyRealSet(part.varId, part.newValue)
            is Move.Compound -> error("Compound parts must be primitive")
        }
        if (move is Move.Compound) afterPart()
    }
    val net = invariants
    var nodes = affected
    if (net != null) {
        if (nodes == null) {
            collectMoveSeeds(move)
            nodes = affectedDefinitions(net)
        }
        forEachPendingDefinition(net, nodes, { values, idx -> propagateDefinition(net, values, idx, setInt) }, pause)
    }
    if (realOperators != null || realDefinitions != null) propagateReals(move, net, nodes)
}

private fun LocalSearchState.propagateReals(move: Move, net: InvariantNetwork?, nodes: IntArrayList?) {
    val realDefs = realDefinitions
    realOperators?.propagate(this, move, net, nodes) { updatedReal ->
        realDefs?.forEachAffectedByReal(this, move, updatedReal, ::updateRealDefinition)
    }
    realDefs?.forEachAffected(this, move, net, nodes, ::updateRealDefinition)
}

private fun LocalSearchState.updateRealDefinition(fid: Int, realVar: Int) {
    val inv = factors[fid] as? FloatLinearInvariant ?: return
    val target = inv.solveForReal(this, fid, realVar)
    if (target.isFinite() && target.toRawBits() != assignment.realValue(realVar).toRawBits()) {
        applyRealSet(realVar, target)
    }
}

private suspend fun SequenceScope<Unit>.applyIntSetSteps(
    state: LocalSearchState,
    intVar: Int,
    newValue: Long,
): Unit = state.applyIntSet(intVar, newValue) { touched, old ->
    for (factorId in touched) {
        if (state.chargeFactorRefreshes) state.inspectionWork?.charge(1L)
        val factor = state.factors[factorId]
        if (factor is SteppedIntInvariant) {
            yieldAll(factor.applyIntSetSteps(state, factorId, intVar, old))
            state.updateViolation(factorId, factor.violationDegree(state, factorId))
        } else {
            state.updateViolation(factorId, state.refreshIntFactor(factorId, intVar, old))
        }
        yield(Unit)
    }
}

private fun LocalSearchState.affectedDefinitions(net: InvariantNetwork): IntArrayList {
    val traversal = definitionTraversal ?: DefinitionTraversal(net).also { definitionTraversal = it }
    return net.affectedNodes(moveIntSeeds, moveBoolSeeds, assignment, traversal, probe.takeIf { it.active })
}

private fun LocalSearchState.collectMoveSeeds(move: Move) {
    moveIntSeeds.clear()
    moveBoolSeeds.clear()
    probe.forEachInput(move, null, null, { moveBoolSeeds.add(it) }, { moveIntSeeds.add(it) }, {})
}

internal inline fun LocalSearchProbe.forEachInput(
    move: Move,
    net: InvariantNetwork?,
    affected: IntArrayList?,
    bool: (Int) -> Unit,
    int: (Int) -> Unit,
    real: (Int) -> Unit,
) {
    if (move is Move.Compound) checkWork()
    move.forEachPart { part ->
        checkWork()
        when (part) {
            is Move.BoolFlip -> bool(part.varId)
            is Move.IntSet -> int(part.varId)
            is Move.RealSet -> real(part.varId)
            is Move.Compound -> error("Compound parts must be primitive")
        }
    }
    if (net == null || affected == null) return
    for (position in 0 until affected.size) {
        checkWork()
        val node = net.node(affected[position])
        if (node.outIsBool) bool(node.out) else int(node.out)
    }
}

// Visits the cone's pending definitions in topological order; `pause` marks where a stepped commit may stop.
private inline fun LocalSearchState.forEachPendingDefinition(
    net: InvariantNetwork,
    nodes: IntArrayList,
    propagate: (values: DefinitionValues, idx: Int) -> Unit,
    pause: () -> Unit,
) {
    if (nodes.size == 0) return
    val values = definitionValues ?: DefinitionValues(net, probe).also { definitionValues = it }
    val traversal = checkNotNull(definitionTraversal)
    if (traversal.prefersNodeScan()) {
        for (position in 0 until nodes.size) {
            probe.checkWork()
            val idx = nodes[position]
            if (values.pending.get(idx)) propagate(values, idx)
            if (position % LOCAL_SEARCH_OPERATION_BATCH == 0) pause()
        }
        return
    }
    var next = traversal.nextPending(values.pending, 0, probe)
    while (next >= 0) {
        val idx = next
        propagate(values, idx)
        next = traversal.nextPending(values.pending, idx + 1, probe)
        pause()
    }
}

private inline fun LocalSearchState.propagateDefinition(
    net: InvariantNetwork,
    values: DefinitionValues,
    idx: Int,
    setInt: (intVar: Int, value: Long) -> Unit,
) {
    val n = net.node(idx)
    if (if (n.outIsBool) assumptions.isFrozenBool(n.out) else !moveSink.allowsDefinedInt(n.out)) return
    val v = values.eval(idx, assignment, rootDomains)
    if (v != DefinitionalSweep.SweepNode.NO_WRITE) {
        if (n.outIsBool) {
            if (assignment.boolValue(n.out) != (v != 0L)) applyBoolFlip(n.out)
        } else {
            if (assignment.intValue(n.out) != v) setInt(n.out, v)
        }
    }
    values.pending.clear(idx)
    probe.checkWork()
}

internal fun LocalSearchState.feedsDefinitions(key: Long, move: Move?): Boolean {
    val net = invariants
    val realDefs = realDefinitions
    val realOps = realOperators
    if (net == null && realDefs == null && realOps == null) return false
    if (move is Move.Compound) return move.parts.any { feedsDefinitions(MoveSink.keyOf(it), it) }
    val v = MoveSink.varOf(key)
    return when {
        MoveSink.isIntSet(key) -> net?.readsInt(v) == true || realDefs?.readsInt(v) == true ||
            realOps?.readsInt(v) == true
        MoveSink.isRealSet(key) -> realDefs?.readsReal(v) == true || realOps?.readsReal(v) == true
        else -> net?.readsBool(v) == true || realDefs?.readsBool(v) == true || realOps?.readsBool(v) == true
    }
}

internal fun LocalSearchState.probeDefinitions(move: Move): IntArrayList? {
    collectMoveSeeds(move)
    return invariants?.let { affectedDefinitions(it) }
}
