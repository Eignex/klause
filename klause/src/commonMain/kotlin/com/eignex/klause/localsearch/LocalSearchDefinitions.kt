package com.eignex.klause.localsearch

import com.eignex.klause.localsearch.factor.arithmetic.FloatLinearInvariant
import com.eignex.klause.solution.Move
import com.eignex.util.collections.IntArrayList

internal fun LocalSearchState.applyWithDefinitions(move: Move, affected: IntArrayList?) {
    applyCore(move)
    val net = invariants
    val propagated = if (net != null) propagateInvariants(net, move, affected) else affected
    val realOps = realOperators
    val realDefs = realDefinitions
    if (realOps != null) {
        realOps.propagate(this, move, net, propagated) { updatedReal ->
            if (realDefs != null) propagateRealDefinitionForReal(realDefs, move, updatedReal)
        }
    }
    if (realDefs != null) propagateRealDefinitions(realDefs, move, net, propagated)
}

private fun LocalSearchState.propagateRealDefinitionForReal(
    realDefs: RealLinearDefinitions,
    move: Move,
    realVar: Int,
) {
    realDefs.forEachAffectedByReal(this, move, realVar) { fid, definedReal ->
        val inv = factors[fid] as? FloatLinearInvariant ?: return@forEachAffectedByReal
        val target = inv.solveForReal(this, fid, definedReal)
        if (target.isFinite() && target.toRawBits() != assignment.realValue(definedReal).toRawBits()) {
            applyRealSet(definedReal, target)
        }
    }
}

private fun LocalSearchState.propagateRealDefinitions(
    realDefs: RealLinearDefinitions,
    move: Move,
    net: InvariantNetwork?,
    affected: IntArrayList?,
) {
    realDefs.forEachAffected(this, move, net, affected) { fid, realVar ->
        val inv = factors[fid] as? FloatLinearInvariant ?: return@forEachAffected
        val target = inv.solveForReal(this, fid, realVar)
        if (target.isFinite() && target.toRawBits() != assignment.realValue(realVar).toRawBits()) {
            applyRealSet(realVar, target)
        }
    }
}

internal fun LocalSearchState.applyStepsImpl(move: Move): Sequence<Unit> = sequence {
    commitMove {
        applyCoreSteps(this@applyStepsImpl, move)
        val net = invariants
        var nodes: IntArrayList? = null
        if (net != null) {
            collectMoveSeeds(move)
            val affected = affectedDefinitions(net)
            nodes = affected
            forEachPendingDefinition(
                net,
                affected,
                propagate = { values, idx -> propagateDefinitionSteps(this@applyStepsImpl, net, values, idx) },
                pause = { yield(Unit) },
            )
        }
        val realOps = realOperators
        val realDefs = realDefinitions
        if (realOps != null) {
            realOps.propagate(this@applyStepsImpl, move, net, nodes) { updatedReal ->
                if (realDefs != null) propagateRealDefinitionForReal(realDefs, move, updatedReal)
            }
        }
        if (realDefs != null) propagateRealDefinitions(realDefs, move, net, nodes)
    }
}

private suspend fun SequenceScope<Unit>.applyCoreSteps(state: LocalSearchState, move: Move) {
    when (move) {
        is Move.IntSet -> applyIntSetSteps(state, move.varId, move.newValue)
        is Move.Compound -> for (part in move.parts) applyCoreSteps(state, part)
        else -> state.applyCore(move)
    }
}

private suspend fun SequenceScope<Unit>.propagateDefinitionSteps(
    state: LocalSearchState,
    net: InvariantNetwork,
    values: DefinitionValues,
    idx: Int,
): Unit = state.propagateDefinition(net, values, idx) { intVar, value -> applyIntSetSteps(state, intVar, value) }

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
    fun collect(part: Move) {
        probe.checkWork()
        when (part) {
            is Move.BoolFlip -> moveBoolSeeds.add(part.varId)
            is Move.IntSet -> moveIntSeeds.add(part.varId)
            is Move.RealSet -> {}
            is Move.Compound -> for (p in part.parts) collect(p)
        }
    }
    collect(move)
}

private fun LocalSearchState.propagateInvariants(
    net: InvariantNetwork,
    move: Move,
    affected: IntArrayList?,
): IntArrayList {
    val nodes = affected ?: run {
        collectMoveSeeds(move)
        affectedDefinitions(net)
    }
    forEachPendingDefinition(
        net,
        nodes,
        propagate = { values, idx -> propagateDefinition(net, values, idx) },
        pause = {},
    )
    return nodes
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

private fun LocalSearchState.propagateDefinition(net: InvariantNetwork, values: DefinitionValues, idx: Int): Unit =
    propagateDefinition(net, values, idx) { intVar, value -> applyIntSet(intVar, value) }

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
