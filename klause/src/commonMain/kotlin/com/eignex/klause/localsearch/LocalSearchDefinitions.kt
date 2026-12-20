package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.FloatLinearInvariant
import com.eignex.klause.ir.Problem
import com.eignex.util.collections.IntArrayList

// Unconstrained continuous variables uniquely defined by a single linear equality row (such as lowered
// mixed-objective auxiliaries) track their defining row automatically across probes and committed moves.
internal class RealLinearDefinitions private constructor(
    private val definedRealForFactor: IntArray,
    private val readsBoolArr: BooleanArray,
    private val readsIntArr: BooleanArray,
    private val readsRealArr: BooleanArray,
) {
    fun readsBool(v: Int): Boolean = readsBoolArr[v]
    fun readsInt(v: Int): Boolean = readsIntArr[v]
    fun readsReal(r: Int): Boolean = readsRealArr[r]
    fun isDefiningFactor(fid: Int): Boolean = definedRealForFactor[fid] >= 0

    fun forEachAffected(
        state: LocalSearchState,
        move: Move,
        net: InvariantNetwork?,
        affected: IntArrayList?,
        action: (factorId: Int, realVar: Int) -> Unit,
    ) {
        fun visitOccurrences(occurrences: IntArray) {
            for (fid in occurrences) {
                val r = definedRealForFactor[fid]
                if (r >= 0 && !moveSetsReal(move, r)) action(fid, r)
            }
        }
        fun visitPart(part: Move) {
            when (part) {
                is Move.BoolFlip -> if (readsBoolArr[part.varId]) {
                    visitOccurrences(state.projection.boolOccurrences[part.varId])
                }
                is Move.IntSet -> if (readsIntArr[part.varId]) {
                    visitOccurrences(state.projection.intOccurrences[part.varId])
                }
                is Move.RealSet -> if (readsRealArr[part.varId]) {
                    visitOccurrences(state.projection.realOccurrences[part.varId])
                }
                is Move.Compound -> for (sub in part.parts) visitPart(sub)
            }
        }
        visitPart(move)
        if (net != null && affected != null) {
            for (position in 0 until affected.size) {
                val node = net.node(affected[position])
                if (node.outIsBool) {
                    if (readsBoolArr[node.out]) visitOccurrences(state.projection.boolOccurrences[node.out])
                } else if (readsIntArr[node.out]) {
                    visitOccurrences(state.projection.intOccurrences[node.out])
                }
            }
        }
    }

    companion object {
        fun detect(
            problem: Problem,
            projection: LocalSearchProblem,
            factors: Array<out Invariant>,
        ): RealLinearDefinitions? {
            if (problem.numRealVars == 0) return null
            val definedRealForFactor = IntArray(problem.numFactors) { -1 }
            var found = 0
            for (r in 0 until problem.numRealVars) {
                if (problem.realLower[r].isFinite() || problem.realUpper[r].isFinite()) continue
                val occ = projection.realOccurrences[r]
                if (occ.size != 1) continue
                val fid = occ[0]
                if (definedRealForFactor[fid] >= 0) continue
                val inv = factors[fid] as? FloatLinearInvariant ?: continue
                if (!inv.canDefineReal(r)) continue
                definedRealForFactor[fid] = r
                found++
            }
            if (found == 0) return null
            val readsBool = BooleanArray(problem.numBoolVars)
            val readsInt = BooleanArray(problem.numIntVars)
            val readsReal = BooleanArray(problem.numRealVars)
            for (fid in definedRealForFactor.indices) {
                val defined = definedRealForFactor[fid]
                if (defined < 0) continue
                val factor = problem.factors[fid]
                for (v in factor.boolVars) readsBool[v] = true
                for (v in factor.intVars) readsInt[v] = true
                for (rv in factor.variables.reals) if (rv != defined) readsReal[rv] = true
            }
            return RealLinearDefinitions(definedRealForFactor, readsBool, readsInt, readsReal)
        }
    }
}

private fun moveSetsReal(move: Move, realVar: Int): Boolean = when (move) {
    is Move.RealSet -> move.varId == realVar
    is Move.Compound -> move.parts.any { moveSetsReal(it, realVar) }
    else -> false
}

internal fun LocalSearchState.applyWithDefinitions(move: Move, affected: IntArrayList?) {
    applyCore(move)
    val net = invariants
    if (net != null) propagateInvariants(net, move, affected)
    val realDefs = realDefinitions
    if (realDefs != null) propagateRealDefinitions(realDefs, move, net, affected)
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
    check(!probe.active && !moveActive) { "local-search moves cannot be nested" }
    moveActive = true
    trackedMoveStarted = false
    try {
        applyCoreSteps(this@applyStepsImpl, move)
        val net = invariants
        var nodes: IntArrayList? = null
        if (net != null) {
            collectMoveSeeds(move)
            val affected = affectedDefinitions(net)
            nodes = affected
            val values = definitionValues ?: DefinitionValues(net).also { definitionValues = it }
            val traversal = checkNotNull(definitionTraversal)
            if (traversal.prefersNodeScan()) {
                for (position in 0 until affected.size) {
                    val idx = affected[position]
                    if (values.pending.get(idx)) propagateDefinitionSteps(this@applyStepsImpl, net, values, idx)
                    if (position % LOCAL_SEARCH_OPERATION_BATCH == 0) yield(Unit)
                }
            } else {
                var next = traversal.nextPending(values.pending, 0)
                while (next >= 0) {
                    val idx = next
                    propagateDefinitionSteps(this@applyStepsImpl, net, values, idx)
                    next = traversal.nextPending(values.pending, idx + 1)
                    yield(Unit)
                }
            }
        }
        val realDefs = realDefinitions
        if (realDefs != null) propagateRealDefinitions(realDefs, move, net, nodes)
        if (cost < bestCostSeen) bestCostSeen = cost
    } finally {
        moveActive = false
    }
}

private suspend fun SequenceScope<Unit>.applyCoreSteps(state: LocalSearchState, move: Move) {
    when (move) {
        is Move.IntSet -> yieldAll(state.applyIntSetSteps(move.varId, move.newValue))
        is Move.Compound -> for (part in move.parts) applyCoreSteps(state, part)
        else -> state.applyCore(move)
    }
}

private suspend fun SequenceScope<Unit>.propagateDefinitionSteps(
    state: LocalSearchState,
    net: InvariantNetwork,
    values: DefinitionValues,
    idx: Int,
) {
    val node = net.node(idx)
    val frozen = if (node.outIsBool) {
        state.assumptions.isFrozenBool(node.out)
    } else {
        !state.moveSink.allowsDefinedInt(node.out)
    }
    if (frozen) return
    val value = values.eval(idx, state.assignment, state.rootDomains)
    if (value != DefinitionalSweep.SweepNode.NO_WRITE) {
        if (node.outIsBool) {
            if (state.assignment.boolValue(node.out) != (value != 0L)) state.applyBoolFlip(node.out)
        } else if (state.assignment.intValue(node.out) != value) {
            yieldAll(state.applyIntSetSteps(node.out, value))
        }
    }
    values.pending.clear(idx)
}

private fun LocalSearchState.applyIntSetSteps(intVar: Int, newValue: Long): Sequence<Unit> = sequence {
    val old = assignment.intValue(intVar)
    if (old == newValue) return@sequence
    definitionValues?.intChanged(intVar)
    val touched = projection.intOccurrences[intVar]
    retractForIntSet(touched)
    assignmentRevision++
    assignment.setInt(intVar, newValue)
    for (factorId in touched) {
        if (chargeFactorRefreshes) inspectionWork?.charge(1L)
        val factor = factors[factorId]
        if (factor is SteppedIntInvariant) {
            yieldAll(factor.applyIntSetSteps(this@applyIntSetSteps, factorId, intVar, old))
            updateViolation(factorId, factor.violationDegree(this@applyIntSetSteps, factorId))
        } else {
            updateViolation(factorId, refreshIntFactor(factorId, intVar, old))
        }
        yield(Unit)
    }
    settleForIntSet(touched, intVar, old)
    trackMove(touched, problem.numBoolVars + intVar) { intConfChange[intVar] = false }
}

private fun LocalSearchState.affectedDefinitions(net: InvariantNetwork): IntArrayList {
    val traversal = definitionTraversal ?: DefinitionTraversal(net).also { definitionTraversal = it }
    return net.affectedNodes(moveIntSeeds, moveBoolSeeds, assignment, traversal)
}

private fun LocalSearchState.collectMoveSeeds(move: Move) {
    moveIntSeeds.clear()
    moveBoolSeeds.clear()
    fun collect(part: Move) {
        when (part) {
            is Move.BoolFlip -> moveBoolSeeds.add(part.varId)
            is Move.IntSet -> moveIntSeeds.add(part.varId)
            is Move.RealSet -> {}
            is Move.Compound -> for (p in part.parts) collect(p)
        }
    }
    collect(move)
}

private fun LocalSearchState.propagateInvariants(net: InvariantNetwork, move: Move, affected: IntArrayList?) {
    val nodes = affected ?: run {
        collectMoveSeeds(move)
        affectedDefinitions(net)
    }
    if (nodes.size == 0) return
    val values = definitionValues ?: DefinitionValues(net).also { definitionValues = it }
    val traversal = checkNotNull(definitionTraversal)
    if (traversal.prefersNodeScan()) {
        for (position in 0 until nodes.size) {
            val idx = nodes[position]
            if (values.pending.get(idx)) propagateDefinition(net, values, idx)
        }
        return
    }
    var next = traversal.nextPending(values.pending, 0)
    while (next >= 0) {
        val idx = next
        propagateDefinition(net, values, idx)
        next = traversal.nextPending(values.pending, idx + 1)
    }
}

private fun LocalSearchState.propagateDefinition(net: InvariantNetwork, values: DefinitionValues, idx: Int) {
    val n = net.node(idx)
    if (if (n.outIsBool) assumptions.isFrozenBool(n.out) else !moveSink.allowsDefinedInt(n.out)) return
    val v = values.eval(idx, assignment, rootDomains)
    if (v != DefinitionalSweep.SweepNode.NO_WRITE) {
        if (n.outIsBool) {
            if (assignment.boolValue(n.out) != (v != 0L)) applyBoolFlip(n.out)
        } else {
            if (assignment.intValue(n.out) != v) applyIntSet(n.out, v)
        }
    }
    values.pending.clear(idx)
    probe.checkWork()
}

internal fun LocalSearchState.feedsDefinitions(move: Move): Boolean {
    val net = invariants
    val realDefs = realDefinitions
    if (net == null && realDefs == null) return false
    return when (move) {
        is Move.BoolFlip -> net?.readsBool(move.varId) == true || realDefs?.readsBool(move.varId) == true
        is Move.IntSet -> net?.readsInt(move.varId) == true || realDefs?.readsInt(move.varId) == true
        is Move.RealSet -> realDefs?.readsReal(move.varId) == true
        is Move.Compound -> move.parts.any { feedsDefinitions(it) }
    }
}

internal fun LocalSearchState.feedsDefinitionsAt(sink: MoveSink, index: Int): Boolean {
    val net = invariants
    val realDefs = realDefinitions
    if (net == null && realDefs == null) return false
    return when {
        sink.isIntSetAt(index) -> {
            val v = sink.varIdAt(index)
            net?.readsInt(v) == true || realDefs?.readsInt(v) == true
        }
        sink.isRealSetAt(index) -> realDefs?.readsReal(sink.varIdAt(index)) == true
        else -> {
            val v = sink.varIdAt(index)
            net?.readsBool(v) == true || realDefs?.readsBool(v) == true
        }
    }
}

internal fun LocalSearchState.probeDefinitions(move: Move): IntArrayList? {
    collectMoveSeeds(move)
    return invariants?.let { affectedDefinitions(it) }
}
