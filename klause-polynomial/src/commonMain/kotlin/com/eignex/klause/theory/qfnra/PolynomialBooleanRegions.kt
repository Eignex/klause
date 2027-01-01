package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.solver.search.BooleanRegionChecks
import com.eignex.klause.solver.search.BooleanRegionResult
import com.eignex.klause.solver.search.BooleanRegionSearch
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.FALSE
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.TRUE
import com.eignex.klause.util.work.awaitResult
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
data class PolynomialBooleanRegion(val atoms: Map<Int, Boolean>, val bools: Map<Int, Boolean>)

@Suppress("LongParameterList")
internal class PolynomialBooleanRegions(
    private val nodes: List<FormulaNode>,
    private val root: Int,
    private val atoms: List<PolynomialAtom>,
    private val arithmetic: PolynomialArithmetic,
    private val progress: PolynomialQueryProgress? = null,
    private val onConflict: ((List<PolynomialAtom>) -> Unit)? = null,
    private val arithmeticPruning: Boolean = true,
    private val assumptions: IntArray = EMPTY_INT_ARRAY,
    private val assumptionAtomNodes: IntArray = EMPTY_INT_ARRAY,
    private val extraConditionBools: Map<Int, Boolean> = emptyMap(),
    private val sharedClauses: PolynomialLearnedClauseStore? = null,
    private val fixed: Map<Int, BigFraction> = emptyMap(),
    private val condition: PolynomialCondition = PolynomialCondition(),
    private val onSignConflictCore: ((List<PolynomialAtom>) -> Unit)? = null,
    private val eliminatedVariables: Set<Int> = emptySet(),
    private val substituteForward: ((Polynomial) -> Polynomial)? = null,
) {
    private val state = PolynomialBooleanPropagation(
        nodes = nodes,
        root = root,
        arithmetic = arithmetic,
        trackWitnesses = true,
        assumptions = assumptions,
        onBacktrack = ::rollbackPartial,
    )
    private val signs = PolynomialBooleanSigns(nodes, atoms, state, arithmetic)
    private var partialAvailable = arithmeticPruning
    private var partialSigns: PolynomialSignPropagation? = null
    private var partialTrailCursor = 0
    private val partialFrames = ArrayList<PartialFrame>()
    private var pendingSignConflict: IntArray? = null
    private var pendingRejectionCore: IntArray? = null
    private var exhaustedAtRoot = false

    // Narrow the blocking clause for the most recently yielded region to a proved numeric unsat core of atom ids.
    fun rejectLastRegion(coreAtomIds: IntArray) {
        pendingRejectionCore = coreAtomIds
    }

    // Assumption indices participating in refutation once the iterator is exhausted.
    fun conflictAssumptionIndices(): IntArray =
        if (exhaustedAtRoot) EMPTY_INT_ARRAY else state.conflictAssumptionIndices

    fun prepare(): Iterator<PolynomialBooleanRegion?> = sequence<PolynomialBooleanRegion?> {
        if (!initialize()) {
            exhaustedAtRoot = true
            return@sequence
        }
        if (arithmeticPruning) for (ready in signs.prepare()) {
            if (ready == false) {
                exhaustedAtRoot = true
                return@sequence
            }
            if (ready == null) yield(null)
        }
        val search = BooleanRegionSearch(state, checks = SignChecks())
        while (true) {
            when (search.drive()) {
                null -> yield(null)
                BooleanRegionResult.Refuted -> {
                    exhaustedAtRoot = true
                    return@sequence
                }
                BooleanRegionResult.AssumptionConflict -> return@sequence
                BooleanRegionResult.Witness -> {
                    if (!emitAndExcludeRegion()) return@sequence
                    yield(null)
                }
            }
        }
    }.iterator()

    private inner class SignChecks : BooleanRegionChecks {
        private var checkedChanges = state.numericChanges

        override fun checkPrefix(): Iterator<Boolean?>? {
            if (!partialAvailable || state.numericChanges == checkedChanges) return null
            checkedChanges = state.numericChanges
            return checkPartial()
        }

        override fun learnRefutation(): Boolean {
            val core = pendingSignConflict ?: return false
            pendingSignConflict = null
            return state.addExternalConflict(core)
        }
    }

    private suspend fun SequenceScope<PolynomialBooleanRegion?>.emitAndExcludeRegion(): Boolean {
        val proof = capture()
        pendingRejectionCore = null
        yield(proof.region)
        arithmetic.step()
        val coreAtomIds = pendingRejectionCore
        pendingRejectionCore = null
        val rejectionLits = buildRejectionLiterals(proof, coreAtomIds)
        if (!state.addExternalConflict(rejectionLits)) {
            exhaustedAtRoot = true
            return false
        }
        return true
    }

    private fun buildRejectionLiterals(proof: Proof, coreAtomIds: IntArray?): IntArray {
        if (coreAtomIds == null) return proof.blockingLiterals
        val result = IntArrayList(coreAtomIds.size)
        for (i in coreAtomIds.indices) {
            arithmetic.step()
            val nodeIndex = proof.atomNode(coreAtomIds[i])
            val assigned = if (nodeIndex >= 0) state.value(nodeIndex) else PolynomialFormula.UNASSIGNED
            if (assigned != TRUE && assigned != FALSE) return proof.blockingLiterals
            result.add(PolynomialBooleanPropagation.lit(nodeIndex, assigned xor 1))
        }
        return result.toIntArray()
    }

    private fun initialize(): Boolean {
        if (!state.initialize()) return false
        state.preferClosedAtomPhases(atoms)
        if (arithmeticPruning && !state.assignConstantAtoms(atoms)) return false
        if (sharedClauses != null && !sharedClauses.importInto(
                nodes, atoms, fixed, condition, state, arithmetic, eliminatedVariables, substituteForward,
            )
        ) {
            return false
        }
        return true
    }

    private fun checkPartial(): Iterator<Boolean?> = sequence {
        try {
            val trailEnd = state.trailSize
            var cursor = nextAtomCursor(partialTrailCursor, trailEnd)
            if (cursor == trailEnd) {
                yield(true)
                return@sequence
            }
            progress?.let { it.partialChecks++ }
            val propagation = partialSigns
                ?: PolynomialSignPropagation(signs.realCount, arithmetic).also { partialSigns = it }
            val added = ArrayList<PolynomialAtom>()
            val addedNodes = IntArrayList()
            while (cursor < trailEnd) {
                added.clear()
                addedNodes.clear()
                val chunkEnd = collectLevelChunk(cursor, trailEnd, added, addedNodes)
                val before = propagation.checkpoint()
                val conflict = awaitResult(propagation.prepare(added, addedNodes.toIntArray()))
                arithmetic.step()
                if (conflict) {
                    val coreNodes = propagation.conflictCoreTags()
                    propagation.restore(before)
                    recordPartialConflict(coreNodes)
                    yield(false)
                    return@sequence
                }
                partialFrames.add(PartialFrame(chunkEnd, propagation.checkpoint()))
                partialTrailCursor = chunkEnd
                cursor = nextAtomCursor(chunkEnd, trailEnd)
            }
            yield(true)
        } catch (_: PolynomialResourceLimit) {
            discardPartial()
            partialAvailable = false
            yield(true)
        }
    }.iterator()

    private fun nextAtomCursor(start: Int, end: Int): Int {
        var cursor = start
        while (cursor < end && nodes[state.trailAt(cursor)] !is FormulaNode.Atom) {
            arithmetic.step()
            cursor++
        }
        return cursor
    }

    private fun collectLevelChunk(
        start: Int,
        end: Int,
        added: MutableList<PolynomialAtom>,
        addedNodes: IntArrayList,
    ): Int {
        val chunkLevel = state.decisionLevel(state.trailAt(start))
        var cursor = start
        while (cursor < end) {
            arithmetic.step()
            val nodeIndex = state.trailAt(cursor)
            if (state.decisionLevel(nodeIndex) != chunkLevel) break
            val node = nodes[nodeIndex]
            if (node is FormulaNode.Atom) {
                added.add(atoms[node.atom].asserted(state.value(nodeIndex) == TRUE))
                addedNodes.add(nodeIndex)
            }
            cursor++
        }
        return cursor
    }

    private fun recordPartialConflict(coreNodes: IntArray) {
        val blockingLits = IntArray(coreNodes.size)
        val collectAtoms = onConflict != null || onSignConflictCore != null
        val required = if (collectAtoms) ArrayList<PolynomialAtom>(coreNodes.size) else null
        for (i in coreNodes.indices) {
            arithmetic.step()
            val nodeIndex = coreNodes[i]
            val value = state.value(nodeIndex)
            blockingLits[i] = PolynomialBooleanPropagation.lit(nodeIndex, value xor 1)
            if (required != null) {
                val node = nodes[nodeIndex] as FormulaNode.Atom
                required.add(atoms[node.atom].asserted(value == TRUE))
            }
        }
        pendingSignConflict = blockingLits
        progress?.let { it.partialConflicts++ }
        if (required != null) {
            onSignConflictCore?.invoke(required)
            onConflict?.let { observer ->
                arithmetic.execution.handoff {
                    observer(required.toList())
                }
            }
        }
    }

    private fun rollbackPartial(survivingTrail: Int) {
        if (partialTrailCursor <= survivingTrail) return
        while (partialFrames.isNotEmpty() && partialFrames.last().trailCursor > survivingTrail) {
            arithmetic.step()
            partialFrames.removeAt(partialFrames.lastIndex)
        }
        val propagation = partialSigns
        if (partialFrames.isNotEmpty()) {
            val frame = partialFrames.last()
            propagation?.restore(frame.checkpoint)
            partialTrailCursor = frame.trailCursor
        } else {
            propagation?.restore(PolynomialSignPropagation.EMPTY_CHECKPOINT)
            partialTrailCursor = 0
        }
    }

    private fun discardPartial() {
        partialSigns = null
        partialFrames.clear()
        partialTrailCursor = 0
    }

    private fun capture(): Proof {
        val visited = BooleanArray(nodes.size)
        val pending = IntArrayDeque()
        pending.addLast(root)
        while (pending.isNotEmpty()) {
            arithmetic.step()
            val index = pending.removeLast()
            if (visited[index]) continue
            visited[index] = true
            when (val node = nodes[index]) {
                is FormulaNode.Not -> pending.addLast(node.child)
                is FormulaNode.Junction -> {
                    val decisive = if (node.conjunction) FALSE else TRUE
                    if (state.value(index) == decisive) {
                        val selected = node.children.first { child ->
                            arithmetic.step()
                            state.witnessed(child) && state.value(child) == decisive
                        }
                        pending.addLast(selected)
                    } else for (child in node.children) {
                        arithmetic.step()
                        pending.addLast(child)
                    }
                }
                else -> Unit
            }
        }
        if (arithmeticPruning) signs.expand(visited)
        for (i in assumptionAtomNodes.indices) {
            arithmetic.step()
            visited[assumptionAtomNodes[i]] = true
        }
        val regionAtoms = LinkedHashMap<Int, Boolean>()
        val regionBools = LinkedHashMap<Int, Boolean>()
        val blocking = IntArrayList()
        val atomToNode = MutableIntIntMap()
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (!visited[index]) continue
            val value = state.value(index)
            when (node) {
                is FormulaNode.Atom -> {
                    regionAtoms[node.atom] = value == TRUE
                    atomToNode.put(node.atom, index)
                    blocking.add(PolynomialBooleanPropagation.lit(index, value xor 1))
                }
                is FormulaNode.BooleanVariable -> {
                    regionBools[node.variable] = value == TRUE
                    blocking.add(PolynomialBooleanPropagation.lit(index, value xor 1))
                }
                else -> Unit
            }
        }
        for ((id, truth) in extraConditionBools) {
            arithmetic.step()
            if (id !in regionBools) regionBools[id] = truth
        }
        return Proof(PolynomialBooleanRegion(regionAtoms, regionBools), blocking.toIntArray(), atomToNode)
    }

    private class PartialFrame(val trailCursor: Int, val checkpoint: PolynomialSignPropagation.Checkpoint)
    private class Proof(
        val region: PolynomialBooleanRegion,
        val blockingLiterals: IntArray,
        private val atomToNode: MutableIntIntMap,
    ) {
        fun atomNode(atomId: Int): Int = atomToNode.getOrDefault(atomId, -1)
    }

    private companion object {
        val EMPTY_INT_ARRAY = IntArray(0)
    }
}
