package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.FALSE
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.TRUE
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.UNASSIGNED
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList

internal data class PolynomialBooleanRegion(val atoms: Map<Int, Boolean>, val bools: Map<Int, Boolean>)

internal class PolynomialBooleanRegions(
    private val nodes: List<FormulaNode>,
    private val root: Int,
    private val atoms: List<PolynomialAtom>,
    private val arithmetic: PolynomialArithmetic,
    private val progress: PolynomialQueryProgress? = null,
    private val onConflict: ((List<PolynomialAtom>) -> Unit)? = null,
    private val arithmeticPruning: Boolean = true,
) {
    private val state = PolynomialBooleanPropagation(nodes, root, arithmetic,
        skipConfirmedParents = true, trackWitnesses = true)
    private val exclusions = ArrayList<Exclusion>()
    private val watches = arrayOfNulls<IntArrayList>(nodes.size * 2)
    private val activeDeferred = ArrayList<IntArrayList>()
    private val pendingExclusions = IntArrayDeque()
    private var exclusionTrailCursor = 0
    private val signs = PolynomialBooleanSigns(nodes, atoms, state, arithmetic)
    private var partialAvailable = arithmeticPruning
    private var partialSigns: PolynomialSignPropagation? = null
    private var partialTrailCursor = 0
    private val partialFrames = ArrayList<PartialFrame>()

    fun prepare(): Iterator<PolynomialBooleanRegion?> = sequence<PolynomialBooleanRegion?> {
        if (!initialize()) return@sequence
        if (arithmeticPruning) for (ready in signs.prepare()) {
            if (ready == false) return@sequence
            if (ready == null) yield(null)
        }
        var checkedChanges = state.numericChanges
        while (true) {
            arithmetic.step()
            if (!propagate()) {
                if (!state.backtrack()) return@sequence
                onBacktrack()
                yield(null)
                continue
            }
            if (partialAvailable && state.numericChanges != checkedChanges) {
                val checking = checkPartial()
                var consistent: Boolean? = null
                while (consistent == null) {
                    consistent = checking.next()
                    if (consistent == null) yield(null)
                }
                checkedChanges = state.numericChanges
                if (!consistent) continue
            }
            val proof = proof()
            if (proof == null) {
                check(state.decide())
            } else {
                yield(proof.region)
                arithmetic.step()
                // Exclusions record visited regions; only the numeric caller can certify their exhaustion.
                addExclusion(proof.literals, ExclusionKind.Region)
            }
            yield(null)
        }
    }.iterator()

    private fun initialize(): Boolean {
        if (!state.initialize()) return false
        if (!arithmeticPruning) return true
        // Constant predicates have the same truth in every cell of this conditioned query.
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node !is FormulaNode.Atom) continue
            val atom = atoms[node.atom]
            if (atom.polynomial.mainVariable != null) continue
            val sign = atom.polynomial.terms.firstOrNull()?.coefficient?.signum() ?: 0
            if (!state.assign(index, if (atom.holds(sign)) TRUE else FALSE)) return false
        }
        return true
    }

    private fun propagate(): Boolean {
        while (true) {
            arithmetic.step()
            if (!state.propagate()) return false
            if (!propagatePendingExclusions()) return false
            if (!propagateWatches()) return false
            if (!state.hasPending && pendingExclusions.isEmpty() && exclusionTrailCursor == state.trailSize) {
                return true
            }
        }
    }

    private fun propagatePendingExclusions(): Boolean {
        while (pendingExclusions.isNotEmpty()) {
            arithmetic.step()
            val excluded = exclusions[pendingExclusions.removeFirst()]
            if (!propagateExclusionScan(excluded)) return false
        }
        return true
    }

    private fun propagateExclusionScan(excluded: Exclusion): Boolean {
        var unknowns = 0
        var pendingNode = -1
        var pendingValue = -1
        val literalNodes = excluded.nodes
        val literalValues = excluded.values
        for (i in literalNodes.indices) {
            arithmetic.step()
            val value = state.value(literalNodes[i])
            if (value == UNASSIGNED) {
                unknowns++
                if (unknowns > 1) return true
                pendingNode = literalNodes[i]
                pendingValue = literalValues[i]
            } else if (value != literalValues[i]) return true
        }
        if (unknowns == 0) {
            used(excluded)
            return false
        }
        used(excluded)
        return state.assign(pendingNode, TRUE - pendingValue)
    }

    private fun propagateWatches(): Boolean {
        while (exclusionTrailCursor < state.trailSize) {
            arithmetic.step()
            val node = state.trailAt(exclusionTrailCursor++)
            val assignedValue = state.value(node)
            val list = watches[watchKey(node, assignedValue)] ?: continue
            var read = 0
            var write = 0
            val count = list.size
            while (read < count) {
                val id = list[read]
                val blocker = list[read + 1]
                read += WATCH_STRIDE
                arithmetic.step()
                list[write] = id
                list[write + 1] = blocker
                write += WATCH_STRIDE
                if (blocks(blocker)) continue
                val excluded = exclusions[id]
                val watched = if (excluded.nodes[0] == node) 0 else 1
                val otherNode = excluded.nodes[1 - watched]
                val otherForbidden = excluded.values[1 - watched]
                val other = watchKey(otherNode, otherForbidden)
                val otherValue = state.value(otherNode)
                if (blocks(other)) {
                    list[write - 1] = other
                    continue
                }
                val replacement = replacement(excluded)
                if (replacement >= 0) {
                    excluded.swap(watched, replacement)
                    watch(excluded.nodes[watched], excluded.values[watched], id, other)
                    write -= WATCH_STRIDE
                    continue
                }
                used(excluded)
                if (otherValue != UNASSIGNED || !state.assign(otherNode, TRUE - otherForbidden)) {
                    compactWatchList(list, read, write)
                    return false
                }
            }
            trimWatchList(list, write)
        }
        return true
    }

    /** Whether the literal under [key] has the opposite value, so no exclusion holding it can be violated. */
    private fun blocks(key: Int): Boolean = state.value(key ushr 1) == TRUE - (key and 1)

    /** The next literal outside the watches that is not at its forbidden value, or -1. */
    private fun replacement(excluded: Exclusion): Int {
        for (candidate in 2 until excluded.nodes.size) {
            arithmetic.step()
            if (state.value(excluded.nodes[candidate]) != excluded.values[candidate]) return candidate
        }
        return -1
    }

    private fun compactWatchList(list: IntArrayList, readStart: Int, writeStart: Int) {
        var read = readStart
        var write = writeStart
        while (read < list.size) {
            list[write++] = list[read++]
        }
        trimWatchList(list, write)
    }

    private fun trimWatchList(list: IntArrayList, size: Int) {
        list.truncateTo(size)
    }

    private fun addExclusion(literals: List<Literal>, kind: ExclusionKind) {
        val id = exclusions.size
        val count = literals.size
        val literalNodes = IntArray(count)
        val literalValues = IntArray(count)
        for (i in 0 until count) {
            arithmetic.step()
            literalNodes[i] = literals[i].node
            literalValues[i] = literals[i].value
        }
        val excluded = Exclusion(literalNodes, literalValues, kind)
        exclusions.add(excluded)
        if (count >= 2) {
            placeHighestLevelsFirst(excluded)
            val first = watchKey(excluded.nodes[0], excluded.values[0])
            val second = watchKey(excluded.nodes[1], excluded.values[1])
            watch(excluded.nodes[0], excluded.values[0], id, second)
            watch(excluded.nodes[1], excluded.values[1], id, first)
            val secondLevel = state.decisionLevel(excluded.nodes[1])
            if (secondLevel < state.currentLevel || secondLevel == 0) {
                defer(secondLevel, id)
            }
        } else {
            defer(0, id)
        }
        pendingExclusions.addLast(id)
    }

    private fun placeHighestLevelsFirst(excluded: Exclusion) {
        var first = 0
        var firstLevel = state.decisionLevel(excluded.nodes[0])
        var second = 1
        var secondLevel = state.decisionLevel(excluded.nodes[1])
        if (secondLevel > firstLevel) {
            first = 1
            firstLevel = secondLevel
            second = 0
            secondLevel = state.decisionLevel(excluded.nodes[0])
        }
        for (i in 2 until excluded.nodes.size) {
            arithmetic.step()
            val level = state.decisionLevel(excluded.nodes[i])
            if (level > firstLevel) {
                second = first
                secondLevel = firstLevel
                first = i
                firstLevel = level
            } else if (level > secondLevel) {
                second = i
                secondLevel = level
            }
        }
        excluded.swap(0, first)
        if (second == 0) second = first
        excluded.swap(1, second)
    }

    private fun onBacktrack() {
        val poppedLevel = state.currentLevel
        val survivingTrail = state.trailSize - 1
        exclusionTrailCursor = survivingTrail
        rollbackPartial(survivingTrail)
        pendingExclusions.clear()
        while (activeDeferred.size > poppedLevel) {
            arithmetic.step()
            activeDeferred.removeAt(activeDeferred.lastIndex)
        }
        for (level in 0 until activeDeferred.size) {
            val bucket = activeDeferred[level]
            for (i in 0 until bucket.size) {
                arithmetic.step()
                pendingExclusions.addLast(bucket[i])
            }
        }
    }

    private fun watch(node: Int, forbiddenValue: Int, id: Int, blocker: Int) {
        val key = watchKey(node, forbiddenValue)
        val list = watches[key] ?: IntArrayList().also { watches[key] = it }
        list.add(id)
        list.add(blocker)
    }

    private fun defer(level: Int, id: Int) {
        while (activeDeferred.size <= level) {
            arithmetic.step()
            activeDeferred.add(IntArrayList())
        }
        activeDeferred[level].add(id)
    }

    private fun watchKey(node: Int, forbiddenValue: Int): Int = (node shl 1) or forbiddenValue

    private fun used(exclusion: Exclusion) {
        if (exclusion.kind == ExclusionKind.Region) return
        arithmetic.step()
        progress?.let {
            it.partialExclusionUses++
            if (exclusion.uses > 0) it.partialExclusionReuses++
        }
        exclusion.uses++
    }

    private fun activePremises(
        limit: Int,
        required: MutableList<PolynomialAtom>,
        premises: MutableList<Literal>,
    ) {
        for (position in 0 until limit) {
            arithmetic.step()
            val index = state.trailAt(position)
            val node = nodes[index] as? FormulaNode.Atom ?: continue
            val value = state.value(index)
            val atom = atoms[node.atom]
            required.add(if (value == TRUE) atom else atom.complemented())
            premises.add(Literal(index, value))
        }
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
            val retained = partialSigns
            val propagation = retained ?: PolynomialSignPropagation(signs.realCount, arithmetic).also {
                partialSigns = it
                progress?.let { observed -> observed.partialBuilds++ }
            }
            progress?.let { if (retained != null) it.partialExtensions++ }
            val added = ArrayList<PolynomialAtom>()
            while (cursor < trailEnd) {
                added.clear()
                val chunkEnd = collectLevelChunk(cursor, trailEnd, added)
                progress?.let { it.partialInputAtoms += added.size }
                val before = propagation.checkpoint()
                val checking = propagation.prepare(added)
                var conflict: Boolean? = null
                while (conflict == null) {
                    conflict = checking.next()
                    if (conflict == null) yield(null)
                }
                arithmetic.step()
                if (conflict) {
                    propagation.restore(before)
                    recordPartialConflict(chunkEnd)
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
            progress?.let { it.partialDeclines++ }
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

    private fun collectLevelChunk(start: Int, end: Int, added: MutableList<PolynomialAtom>): Int {
        val chunkLevel = state.decisionLevel(state.trailAt(start))
        var cursor = start
        while (cursor < end) {
            arithmetic.step()
            val nodeIndex = state.trailAt(cursor)
            if (state.decisionLevel(nodeIndex) != chunkLevel) break
            val node = nodes[nodeIndex]
            if (node is FormulaNode.Atom) {
                val atom = atoms[node.atom]
                added.add(if (state.value(nodeIndex) == TRUE) atom else atom.complemented())
            }
            cursor++
        }
        return cursor
    }

    private fun recordPartialConflict(limit: Int) {
        val required = ArrayList<PolynomialAtom>()
        val premises = ArrayList<Literal>()
        activePremises(limit, required, premises)
        // A completed arithmetic contradiction excludes these signed predicates under every Boolean prefix.
        addExclusion(premises, ExclusionKind.Sign)
        progress?.let {
            it.partialConflicts++
            it.partialConflictPremises += premises.size
        }
        onConflict?.let { observer ->
            arithmetic.execution.handoff {
                observer(required.toList())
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

    private fun proof(): Proof? {
        if (!state.witnessed(root)) return null
        return capture()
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
        val atoms = LinkedHashMap<Int, Boolean>()
        val bools = LinkedHashMap<Int, Boolean>()
        val literals = ArrayList<Literal>()
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (!visited[index]) continue
            val value = state.value(index)
            when (node) {
                is FormulaNode.Atom -> {
                    atoms[node.atom] = value == TRUE
                    literals.add(Literal(index, value))
                }
                is FormulaNode.BooleanVariable -> {
                    bools[node.variable] = value == TRUE
                    literals.add(Literal(index, value))
                }
                else -> Unit
            }
        }
        return Proof(PolynomialBooleanRegion(atoms, bools), literals)
    }

    private class Literal(val node: Int, val value: Int)
    private class PartialFrame(val trailCursor: Int, val checkpoint: PolynomialSignPropagation.Checkpoint)
    private enum class ExclusionKind { Region, Sign }
    private class Exclusion(val nodes: IntArray, val values: IntArray, val kind: ExclusionKind, var uses: Long = 0) {
        fun swap(left: Int, right: Int) {
            if (left == right) return
            val node = nodes[left]
            nodes[left] = nodes[right]
            nodes[right] = node
            val value = values[left]
            values[left] = values[right]
            values[right] = value
        }
    }
    private class Proof(val region: PolynomialBooleanRegion, val literals: List<Literal>)

    private companion object {
        // Each watch entry is an exclusion id and the key of a literal that keeps it satisfied while set.
        const val WATCH_STRIDE = 2
    }
}
