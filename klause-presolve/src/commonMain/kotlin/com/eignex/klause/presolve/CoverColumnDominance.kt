package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ScanMeter
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.addExactOrNull

@InternalKlauseApi
object CoverColumnDominance {
    private class Work(private val cancellation: ExecutionControl) : AutoCloseable {
        private val scan = ScanMeter(cancellation)
        val stopped: Boolean get() = scan.stopped

        fun visit(): Boolean = scan.visit(1L)

        fun admitCosts(costs: Map<Int, Long>): Boolean {
            val indexedPositive = costs.indexedPositiveBooleanWeight()
            if (indexedPositive != null) {
                return visit() && indexedPositive
            }
            for (cost in costs.values) {
                if (!visit()) return false
                if (cost > 0L) return true
            }
            return false
        }

        fun flush() = scan.flush()

        fun check(): Boolean = scan.check()

        override fun close() {
            scan.close()
            if (scan.stopped) cancellation()
        }
    }

    private class Column {
        var clauseCount = 0
        var signature = 0L
        var anchor = -1
        var anchorWidth = Int.MAX_VALUE
    }

    private class ScanState(numBools: Int) {
        val eligible = BooleanArray(numBools) { true }
        val colMeta = arrayOfNulls<Column>(numBools)
        val occCount = ByteArray(numBools)
        val binCount = ByteArray(numBools)
        val binSlot0 = IntArray(numBools) { -1 }
        val binSlot1 = IntArray(numBools) { -1 }
        var binaryMixSlots: IntArrayList? = null

        fun bumpOcc(v: Int) {
            val current = occCount[v].toInt()
            if (current < 3) occCount[v] = (current + 1).toByte()
        }

        fun disqualify(v: Int) {
            occCount[v] = 3
            eligible[v] = false
        }

        fun recordBinaryMix(v: Int, slot: Int) {
            bumpOcc(v)
            when (binCount[v].toInt()) {
                0 -> {
                    binSlot0[v] = slot
                    binCount[v] = 1
                }
                1 -> {
                    binSlot1[v] = slot
                    binCount[v] = 2
                }
                2 -> binCount[v] = 3
            }
        }
    }

    // Sole-channel positive-cost equivalence mirrors g <-> x (e.g. priced unit guards): g appears only
    // in (+g v -x) and (-g v +x), so its cost transfers onto x and its two clauses do not block cover dominance.
    private class MirrorChannels(numBools: Int, slotCount: Int) {
        val channelSlots = BooleanArray(slotCount)
        val effectiveCost = LongArray(numBools)
        val hasEffectiveCost = BooleanArray(numBools)
        val mirrorHead = IntArray(numBools) { -1 }
        val mirrorNext = IntArray(numBools) { -1 }

        fun costOf(v: Int, costs: Map<Int, Long>): Long =
            if (hasEffectiveCost[v]) effectiveCost[v] else costs[v] ?: 0L

        fun isChannelSlot(slot: Int): Boolean = channelSlots[slot]

        fun pinMirrorsFalse(matrix: PresolveMatrix, x: Int): Boolean {
            var pinned = false
            var g = mirrorHead[x]
            while (g >= 0) {
                if (matrix.pinBool(g, false, ExecutionControl.Never)) pinned = true
                g = mirrorNext[g]
            }
            return pinned
        }
    }

    // Pins dominated positive-cost Boolean cover columns directly into matrix.columns using the shared
    // MatrixOccurrenceIndex with zero private reader tables.
    fun pinOnMatrix(
        matrix: PresolveMatrix,
        costs: Map<Int, Long>,
        control: ExecutionControl = ExecutionControl.Never,
        resume: PassResume = PassResume(),
    ): MatrixPassResult {
        if (costs.isEmpty() || matrix.numBoolVars == 0) {
            resume.clear()
            return MatrixPassResult.UNCHANGED
        }
        if (control()) return MatrixPassResult.INTERRUPTED
        return Work(control).use { work -> pinOnMatrixWithin(matrix, costs, work, control, resume) }
    }

    private fun pinOnMatrixWithin(
        matrix: PresolveMatrix,
        costs: Map<Int, Long>,
        work: Work,
        control: ExecutionControl,
        resume: PassResume,
    ): MatrixPassResult {
        if (!work.admitCosts(costs)) {
            if (!work.stopped) resume.clear()
            return MatrixPassResult(changed = false, interrupted = work.stopped)
        }
        work.flush()
        val numBools = matrix.numBoolVars
        if (!control.fitsPresolveEntry(numBools.toLong() + matrix.slotCount)) return MatrixPassResult.INTERRUPTED

        val state = scanMatrix(matrix, work) ?: return MatrixPassResult.INTERRUPTED
        val mirrors = if (state.binaryMixSlots != null) {
            resolveMirrors(matrix, costs, state, work) ?: return MatrixPassResult.INTERRUPTED
        } else {
            null
        }

        val startVar = resume.nextIndex.coerceIn(0, numBools)
        val wrap = startVar > 0 && !resume.unchangedSinceStop(matrix, bools = true)
        val slotMarks = GenerationMarks(matrix.slotCount)
        var changed = false

        fun scanRange(from: Int, to: Int): Int {
            for (x in from until to) {
                if (!work.visit()) return x
                val column = state.colMeta[x] ?: continue
                val cost = mirrors?.costOf(x, costs) ?: (costs[x] ?: 0L)
                if (!state.eligible[x] || cost <= 0L) continue
                val anchor = matrix.factorOrNull(column.anchor) as? Clause ?: continue
                val xSlots = matrix.liveBoolSlots(x, ExecutionControl.Never)
                for (lit in anchor.literals) {
                    if (!work.visit()) return x
                    val y = Lit.variable(lit)
                    val otherCost = mirrors?.costOf(y, costs) ?: (costs[y] ?: 0L)
                    if (!state.eligible[y] || otherCost < 0L || cost <= otherCost) continue
                    val other = state.colMeta[y] ?: continue
                    if (column.clauseCount > other.clauseCount ||
                        (column.signature and other.signature) != column.signature
                    ) {
                        continue
                    }
                    val ySlots = matrix.liveBoolSlots(y, ExecutionControl.Never)
                    slotMarks.clear()
                    val contained = containsAllSlots(ySlots, xSlots, slotMarks, work, mirrors)
                    when (contained) {
                        null -> return x
                        false -> continue
                        true -> {
                            if (matrix.pinBool(x, false, ExecutionControl.Never)) changed = true
                            if (mirrors != null && !matrix.infeasible && mirrors.pinMirrorsFalse(matrix, x)) {
                                changed = true
                            }
                            if (matrix.infeasible) return to
                            break
                        }
                    }
                }
            }
            return to
        }

        val firstStop = scanRange(startVar, numBools)
        if (firstStop < numBools) {
            resume.recordStop(matrix, firstStop, numBools)
            return MatrixPassResult(changed = changed, interrupted = true)
        }
        if (wrap && !matrix.infeasible) {
            val wrapStop = scanRange(0, startVar)
            if (wrapStop < startVar) {
                resume.recordStop(matrix, wrapStop, numBools)
                return MatrixPassResult(changed = changed, interrupted = true)
            }
        }
        resume.clear()
        return MatrixPassResult(changed = changed)
    }

    private fun scanMatrix(matrix: PresolveMatrix, work: Work): ScanState? {
        val numBools = matrix.numBoolVars
        val columns = matrix.columns
        val state = ScanState(numBools)
        for (v in 0 until numBools) {
            if (!work.visit()) return null
            if (columns.isBoolPinned(v)) state.eligible[v] = false
        }
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (!work.visit()) return null
            val row = matrix.rowOrNull(slot)
            if (row != null) {
                if (!scanRow(row, state, work)) return null
                continue
            }
            val factor = matrix.factorOrNull(slot) ?: continue
            if (!scanFactor(slot, factor, numBools, state, work)) return null
        }
        return if (work.check()) state else null
    }

    private fun scanRow(row: MatrixRow, state: ScanState, work: Work): Boolean {
        // Any MatrixRow (Cardinality, PseudoBoolean, reified Linear, etc.) excludes its Boolean columns.
        for (k in 0 until row.size) {
            val ref = row.refs[k]
            if (Term.isBool(ref)) {
                if (!work.visit()) return false
                state.disqualify(Lit.variable(Term.lit(ref)))
            }
        }
        if (!row.isUnconditional) {
            if (!work.visit()) return false
            state.disqualify(row.activator)
        }
        return true
    }

    private fun scanFactor(slot: Int, factor: Factor, numBools: Int, state: ScanState, work: Work): Boolean {
        val clause = factor as? Clause
        if (clause != null && isBinaryOppositePolarity(clause, numBools)) {
            if (!work.visit() || !work.visit()) return false
            val v0 = Lit.variable(clause.literals[0])
            val v1 = Lit.variable(clause.literals[1])
            state.recordBinaryMix(v0, slot)
            state.recordBinaryMix(v1, slot)
            val list = state.binaryMixSlots ?: IntArrayList().also { state.binaryMixSlots = it }
            list.add(slot)
            return true
        }
        var cover = clause != null && clause.literals.size > 1
        if (clause != null) {
            for (lit in clause.literals) {
                if (!work.visit()) return false
                if (!Lit.isPositive(lit) || Lit.variable(lit) >= numBools) cover = false
            }
        }
        for (v in factor.boolVars) {
            if (!work.visit()) return false
            if (cover) {
                state.bumpOcc(v)
                val width = checkNotNull(clause).literals.size
                val col = state.colMeta[v] ?: Column().also { state.colMeta[v] = it }
                col.clauseCount++
                col.signature = col.signature or (1L shl (slot and 63))
                if (width < col.anchorWidth) {
                    col.anchor = slot
                    col.anchorWidth = width
                }
            } else if (v < numBools) {
                state.disqualify(v)
            }
        }
        return true
    }

    private fun isBinaryOppositePolarity(clause: Clause, numBools: Int): Boolean {
        val lits = clause.literals
        if (lits.size != 2) return false
        val l0 = lits[0]
        val l1 = lits[1]
        val v0 = Lit.variable(l0)
        val v1 = Lit.variable(l1)
        return v0 < numBools && v1 < numBools && v0 != v1 && Lit.isPositive(l0) != Lit.isPositive(l1)
    }

    private fun resolveMirrors(
        matrix: PresolveMatrix,
        costs: Map<Int, Long>,
        state: ScanState,
        work: Work,
    ): MirrorChannels? {
        val binaryMixSlots = state.binaryMixSlots ?: return null
        val channels = MirrorChannels(matrix.numBoolVars, matrix.slotCount)
        for (i in 0 until binaryMixSlots.size) {
            if (!work.visit()) return null
            val slot = binaryMixSlots[i]
            if (channels.channelSlots[slot]) continue
            val clause = matrix.factorOrNull(slot) as Clause
            val v0 = Lit.variable(clause.literals[0])
            val v1 = Lit.variable(clause.literals[1])
            if (!tryAttachMirror(matrix, costs, v0, v1, state, channels)) {
                tryAttachMirror(matrix, costs, v1, v0, state, channels)
            }
        }
        for (i in 0 until binaryMixSlots.size) {
            if (!work.visit()) return null
            val slot = binaryMixSlots[i]
            if (channels.channelSlots[slot]) continue
            val clause = matrix.factorOrNull(slot) as Clause
            state.eligible[Lit.variable(clause.literals[0])] = false
            state.eligible[Lit.variable(clause.literals[1])] = false
        }
        return channels
    }

    private fun tryAttachMirror(
        matrix: PresolveMatrix,
        costs: Map<Int, Long>,
        mirror: Int,
        target: Int,
        state: ScanState,
        channels: MirrorChannels,
    ): Boolean {
        if (!state.eligible[target]) return false
        if (state.occCount[mirror].toInt() != 2 ||
            state.binCount[mirror].toInt() != 2 ||
            state.occCount[target].toInt() <= 2
        ) {
            return false
        }
        val columns = matrix.columns
        if (columns.isBoolPinned(mirror) || columns.isBoolPinned(target)) return false
        val mirrorCost = costs[mirror] ?: 0L
        if (mirrorCost <= 0L) return false
        val s0 = state.binSlot0[mirror]
        val s1 = state.binSlot1[mirror]
        if (s0 < 0 || s1 < 0 || s0 == s1 || channels.channelSlots[s0] || channels.channelSlots[s1]) return false
        if (!isEquivalencePair(matrix, s0, s1, mirror, target)) return false
        channels.channelSlots[s0] = true
        channels.channelSlots[s1] = true
        state.eligible[mirror] = false
        channels.mirrorNext[mirror] = channels.mirrorHead[target]
        channels.mirrorHead[target] = mirror
        val summed = addExactOrNull(channels.costOf(target, costs), mirrorCost)
        if (summed == null) {
            state.eligible[target] = false
        } else {
            channels.effectiveCost[target] = summed
            channels.hasEffectiveCost[target] = true
        }
        return true
    }

    private fun isEquivalencePair(
        matrix: PresolveMatrix,
        slot0: Int,
        slot1: Int,
        mirror: Int,
        target: Int,
    ): Boolean {
        val c0 = matrix.factorOrNull(slot0) as? Clause ?: return false
        val c1 = matrix.factorOrNull(slot1) as? Clause ?: return false
        val pos0 = mirrorPolarity(c0, mirror, target) ?: return false
        val pos1 = mirrorPolarity(c1, mirror, target) ?: return false
        return pos0 != pos1
    }

    private fun mirrorPolarity(clause: Clause, mirror: Int, target: Int): Boolean? {
        val l0 = clause.literals[0]
        val l1 = clause.literals[1]
        return when {
            Lit.variable(l0) == mirror && Lit.variable(l1) == target -> Lit.isPositive(l0)
            Lit.variable(l1) == mirror && Lit.variable(l0) == target -> Lit.isPositive(l1)
            else -> null
        }
    }

    private fun containsAllSlots(
        superset: IntArray,
        subset: IntArray,
        marks: GenerationMarks,
        work: Work,
        mirrors: MirrorChannels?,
    ): Boolean? {
        for (slot in superset) {
            if (!work.visit()) return null
            marks.add(slot)
        }
        for (slot in subset) {
            if (!work.visit()) return null
            if (mirrors != null && mirrors.isChannelSlot(slot)) continue
            if (slot !in marks) return false
        }
        return true
    }
}
