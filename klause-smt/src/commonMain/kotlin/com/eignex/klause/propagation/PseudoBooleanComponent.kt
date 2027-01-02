package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum

// Pseudo-Boolean rows `Σ weights(k)·literals(k) ≥ degree` hosted by an incremental search session.
// Terms are sorted by descending weight; per-literal watcher postings update each row's slack
// (`total - degree - falsifiedWeight`) incrementally and explain forced/conflicting rows on demand.
@InternalKlauseApi
class PseudoBooleanComponent : SearchComponent {
    private class Row(val literals: IntArray, val weights: Array<BigInt>, val limit: BigInt, var slack: BigInt)

    var watchedBooleans: DynamicBits? = null
    private val localOf = MutableIntIntMap()
    private val sharedOf = IntArrayList()
    private val rows = ArrayList<Row>()
    private var truth = ByteArray(0)
    private var varLevel = IntArray(0)
    private var trailPos = IntArray(0)
    private var reasonRow = IntArray(0)
    private var watches = emptyArray<LongArrayList>()
    private val trail = IntArrayList()
    private val marks = IntArrayList()
    private var propHead = 0
    private var published = 0
    private var refutedAtRoot = false

    fun addRow(weights: Array<BigInt>, literals: IntArray, degree: BigInt, context: SearchContext) {
        check(context.decisionLevel == 0) { "a pseudo-Boolean row is added at the root" }
        val order = argsortBy(literals.size) { a, b -> weights[b].compareTo(weights[a]) }
        val sortedW = Array(order.size) { weights[order[it]] }
        val sortedL = localLiterals(IntArray(order.size) { literals[order[it]] }, context)
        var work = order.size.toLong()
        if (!refutedAtRoot && propagateQueue(0) { work += it } >= 0) refutedAtRoot = true
        val limit = sortedW.fold(BIG_ZERO) { acc, w -> acc + w } - degree
        var slack = limit
        for (i in sortedL.indices) if (isFalse(sortedL[i])) slack -= sortedW[i]
        val rowIdx = rows.size
        val row = Row(sortedL, sortedW, limit, slack).also(rows::add)
        for (i in sortedL.indices) watches[sortedL[i]].add((rowIdx.toLong() shl 32) or (i.toLong() and 0xFFFF_FFFFL))
        if (!refutedAtRoot) {
            if (row.slack.signum() < 0) refutedAtRoot = true
            else {
                forceFromRow(rowIdx, row, 0)
                if (propagateQueue(0) { work += it } >= 0) refutedAtRoot = true
            }
        }
        context.executionControls.cancellation.charge(work)
        context.requestPropagation()
    }

    @Suppress("ReturnCount")
    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
        if (rows.isEmpty() || decision !is SearchDecision.Bool) return ComponentResult.Consistent
        val v = localOf.getOrDefault(Lit.variable(decision.literal), -1)
        if (v < 0) return ComponentResult.Consistent
        if (refutedAtRoot) return ROOT_CONFLICT
        val value = Lit.isPositive(decision.literal)
        val cur = truth[v]
        if (cur != UNASSIGNED) {
            if ((cur == TRUE) == value) return ComponentResult.Consistent
            val told = publishForced(context)
            return if (told !is ComponentResult.Consistent) told
            else ComponentResult.Conflict(reasonFor(Lit.make(sharedOf[v], cur == TRUE)))
        }
        val level = context.decisionLevel
        if (level > 0) while (marks.size < level) marks.add(trail.size)
        var work = 1L
        pin(v, value, level, -1)
        val conflictRow = propagateQueue(level) { work += it }
        context.executionControls.cancellation.charge(work)
        val told = publishForced(context)
        if (told !is ComponentResult.Consistent || conflictRow < 0) return told
        if (level == 0) return ROOT_CONFLICT.also { refutedAtRoot = true }
        return ComponentResult.Conflict(explainRow(conflictRow, Lit.NONE, Int.MAX_VALUE))
    }

    override fun propagate(context: SearchContext): ComponentResult =
        if (rows.isEmpty()) ComponentResult.Consistent else if (refutedAtRoot) ROOT_CONFLICT else publishForced(context)

    override fun retract(decisionLevel: Int) {
        if (marks.size <= decisionLevel) return
        val target = marks[decisionLevel]
        marks.truncateTo(decisionLevel)
        for (pos in trail.size - 1 downTo target) {
            val v = trail[pos]
            val wasTrue = truth[v] == TRUE
            truth[v] = UNASSIGNED
            reasonRow[v] = -1
            if (pos < propHead) {
                val list = watches[Lit.make(v, !wasTrue)]
                for (i in 0 until list.size) {
                    val p = list[i]
                    val row = rows[(p ushr 32).toInt()]
                    row.slack += row.weights[p.toInt()]
                }
            }
        }
        trail.truncateTo(target)
        propHead = minOf(propHead, target)
        published = minOf(published, target)
    }

    @Suppress("ReturnCount")
    override fun reasonFor(literal: Int): SearchExplanation? {
        if (rows.isEmpty()) return null
        val v = localOf.getOrDefault(Lit.variable(literal), -1)
        if (v < 0 || truth[v] == UNASSIGNED || (truth[v] == TRUE) != Lit.isPositive(literal)) return null
        if (varLevel[v] == 0) return SearchExplanation(intArrayOf(literal))
        val rowIdx = reasonRow[v]
        return if (rowIdx < 0) null else explainRow(rowIdx, Lit.make(v, Lit.isPositive(literal)), trailPos[v])
    }

    private fun publishForced(context: SearchContext): ComponentResult {
        while (published < trail.size) {
            val v = trail[published]
            if (reasonRow[v] < 0) {
                published++
                continue
            }
            val literal = Lit.make(sharedOf[v], truth[v] == TRUE)
            when (val result = context.publish(literal)) {
                ComponentResult.Consistent -> published++
                is ComponentResult.Conflict -> {
                    if (context.decisionLevel == 0) refutedAtRoot = true
                    return ComponentResult.Conflict(reasonFor(literal))
                }
                ComponentResult.Indeterminate -> return result
            }
        }
        return ComponentResult.Consistent
    }

    private fun propagateQueue(level: Int, onWork: (Long) -> Unit): Int {
        while (propHead < trail.size) {
            val v = trail[propHead++]
            val list = watches[Lit.make(v, truth[v] != TRUE)]
            onWork(list.size.toLong() + 1L)
            var conflictRow = -1
            for (i in 0 until list.size) {
                val p = list[i]
                val rowIdx = (p ushr 32).toInt()
                val row = rows[rowIdx]
                row.slack -= row.weights[p.toInt()]
                if (conflictRow < 0 && row.slack.signum() < 0) conflictRow = rowIdx
            }
            if (conflictRow >= 0) return conflictRow
            for (i in 0 until list.size) {
                val rowIdx = (list[i] ushr 32).toInt()
                val row = rows[rowIdx]
                if (row.weights.isNotEmpty() &&
                    row.weights[0] > row.slack) onWork(forceFromRow(rowIdx, row, level).toLong())
            }
        }
        return -1
    }

    private fun forceFromRow(rowIdx: Int, row: Row, level: Int): Int {
        var scanned = 0
        for (i in row.literals.indices) {
            scanned++
            if (row.weights[i] <= row.slack) break
            val lit = row.literals[i]
            val v = Lit.variable(lit)
            if (truth[v] == UNASSIGNED) pin(v, Lit.isPositive(lit), level, rowIdx)
        }
        return scanned
    }

    private fun explainRow(rowIdx: Int, forcedLit: Int, beforePos: Int): SearchExplanation {
        val row = rows[rowIdx]
        var threshold = row.limit
        var dropped = BIG_ZERO
        for (i in row.literals.indices) {
            val lit = row.literals[i]
            if (lit == forcedLit) threshold -= row.weights[i]
            val v = Lit.variable(lit)
            if (trailPos[v] < beforePos && varLevel[v] == 0 && isFalse(lit)) dropped += row.weights[i]
        }
        val out = IntArrayList()
        for (i in row.literals.indices) {
            if (dropped > threshold) break
            val lit = row.literals[i]
            val v = Lit.variable(lit)
            if (trailPos[v] < beforePos && varLevel[v] > 0 && isFalse(lit)) {
                out.add(Lit.make(sharedOf[v], Lit.isPositive(lit)))
                dropped += row.weights[i]
            }
        }
        if (forcedLit != Lit.NONE) out.add(Lit.make(sharedOf[Lit.variable(forcedLit)], Lit.isPositive(forcedLit)))
        return SearchExplanation(out.toIntArray())
    }

    private fun pin(v: Int, value: Boolean, level: Int, reason: Int) {
        truth[v] = if (value) TRUE else FALSE
        varLevel[v] = level
        trailPos[v] = trail.size
        reasonRow[v] = reason
        trail.add(v)
    }

    private fun isFalse(lit: Int): Boolean =
        truth[Lit.variable(lit)].let { it != UNASSIGNED && (it == TRUE) != Lit.isPositive(lit) }

    private fun localLiterals(literals: IntArray, context: SearchContext): IntArray {
        val firstNew = sharedOf.size
        val local = IntArray(literals.size) { index ->
            val shared = Lit.variable(literals[index])
            var v = localOf.getOrDefault(shared, -1)
            if (v < 0) {
                v = sharedOf.size
                sharedOf.add(shared)
                localOf.put(shared, v)
                watchedBooleans?.set(shared)
            }
            Lit.make(v, Lit.isPositive(literals[index]))
        }
        if (sharedOf.size > truth.size) {
            val old = truth.size
            val next = sharedOf.size
            truth = truth.copyOf(next)
            varLevel = varLevel.copyOf(next)
            trailPos = trailPos.copyOf(next)
            reasonRow = IntArray(next) { if (it < old) reasonRow[it] else -1 }
            watches = Array(next * 2) { if (it < old * 2) watches[it] else LongArrayList() }
        }
        for (v in firstNew until sharedOf.size) context.boolValue(sharedOf[v])?.let { pin(v, it, 0, -1) }
        return local
    }

    private companion object {
        const val UNASSIGNED: Byte = 0
        const val TRUE: Byte = 1
        const val FALSE: Byte = 2
        val ROOT_CONFLICT = ComponentResult.Conflict(SearchExplanation(emptyIntArray()))
    }
}
