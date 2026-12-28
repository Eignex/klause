package com.eignex.klause.localsearch

import com.eignex.util.arrays.emptyBooleanArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntHashSet
import kotlin.math.abs

// Per-search incremental functional-graph state stored in `state.refPayload[factorId]`. Maintains cycle membership
// and positions so single-edge probes run in O(1) on cycle edges and O(tail) on tree edges without allocating.
internal class CircuitLsState(n: Int, subcircuit: Boolean) {
    val raw = LongArray(n)
    val next = IntArray(n) { -1 }
    val cycleId = IntArray(n) { -1 }
    val cyclePos = IntArray(n)
    val cycleLen = IntArray(n)
    val stamp = IntArray(n)
    val enterStep = IntArray(n)
    val included = if (subcircuit) BooleanArray(n) else emptyBooleanArray()
    val inIncludedCount = if (subcircuit) IntArray(n) else emptyIntArray()
    var numCycles = 0
    var nodesInCycles = 0
    var numSelfLoops = 0
    var numOob = 0
    var numIncluded = 0
    var numPointToExcluded = 0
    var nextCycleId = 1
    var stampEpoch = 0
}

internal class CircuitScoring(private val succ: IntArray, private val subcircuit: Boolean) {
    private val n: Int = succ.size
    private val hasAliasedVars: Boolean = run {
        if (n <= 1) return@run false
        val seen = IntHashSet(n)
        for (v in succ) if (!seen.add(v)) return@run true
        false
    }

    fun initialize(state: LocalSearchState, factorId: Int): Int {
        if (n == 0) {
            state.intPayload[factorId] = 0
            return 0
        }
        if (n == 1) {
            val c = singleNodeCost(state.assignment.intValue(succ[0]))
            state.intPayload[factorId] = c
            return c
        }
        val ls = (state.refPayload[factorId] as? CircuitLsState)
            ?: CircuitLsState(n, subcircuit).also { state.refPayload[factorId] = it }
        rebuild(state, ls)
        val c = currentCost(ls)
        state.intPayload[factorId] = c
        return c
    }

    fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, pos: Int, newValue: Long): Int {
        if (n == 0) return 0
        if (n == 1) {
            return singleNodeCost(newValue) - state.intPayload[factorId]
        }
        val ls = state.refPayload[factorId] as CircuitLsState
        if (hasAliasedVars) {
            return scanWithVarOverride(state, ls, intVar, newValue) - state.intPayload[factorId]
        }
        val oldVal = ls.raw[pos]
        if (oldVal == newValue) return 0
        val newCost = if (subcircuit) {
            deltaSubcircuitCost(ls, pos, oldVal, newValue)
        } else {
            deltaCircuitCost(ls, pos, oldVal, newValue)
        }
        return newCost - state.intPayload[factorId]
    }

    fun applyIntSet(state: LocalSearchState, factorId: Int, pos: Int): Int {
        if (n == 0) return 0
        val oldCost = state.intPayload[factorId]
        if (n == 1) {
            val newCost = singleNodeCost(state.assignment.intValue(succ[0]))
            state.intPayload[factorId] = newCost
            return newCost - oldCost
        }
        val ls = state.refPayload[factorId] as CircuitLsState
        if (hasAliasedVars) {
            rebuild(state, ls)
            val newCost = currentCost(ls)
            state.intPayload[factorId] = newCost
            return newCost - oldCost
        }
        val newVal = state.assignment.intValue(succ[pos])
        val oldVal = ls.raw[pos]
        if (oldVal == newVal) return 0
        if (subcircuit) {
            applySubcircuitEdge(state, ls, pos, oldVal, newVal)
        } else {
            applyCircuitEdge(state, ls, pos, oldVal, newVal)
        }
        val newCost = currentCost(ls)
        state.intPayload[factorId] = newCost
        return newCost - oldCost
    }

    private fun singleNodeCost(value: Long): Int = if (value == 0L) 0 else 1

    private fun currentCost(ls: CircuitLsState): Int = if (subcircuit) {
        cost(ls.numCycles, ls.nodesInCycles, ls.numIncluded, ls.numPointToExcluded, ls.numOob)
    } else {
        cost(ls.numCycles, ls.nodesInCycles, n, ls.numSelfLoops, ls.numOob)
    }

    // Violation of `nodes` nodes that must share one cycle, with `stray` arcs leaving it. No node needs no cycle.
    private fun cost(cycles: Int, covered: Int, nodes: Int, stray: Int, oob: Int): Int =
        if (nodes == 0) oob else abs(cycles - 1) + (nodes - covered) + stray + oob

    private fun isOob(value: Long): Boolean = value < 0L || value >= n

    private fun isArc(pos: Int, value: Long): Boolean = !isOob(value) && value != pos.toLong()

    private fun isExcluded(ls: CircuitLsState, node: Int): Boolean =
        !ls.included[node] && ls.raw[node] == node.toLong()

    private fun change(from: Boolean, to: Boolean): Int = (if (to) 1 else 0) - (if (from) 1 else 0)

    private fun deltaCircuitCost(ls: CircuitLsState, pos: Int, oldVal: Long, newVal: Long): Int {
        val numOob = ls.numOob + change(isOob(oldVal), isOob(newVal))
        val numSelfLoops = ls.numSelfLoops + change(oldVal == pos.toLong(), newVal == pos.toLong())
        val (dCycles, dNodes) = simulateEdgeDelta(ls, pos, if (isArc(pos, newVal)) newVal.toInt() else -1)
        return cost(ls.numCycles + dCycles, ls.nodesInCycles + dNodes, n, numSelfLoops, numOob)
    }

    private fun applyCircuitEdge(state: LocalSearchState, ls: CircuitLsState, pos: Int, oldVal: Long, newVal: Long) {
        ls.raw[pos] = newVal
        ls.numOob += change(isOob(oldVal), isOob(newVal))
        ls.numSelfLoops += change(oldVal == pos.toLong(), newVal == pos.toLong())
        applySingleEdge(state, ls, pos, if (isArc(pos, newVal)) newVal.toInt() else -1)
    }

    // Changing how a node with incoming arcs is excluded moves the arcs of its predecessors as well.
    private fun movesPredecessors(ls: CircuitLsState, pos: Int, oldVal: Long, newVal: Long): Boolean =
        ls.inIncludedCount[pos] > 0 && (isArc(pos, oldVal) != isArc(pos, newVal) ||
            (oldVal == pos.toLong()) != (newVal == pos.toLong()))

    private fun deltaSubcircuitCost(ls: CircuitLsState, pos: Int, oldVal: Long, newVal: Long): Int {
        if (movesPredecessors(ls, pos, oldVal, newVal)) return scanSubcircuitWithPosOverride(ls, pos, newVal)
        val oldTarget = if (isArc(pos, oldVal)) oldVal.toInt() else -1
        val newTarget = if (isArc(pos, newVal)) newVal.toInt() else -1
        val numOob = ls.numOob + change(isOob(oldVal), isOob(newVal))
        val numIncluded = ls.numIncluded + change(oldTarget >= 0, newTarget >= 0)
        if (numIncluded == 0) return numOob
        val numPointToExcluded = ls.numPointToExcluded + change(
            oldTarget >= 0 && isExcluded(ls, oldTarget),
            newTarget >= 0 && isExcluded(ls, newTarget),
        )
        val newNext = if (newTarget >= 0 && ls.included[newTarget]) newTarget else -1
        val (dCycles, dNodes) = simulateEdgeDelta(ls, pos, newNext)
        return cost(ls.numCycles + dCycles, ls.nodesInCycles + dNodes, numIncluded, numPointToExcluded, numOob)
    }

    private fun applySubcircuitEdge(state: LocalSearchState, ls: CircuitLsState, pos: Int, oldVal: Long, newVal: Long) {
        if (movesPredecessors(ls, pos, oldVal, newVal)) {
            rebuild(state, ls)
            return
        }
        val oldTarget = if (isArc(pos, oldVal)) oldVal.toInt() else -1
        val newTarget = if (isArc(pos, newVal)) newVal.toInt() else -1
        if (oldTarget >= 0) {
            ls.inIncludedCount[oldTarget]--
            if (isExcluded(ls, oldTarget)) ls.numPointToExcluded--
        }
        ls.raw[pos] = newVal
        ls.included[pos] = newTarget >= 0
        ls.numOob += change(isOob(oldVal), isOob(newVal))
        ls.numIncluded += change(oldTarget >= 0, newTarget >= 0)
        if (newTarget >= 0) {
            ls.inIncludedCount[newTarget]++
            if (isExcluded(ls, newTarget)) ls.numPointToExcluded++
        }
        val newNext = if (newTarget >= 0 && ls.included[newTarget]) newTarget else -1
        applySingleEdge(state, ls, pos, newNext)
    }

    // Packs (deltaCycles, deltaNodes) into a Long to avoid heap allocation on every candidate probe.
    private fun simulateEdgeDelta(ls: CircuitLsState, pos: Int, newNext: Int): Long {
        if (ls.next[pos] == newNext) return 0L
        val brokenCid = ls.cycleId[pos]
        val oldLen = ls.cycleLen[pos]
        var dCycles = if (oldLen > 0) -1 else 0
        var dNodes = -oldLen
        if (newNext >= 0) {
            var cur = newNext
            var steps = 1
            while (cur >= 0) {
                if (cur == pos) {
                    dCycles++
                    dNodes += steps
                    break
                }
                val cid = ls.cycleId[cur]
                if (cid >= 0) {
                    if (cid == brokenCid) {
                        val rem = (ls.cyclePos[pos] - ls.cyclePos[cur] + oldLen) % oldLen
                        dCycles++
                        dNodes += steps + rem
                    }
                    break
                }
                cur = ls.next[cur]
                steps++
            }
        }
        return (dCycles.toLong() shl 32) or (dNodes.toLong() and 0xFFFF_FFFFL)
    }

    private operator fun Long.component1(): Int = (this shr 32).toInt()
    private operator fun Long.component2(): Int = this.toInt()

    private fun applySingleEdge(state: LocalSearchState, ls: CircuitLsState, pos: Int, newNext: Int) {
        if (ls.next[pos] == newNext) return
        val oldLen = ls.cycleLen[pos]
        if (oldLen > 0) {
            var u = pos
            repeat(oldLen) {
                ls.cycleId[u] = -1
                ls.cyclePos[u] = 0
                ls.cycleLen[u] = 0
                u = ls.next[u]
            }
            ls.numCycles--
            ls.nodesInCycles -= oldLen
        }
        ls.next[pos] = newNext
        if (newNext >= 0) {
            var cur = newNext
            var steps = 1
            while (cur >= 0 && cur != pos && ls.cycleId[cur] < 0) {
                cur = ls.next[cur]
                steps++
            }
            if (cur == pos) {
                if (ls.nextCycleId == Int.MAX_VALUE) {
                    rebuild(state, ls)
                    return
                }
                labelCycle(ls, pos, steps)
            }
        }
    }

    private fun labelCycle(ls: CircuitLsState, entry: Int, length: Int) {
        val id = ls.nextCycleId++
        var node = entry
        for (position in 0 until length) {
            ls.cycleId[node] = id
            ls.cyclePos[node] = position
            ls.cycleLen[node] = length
            node = ls.next[node]
        }
        ls.numCycles++
        ls.nodesInCycles += length
    }

    private fun rebuild(state: LocalSearchState, ls: CircuitLsState) {
        ls.numCycles = 0
        ls.nodesInCycles = 0
        ls.numSelfLoops = 0
        ls.numOob = 0
        ls.numIncluded = 0
        ls.numPointToExcluded = 0
        ls.nextCycleId = 1
        for (i in 0 until n) {
            val s = state.assignment.intValue(succ[i])
            ls.raw[i] = s
            ls.cycleId[i] = -1
            ls.cycleLen[i] = 0
            if (isOob(s)) ls.numOob++ else if (s == i.toLong()) ls.numSelfLoops++
            if (!subcircuit) {
                ls.next[i] = if (isArc(i, s)) s.toInt() else -1
                continue
            }
            ls.inIncludedCount[i] = 0
            ls.included[i] = isArc(i, s)
            if (ls.included[i]) ls.numIncluded++
        }
        if (subcircuit) {
            for (i in 0 until n) {
                if (!ls.included[i]) {
                    ls.next[i] = -1
                    continue
                }
                val target = ls.raw[i].toInt()
                ls.inIncludedCount[target]++
                if (ls.included[target]) {
                    ls.next[i] = target
                } else {
                    ls.next[i] = -1
                    if (ls.raw[target] == target.toLong()) ls.numPointToExcluded++
                }
            }
        }
        forEachCycle(ls, { ls.next[it] }) { entry, length -> labelCycle(ls, entry, length) }
    }

    // Visits each cycle of the graph of `nextAt` once, by the node its walk closed on and its length.
    private inline fun forEachCycle(
        ls: CircuitLsState,
        nextAt: (Int) -> Int,
        onCycle: (entry: Int, length: Int) -> Unit,
    ) {
        val baseEpoch = advanceEpochBase(ls)
        val stamp = ls.stamp
        val enterStep = ls.enterStep
        for (start in 0 until n) {
            if (stamp[start] > baseEpoch) continue
            val curEpoch = ++ls.stampEpoch
            var cur = start
            var step = 0
            while (cur >= 0 && stamp[cur] <= baseEpoch) {
                stamp[cur] = curEpoch
                enterStep[cur] = step++
                cur = nextAt(cur)
            }
            if (cur >= 0 && stamp[cur] == curEpoch) onCycle(cur, step - enterStep[cur])
        }
    }

    private fun advanceEpochBase(ls: CircuitLsState): Int {
        if (ls.stampEpoch > Int.MAX_VALUE - n - 2) {
            ls.stamp.fill(0)
            ls.stampEpoch = 0
        }
        return ls.stampEpoch
    }

    // Zero-allocation O(n) fallback for subcircuit probes that flip the inclusion status of a node with incoming arcs.
    private fun scanSubcircuitWithPosOverride(ls: CircuitLsState, pos: Int, newVal: Long): Int =
        scanSubcircuit(ls) { i -> if (i == pos) newVal else ls.raw[i] }

    // Zero-allocation O(n) fallback when a circuit aliases one variable across multiple positions.
    private fun scanWithVarOverride(state: LocalSearchState, ls: CircuitLsState, intVar: Int, newVal: Long): Int =
        if (!subcircuit) {
            scanCircuit(ls) { i -> if (succ[i] == intVar) newVal else state.assignment.intValue(succ[i]) }
        } else {
            scanSubcircuit(ls) { i -> if (succ[i] == intVar) newVal else state.assignment.intValue(succ[i]) }
        }

    private inline fun scanCircuit(ls: CircuitLsState, rawAt: (Int) -> Long): Int {
        var numSelfLoops = 0
        var numOob = 0
        for (i in 0 until n) {
            val s = rawAt(i)
            if (isOob(s)) numOob++ else if (s == i.toLong()) numSelfLoops++
        }
        return scanCycles(ls, n, numSelfLoops, numOob) { cur ->
            val s = rawAt(cur)
            if (isArc(cur, s)) s.toInt() else -1
        }
    }

    private inline fun scanSubcircuit(ls: CircuitLsState, rawAt: (Int) -> Long): Int {
        var numOob = 0
        var numIncluded = 0
        for (i in 0 until n) {
            val s = rawAt(i)
            if (isOob(s)) numOob++ else if (s != i.toLong()) numIncluded++
        }
        if (numIncluded == 0) return numOob
        var numPointToExcluded = 0
        for (i in 0 until n) {
            val s = rawAt(i)
            if (isArc(i, s) && rawAt(s.toInt()) == s) numPointToExcluded++
        }
        return scanCycles(ls, numIncluded, numPointToExcluded, numOob) { cur ->
            val s = rawAt(cur)
            if (isArc(cur, s) && isArc(s.toInt(), rawAt(s.toInt()))) s.toInt() else -1
        }
    }

    private inline fun scanCycles(ls: CircuitLsState, nodes: Int, stray: Int, oob: Int, nextAt: (Int) -> Int): Int {
        var cycles = 0
        var covered = 0
        forEachCycle(ls, nextAt) { _, length ->
            cycles++
            covered += length
        }
        return cost(cycles, covered, nodes, stray, oob)
    }
}
