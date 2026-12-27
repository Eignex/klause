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

    private fun currentCost(ls: CircuitLsState): Int = if (!subcircuit) {
        abs(ls.numCycles - 1) + (n - ls.nodesInCycles) + ls.numSelfLoops + ls.numOob
    } else if (ls.numIncluded == 0) {
        ls.numOob
    } else {
        abs(ls.numCycles - 1) + (ls.numIncluded - ls.nodesInCycles) + ls.numPointToExcluded + ls.numOob
    }

    private fun deltaCircuitCost(ls: CircuitLsState, pos: Int, oldVal: Long, newVal: Long): Int {
        val oldOob = oldVal < 0L || oldVal >= n
        val newOob = newVal < 0L || newVal >= n
        val oldSelf = oldVal == pos.toLong()
        val newSelf = newVal == pos.toLong()
        val newNext = if (newOob || newSelf) -1 else newVal.toInt()
        val numOob = ls.numOob + (if (newOob) 1 else 0) - (if (oldOob) 1 else 0)
        val numSelfLoops = ls.numSelfLoops + (if (newSelf) 1 else 0) - (if (oldSelf) 1 else 0)
        val (dCycles, dNodes) = simulateEdgeDelta(ls, pos, newNext)
        return abs(ls.numCycles + dCycles - 1) + (n - (ls.nodesInCycles + dNodes)) + numSelfLoops + numOob
    }

    private fun applyCircuitEdge(state: LocalSearchState, ls: CircuitLsState, pos: Int, oldVal: Long, newVal: Long) {
        val oldOob = oldVal < 0L || oldVal >= n
        val newOob = newVal < 0L || newVal >= n
        val oldSelf = oldVal == pos.toLong()
        val newSelf = newVal == pos.toLong()
        ls.raw[pos] = newVal
        ls.numOob += (if (newOob) 1 else 0) - (if (oldOob) 1 else 0)
        ls.numSelfLoops += (if (newSelf) 1 else 0) - (if (oldSelf) 1 else 0)
        val newNext = if (newOob || newSelf) -1 else newVal.toInt()
        applySingleEdge(state, ls, pos, newNext)
    }

    private fun deltaSubcircuitCost(ls: CircuitLsState, pos: Int, oldVal: Long, newVal: Long): Int {
        val oldOob = oldVal < 0L || oldVal >= n
        val newOob = newVal < 0L || newVal >= n
        val oldSelf = oldVal == pos.toLong()
        val newSelf = newVal == pos.toLong()
        val oldInc = !oldOob && !oldSelf
        val newInc = !newOob && !newSelf
        if ((oldInc != newInc || oldSelf != newSelf) && ls.inIncludedCount[pos] > 0) {
            return scanSubcircuitWithPosOverride(ls, pos, newVal)
        }
        val numOob = ls.numOob + (if (newOob) 1 else 0) - (if (oldOob) 1 else 0)
        val numIncluded = ls.numIncluded + (if (newInc) 1 else 0) - (if (oldInc) 1 else 0)
        if (numIncluded == 0) return numOob
        val oldTarget = if (oldInc) oldVal.toInt() else -1
        val newTarget = if (newInc) newVal.toInt() else -1
        val oldPointsExcl = oldTarget >= 0 && !ls.included[oldTarget] && ls.raw[oldTarget] == oldTarget.toLong()
        val newPointsExcl = newTarget >= 0 && !ls.included[newTarget] && ls.raw[newTarget] == newTarget.toLong()
        val numPointToExcluded = ls.numPointToExcluded + (if (newPointsExcl) 1 else 0) - (if (oldPointsExcl) 1 else 0)
        val newNext = if (newTarget >= 0 && ls.included[newTarget]) newTarget else -1
        val (dCycles, dNodes) = simulateEdgeDelta(ls, pos, newNext)
        return abs(ls.numCycles + dCycles - 1) + (numIncluded - (ls.nodesInCycles + dNodes)) +
            numPointToExcluded + numOob
    }

    private fun applySubcircuitEdge(state: LocalSearchState, ls: CircuitLsState, pos: Int, oldVal: Long, newVal: Long) {
        val oldOob = oldVal < 0L || oldVal >= n
        val newOob = newVal < 0L || newVal >= n
        val oldSelf = oldVal == pos.toLong()
        val newSelf = newVal == pos.toLong()
        val oldInc = !oldOob && !oldSelf
        val newInc = !newOob && !newSelf
        if ((oldInc != newInc || oldSelf != newSelf) && ls.inIncludedCount[pos] > 0) {
            rebuild(state, ls)
            return
        }
        val oldTarget = if (oldInc) oldVal.toInt() else -1
        val newTarget = if (newInc) newVal.toInt() else -1
        if (oldTarget >= 0) {
            ls.inIncludedCount[oldTarget]--
            if (!ls.included[oldTarget] && ls.raw[oldTarget] == oldTarget.toLong()) ls.numPointToExcluded--
        }
        ls.raw[pos] = newVal
        ls.included[pos] = newInc
        ls.numOob += (if (newOob) 1 else 0) - (if (oldOob) 1 else 0)
        ls.numIncluded += (if (newInc) 1 else 0) - (if (oldInc) 1 else 0)
        if (newTarget >= 0) {
            ls.inIncludedCount[newTarget]++
            if (!ls.included[newTarget] && ls.raw[newTarget] == newTarget.toLong()) ls.numPointToExcluded++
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
                val cid = ls.nextCycleId++
                var w = pos
                var p = 0
                repeat(steps) {
                    ls.cycleId[w] = cid
                    ls.cyclePos[w] = p++
                    ls.cycleLen[w] = steps
                    w = ls.next[w]
                }
                ls.numCycles++
                ls.nodesInCycles += steps
            }
        }
    }

    private fun rebuild(state: LocalSearchState, ls: CircuitLsState) {
        ls.numCycles = 0
        ls.nodesInCycles = 0
        ls.numSelfLoops = 0
        ls.numOob = 0
        ls.numIncluded = 0
        ls.numPointToExcluded = 0
        ls.nextCycleId = 1
        if (!subcircuit) {
            for (i in 0 until n) {
                val s = state.assignment.intValue(succ[i])
                ls.raw[i] = s
                ls.cycleId[i] = -1
                ls.cycleLen[i] = 0
                if (s < 0L || s >= n) {
                    ls.next[i] = -1
                    ls.numOob++
                } else if (s == i.toLong()) {
                    ls.next[i] = -1
                    ls.numSelfLoops++
                } else {
                    ls.next[i] = s.toInt()
                }
            }
        } else {
            for (i in 0 until n) {
                val s = state.assignment.intValue(succ[i])
                ls.raw[i] = s
                ls.cycleId[i] = -1
                ls.cycleLen[i] = 0
                ls.inIncludedCount[i] = 0
                if (s < 0L || s >= n) {
                    ls.included[i] = false
                    ls.numOob++
                } else if (s != i.toLong()) {
                    ls.included[i] = true
                    ls.numIncluded++
                } else {
                    ls.included[i] = false
                }
            }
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
        decomposeCycles(ls)
    }

    private fun decomposeCycles(ls: CircuitLsState) {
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
                cur = ls.next[cur]
            }
            if (cur >= 0 && stamp[cur] == curEpoch) {
                val len = step - enterStep[cur]
                val cid = ls.nextCycleId++
                var u = cur
                var p = 0
                repeat(len) {
                    ls.cycleId[u] = cid
                    ls.cyclePos[u] = p++
                    ls.cycleLen[u] = len
                    u = ls.next[u]
                }
                ls.numCycles++
                ls.nodesInCycles += len
            }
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
            if (s < 0L || s >= n) numOob++ else if (s == i.toLong()) numSelfLoops++
        }
        val (numCycles, nodesInCycles) = countCycles(ls) { cur ->
            val s = rawAt(cur)
            if (s in 0L until n.toLong() && s != cur.toLong()) s.toInt() else -1
        }
        return abs(numCycles - 1) + (n - nodesInCycles) + numSelfLoops + numOob
    }

    private inline fun scanSubcircuit(ls: CircuitLsState, rawAt: (Int) -> Long): Int {
        var numOob = 0
        var numIncluded = 0
        for (i in 0 until n) {
            val s = rawAt(i)
            if (s < 0L || s >= n) numOob++ else if (s != i.toLong()) numIncluded++
        }
        if (numIncluded == 0) return numOob
        var numPointToExcluded = 0
        for (i in 0 until n) {
            val s = rawAt(i)
            if (s !in 0L until n.toLong() || s == i.toLong()) continue
            val t = s.toInt()
            if (rawAt(t) == t.toLong()) numPointToExcluded++
        }
        val (numCycles, nodesInCycles) = countCycles(ls) { cur ->
            val s = rawAt(cur)
            if (s !in 0L until n.toLong() || s == cur.toLong()) {
                -1
            } else {
                val t = s.toInt()
                val st = rawAt(t)
                if (st in 0L until n.toLong() && st != t.toLong()) t else -1
            }
        }
        return abs(numCycles - 1) + (numIncluded - nodesInCycles) + numPointToExcluded + numOob
    }

    private inline fun countCycles(ls: CircuitLsState, nextAt: (Int) -> Int): Long {
        val baseEpoch = advanceEpochBase(ls)
        val stamp = ls.stamp
        val enterStep = ls.enterStep
        var numCycles = 0
        var nodesInCycles = 0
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
            if (cur >= 0 && stamp[cur] == curEpoch) {
                numCycles++
                nodesInCycles += step - enterStep[cur]
            }
        }
        return (numCycles.toLong() shl 32) or (nodesInCycles.toLong() and 0xFFFF_FFFFL)
    }
}
