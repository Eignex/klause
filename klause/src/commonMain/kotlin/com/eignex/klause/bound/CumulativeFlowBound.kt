package com.eignex.klause.bound

import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.relaxation.SchedulingView
import com.eignex.klause.lp.relaxation.schedulingViews
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.subExact

// The preemptive relaxation of a cumulative: each task places work `Eᵢ = durᵢ·resᵢ` in `[estᵢ, lstᵢ + durᵢ)` at
// rate at most `resᵢ` under `capacity`, feasible iff a max flow saturates
// `source ─Eᵢ→ task i ─resᵢ·|J|→ interval J ─capacity·|J|→ sink` (Horn, "Some simple scheduling algorithms",
// Naval Research Logistics Quarterly 1974, https://doi.org/10.1002/nav.3800210113). Every real schedule induces a
// feasible flow, so a deficit prunes the node. It balances all windows at once and its time nodes are start-bound
// breakpoints, so it is horizon-independent. Work uses declared minimum demands and capacity its maximum, so the
// nogood cites only live start bounds.
internal class CumulativeFlowBound(
    problem: Problem,
    private val views: List<SchedulingView> = schedulingViews(problem).filter { it.starts.size >= 2 },
) : SchedulingFeasibilityBound {

    val applicable: Boolean get() = views.isNotEmpty()

    override fun check(
        session: PropagationSession,
        cancellation: ExecutionControl,
        workBudget: Long,
    ): SchedulingCheckResult {
        val meter = BoundWorkMeter(cancellation, workBudget)
        var completed = true
        for (view in views) {
            val infeasible = try {
                deficit(view, session, meter) > 0L
            } catch (_: CheckedLongOverflowException) {
                false
            }
            if (meter.stopped) {
                completed = false
                break
            }
            if (infeasible) {
                return SchedulingCheckResult(
                    infeasible = true,
                    completed = true,
                    workSpent = meter.spent,
                    explanation = { windowClause(view, session) },
                )
            }
        }
        return SchedulingCheckResult(infeasible = false, completed = completed, workSpent = meter.spent)
    }

    // `Σ Eᵢ − maxflow`: positive means infeasible; 0 whenever stopped early so an incomplete flow never prunes.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun deficit(view: SchedulingView, session: PropagationSession, meter: BoundWorkMeter): Long {
        val n = view.starts.size
        val est = LongArray(n)
        val deadline = LongArray(n)
        var totalWork = 0L
        val active = BooleanArray(n)
        for (i in 0 until n) {
            if (!meter.charge(1L)) return 0L
            val dom = session.intDomain(view.starts[i])
            est[i] = dom.min
            deadline[i] = addExact(dom.max, view.durations[i])
            if (view.durations[i] > 0 && view.resources[i] > 0) {
                active[i] = true
                totalWork = addExact(totalWork, mulExact(view.durations[i], view.resources[i]))
            }
        }
        if (totalWork == 0L) return 0L

        val bps = breakpoints(est, deadline, active)
        if (bps.size < 2) return 0L
        val intervals = bps.size - 1
        if (!meter.charge(bps.size.toLong())) return 0L

        val taskStart = IntArray(n)
        val taskEnd = IntArray(n)
        val degrees = edgeDegrees(bps, est, deadline, active, taskStart, taskEnd, meter) ?: return 0L
        var totalEdges = 0L
        for (d in degrees) totalEdges = saturatedAdd(totalEdges, d.toLong())
        if (totalEdges > Int.MAX_VALUE.toLong() || !meter.canAfford(totalEdges)) return 0L

        val source = 0
        val sink = n + intervals + 1
        val flow = MaxFlow(degrees, totalEdges.toInt())
        val cap = view.capacity
        for (i in 0 until n) {
            if (!active[i]) continue
            if (!meter.charge(1L)) return 0L
            flow.addEdge(source, 1 + i, mulExact(view.durations[i], view.resources[i]))
        }
        val intervalLen = LongArray(intervals)
        for (k in 0 until intervals) {
            if (!meter.charge(1L)) return 0L
            val len = subExact(bps[k + 1], bps[k])
            intervalLen[k] = len
            flow.addEdge(n + 1 + k, sink, mulExact(cap, len))
        }
        for (i in 0 until n) {
            if (!active[i]) continue
            val start = taskStart[i]
            val end = taskEnd[i]
            if (!meter.charge((end - start).toLong())) return 0L
            val resource = view.resources[i]
            for (k in start until end) {
                flow.addEdge(1 + i, n + 1 + k, mulExact(resource, intervalLen[k]))
            }
        }
        val flowed = flow.solve(source, sink, meter)
        if (meter.stopped) return 0L
        return subExact(totalWork, flowed)
    }

    // Each active task covers a contiguous run of intervals. Count interval degrees by a prefix sum
    // of starts and ends, including the reverse edge at the other end of every connection.
    private fun edgeDegrees(
        bps: LongArray,
        est: LongArray,
        deadline: LongArray,
        active: BooleanArray,
        taskStart: IntArray,
        taskEnd: IntArray,
        meter: BoundWorkMeter,
    ): IntArray? {
        val firstInterval = active.size + 1
        val sink = firstInterval + bps.lastIndex
        val degrees = IntArray(sink + 1)
        for (i in active.indices) {
            if (!active[i]) continue
            if (!meter.charge(1L)) return null
            val start = bps.binarySearchLong(est[i])
            val end = bps.binarySearchLong(deadline[i])
            taskStart[i] = start
            taskEnd[i] = end
            degrees[0]++
            degrees[i + 1] = 1 + end - start
            degrees[firstInterval + start]++
            degrees[firstInterval + end]--
        }
        var covering = 0
        for (node in firstInterval until sink) {
            if (!meter.charge(1L)) return null
            covering += degrees[node]
            degrees[node] = covering + 1
        }
        degrees[sink] = bps.lastIndex
        return degrees
    }

    private fun breakpoints(est: LongArray, deadline: LongArray, active: BooleanArray): LongArray {
        val set = LongHashSet()
        for (i in est.indices) {
            if (!active[i]) continue
            set.add(est[i])
            set.add(deadline[i])
        }
        val arr = set.toLongArray()
        arr.sort()
        return arr
    }

    private fun windowClause(view: SchedulingView, session: PropagationSession): IntArray {
        val lits = IntArrayList()
        for (i in view.starts.indices) {
            if (view.durations[i] <= 0 || view.resources[i] <= 0) continue
            val dom = session.intDomain(view.starts[i])
            lits.add(session.boundGeLit(view.starts[i], dom.min, positive = false))
            lits.add(session.boundLeLit(view.starts[i], dom.max, positive = false))
        }
        return lits.toIntArray()
    }
}

// Dinic (1970) max flow.
private class MaxFlow(degrees: IntArray, edgeCount: Int) {
    private val numNodes = degrees.size
    private val to = IntArrayList(edgeCount)
    private val cap = LongArrayList(edgeCount)
    private val head = Array(numNodes) { IntArrayList(degrees[it]) }
    private val level = IntArray(numNodes)
    private val iter = IntArray(numNodes)
    private val nodes = IntArray(numNodes)
    private val stackEdge = IntArray(numNodes)
    private val stackFlow = LongArray(numNodes)

    fun addEdge(u: Int, v: Int, c: Long) {
        head[u].add(to.size)
        to.add(v)
        cap.add(c)
        head[v].add(to.size)
        to.add(u)
        cap.add(0L) // edges come in pairs, so e xor 1 is the partner
    }

    fun solve(s: Int, t: Int, meter: BoundWorkMeter): Long {
        var total = 0L
        while (true) {
            val reachable = bfs(s, t, meter)
            if (reachable <= 0) break
            for (i in iter.indices) iter[i] = 0
            while (!meter.stopped) {
                val f = augment(s, t, meter)
                if (f == 0L) break
                total = addExact(total, f)
            }
            if (meter.stopped) break
        }
        return total
    }

    // Returns 1 if `t` is reachable, 0 if not, or -1 if stopped by work budget or cancellation.
    private fun bfs(s: Int, t: Int, meter: BoundWorkMeter): Int {
        for (i in level.indices) level[i] = -1
        level[s] = 0
        nodes[0] = s
        var size = 1
        var qi = 0
        while (qi < size) {
            val u = nodes[qi++]
            val edges = head[u]
            if (!meter.charge(edges.size.toLong().coerceAtLeast(1L))) return -1
            for (j in 0 until edges.size) {
                val e = edges[j]
                if (cap[e] > 0L && level[to[e]] < 0) {
                    level[to[e]] = level[u] + 1
                    nodes[size++] = to[e]
                }
            }
        }
        return if (level[t] >= 0) 1 else 0
    }

    // Iterative blocking-flow augmentation so long level paths stay off the call stack.
    private fun augment(s: Int, t: Int, meter: BoundWorkMeter): Long {
        var top = 0
        nodes[0] = s
        stackFlow[0] = Long.MAX_VALUE
        var inspected = 0L
        while (top >= 0) {
            val u = nodes[top]
            if (u == t) {
                return if (inspected > 0L && !meter.charge(inspected)) 0L else pushPath(top)
            }
            val edges = head[u]
            var advanced = false
            while (iter[u] < edges.size) {
                val e = edges[iter[u]]
                val v = to[e]
                inspected++
                if ((inspected and 0xFFL) == 0L) {
                    if (!meter.charge(inspected)) return 0L
                    inspected = 0L
                }
                if (cap[e] > 0L && level[v] == level[u] + 1) {
                    top++
                    nodes[top] = v
                    stackEdge[top] = e
                    stackFlow[top] = minOf(stackFlow[top - 1], cap[e])
                    advanced = true
                    break
                }
                iter[u]++
            }
            if (!advanced) {
                level[u] = -1
                top--
                if (top >= 0) iter[nodes[top]]++
            }
        }
        if (inspected > 0L) meter.charge(inspected)
        return 0L
    }

    private fun pushPath(top: Int): Long {
        val pushed = stackFlow[top]
        for (i in 1..top) {
            val e = stackEdge[i]
            cap[e] -= pushed
            cap[e xor 1] += pushed
        }
        return pushed
    }
}
