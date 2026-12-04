package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class CoupledCapacityCycles private constructor(
    private val anchor: Sample,
    private val bridge: SourceInequality,
    private val objective: SourceCoordinate,
    private val flowGates: Map<Int, Set<Int>>,
    private val gateFlows: Map<Int, Set<Int>>,
    private val edges: List<Edge>,
    private val adjacency: Map<Int, List<Int>>,
    private val arithmetic: CapacityClosureArithmetic,
    private val control: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private data class End(val row: Int, val coefficient: BigFraction)
    private data class Edge(val flow: Int, val first: End, val second: End) {
        fun other(row: Int): Int = if (first.row == row) second.row else first.row
        fun coefficient(row: Int): BigFraction = if (first.row == row) first.coefficient else second.coefficient
    }

    private data class Move(val integers: Map<Int, Int>, val reals: Map<Int, BigFraction>, val objectiveDelta: BigFraction)
    private val center = requireNotNull(anchor.exactReals)

    fun tryMoves(screen: CapacityCyclePremiseScreen? = null, compose: Boolean = false,
        stillCurrent: () -> Boolean = { true }, accept: (Sample) -> Boolean) {
        val moves = mutableListOf<Move>()
        val visited = mutableSetOf<List<Int>>()
        val path = IntArray(4)
        val rows = IntArray(path.size)
        fun trace(root: Int, row: Int, depth: Int) {
            if (control() || !stillCurrent()) return
            for (edge in adjacency[row].orEmpty()) {
                control.charge(4L + depth)
                if ((0 until depth).any { path[it] == edge }) continue
                val next = edges[edge].other(row)
                path[depth] = edge
                if (next == root && depth == path.lastIndex) {
                    arithmetic.reserve(128L)
                    if (visited.add(path.sorted())) {
                        observe("CycleShapes", 1L)
                        addMoves(path, rows, moves)
                    }
                } else if (depth < path.lastIndex && next > root && (0..depth).none { rows[it] == next }) {
                    rows[depth + 1] = next
                    trace(root, next, depth + 1)
                }
            }
        }
        for (root in adjacency.keys) {
            rows[0] = root
            trace(root, root, 0)
        }
        var activeScreen = screen
        var accepted: Move? = null
        val deferred = if (compose && screen != null) {
            arithmetic.reserve(128L)
            mutableListOf<Move>()
        } else null
        for (individual in moves.sortedWith { a, b -> arithmetic.compare(a.objectiveDelta, b.objectiveDelta) }) {
            if (control() || !stillCurrent()) return
            val prior = deferred?.lastOrNull() ?: accepted
            val move = if (prior == null) individual else combine(prior, individual) ?: continue
            val rejected = try {
                activeScreen?.rejects(move.integers, move.reals, objective, move.objectiveDelta) == true
            } catch (_: CapacityClosureArithmeticUnavailable) {
                activeScreen = null
                observe("CycleScreenDeclined", 1L)
                if (!deferred.isNullOrEmpty()) break
                false
            }
            if (rejected) {
                observe("CycleScreenRejects", 1L)
                continue
            }
            if (deferred != null && activeScreen != null && prior != null) {
                arithmetic.reserve(32L)
                control.charge(1L)
                deferred += move
                observe("CycleCompositionsDeferred", 1L)
            } else if (checkMove(move, accept)) {
                if (!compose) return
                if (prior != null) observe("CycleCompositionsAccepted", 1L)
                accepted = move
            }
        }
        for (move in deferred.orEmpty().asReversed()) {
            if (control() || !stillCurrent()) return
            if (checkMove(move, accept)) {
                observe("CycleCompositionsAccepted", 1L)
                return
            }
        }
    }

    private fun checkMove(move: Move, accept: (Sample) -> Boolean): Boolean {
        arithmetic.reserve(512L + 112L * (anchor.numIntVars.toLong() + center.size))
        control.charge(1L + anchor.numIntVars + center.size)
        val integers = anchor.ints
        val real = center.toMutableList()
        for ((id, delta) in move.integers) integers[id] += delta.toLong()
        for ((id, delta) in move.reals) real[id] = arithmetic.add(real[id], delta)
        real[objective.id] = arithmetic.add(real[objective.id], move.objectiveDelta)
        val approx = DoubleArray(center.size) { arithmetic.rounded(real[it]) }
        if (control()) return false
        observe("CycleCandidatesChecked", 1L)
        return accept(anchor.copy(ints = integers, reals = approx, exactReals = real))
    }

    private fun combine(previous: Move, addition: Move): Move? {
        control.charge(1L + addition.integers.size)
        if (addition.integers.keys.any { it in previous.integers }) return null
        val entries = previous.integers.size.toLong() + addition.integers.size +
            previous.reals.size + addition.reals.size
        arithmetic.reserve(384L + 112L * entries)
        control.charge(entries)
        val reals = previous.reals.toMutableMap()
        for ((coordinate, delta) in addition.reals) {
            reals[coordinate] = arithmetic.add(reals[coordinate] ?: BigFraction.ZERO, delta)
        }
        observe("CycleCompositionsProposed", 1L)
        return Move(previous.integers + addition.integers, reals,
            arithmetic.add(previous.objectiveDelta, addition.objectiveDelta))
    }

    private fun addMoves(path: IntArray, rows: IntArray, moves: MutableList<Move>) {
        val first = edges[path[0]]
        arithmetic.reserve(384L)
        val forward = linkedMapOf(first.flow to BigFraction.ONE)
        var amount = BigFraction.ONE
        for (i in 1 until path.size) {
            val incoming = edges[path[i - 1]].coefficient(rows[i])
            val outgoing = edges[path[i]].coefficient(rows[i])
            amount = arithmetic.divide(arithmetic.negate(arithmetic.multiply(amount, incoming)), outgoing)
            forward[edges[path[i]].flow] = amount
        }
        val residual = arithmetic.add(first.coefficient(rows[0]),
            arithmetic.multiply(edges[path.last()].coefficient(rows[0]), amount))
        if (!residual.isZero) return
        observe("BalancedCycles", 1L)
        arithmetic.reserve(384L)
        addDonors(forward, moves)
        addDonors(forward.mapValues { arithmetic.negate(it.value) }, moves)
    }

    private fun addDonors(direction: Map<Int, BigFraction>, moves: MutableList<Move>) {
        arithmetic.reserve(512L)
        val opening = linkedSetOf<Int>()
        val donors = linkedMapOf<BigFraction, MutableSet<Int>>()
        for ((flow, step) in direction) {
            for (gate in flowGates[flow].orEmpty()) {
                control.charge(4L)
                val active = anchor.intValue(gate)
                if (step.signum() > 0) {
                    if (active == 0L && opening.add(gate)) arithmetic.reserve(64L)
                    continue
                }
                if (active != 1L || center[flow].signum() <= 0) continue
                val t = arithmetic.divide(center[flow], arithmetic.negate(step))
                if (gateFlows.getValue(gate).all { linked ->
                        arithmetic.add(center[linked],
                            arithmetic.multiply(direction[linked] ?: BigFraction.ZERO, t)).isZero
                    }
                ) {
                    arithmetic.reserve(128L)
                    donors.getOrPut(t, ::linkedSetOf).add(gate)
                }
            }
        }
        for ((amount, closed) in donors) {
            observe("CycleDonorAmounts", 1L)
            arithmetic.reserve(384L + 96L * (opening.size + closed.size + direction.size))
            val integers = linkedMapOf<Int, Int>()
            for (gate in opening) integers[gate] = 1
            for (gate in closed) integers[gate] = -1
            val real = direction.mapValues { arithmetic.multiply(it.value, amount) }
            var drift = BigFraction.ZERO
            for ((id, change) in integers) {
                val coefficient = bridge.coefficient(SourceCoordinate(SourceCoordinate.Kind.Integer, id)) ?: continue
                drift = arithmetic.add(drift, arithmetic.multiply(coefficient, BigFraction.ofLong(change.toLong())))
            }
            for ((id, change) in real) {
                val coefficient = bridge.coefficient(SourceCoordinate(SourceCoordinate.Kind.Real, id)) ?: continue
                drift = arithmetic.add(drift, arithmetic.multiply(coefficient, change))
            }
            val delta = arithmetic.divide(arithmetic.negate(drift), requireNotNull(bridge.coefficient(objective)))
            if (delta.signum() < 0) moves += Move(integers, real, delta)
        }
    }

    companion object {
        fun capture(source: SourceProofContext, anchor: Sample, arithmetic: CapacityClosureArithmetic,
            control: ExecutionControl, observe: (String, Long) -> Unit): CoupledCapacityCycles? {
            if (anchor.exactReals == null) return null
            val objective = source.objective.entries.singleOrNull()?.takeIf {
                it.key.kind == SourceCoordinate.Kind.Real && it.value.signum() > 0
            }?.key ?: return null
            arithmetic.reserve(1024L + 96L * source.premiseCount)
            val incidences = linkedMapOf<Int, MutableList<End>>()
            val flowGates = linkedMapOf<Int, MutableSet<Int>>()
            val gateFlows = linkedMapOf<Int, MutableSet<Int>>()
            var bridge: SourceInequality? = null
            var rowNumber = 0
            val captured = source.allPremises { name, premise ->
                if (control()) return@allPremises false
                control.charge(4L)
                val row = premise.inequality
                if (premise.guardCount != 0 || premise.integerPinCount != 0 || row.strict) return@allPremises true
                if (row.supportSize == 2 && row.rhs.isZero) {
                    var gate = -1
                    var flow = -1
                    row.forEachCoefficient { key, value ->
                        if (key.kind == SourceCoordinate.Kind.Integer && value.signum() < 0) gate = key.id
                        if (key.kind == SourceCoordinate.Kind.Real && value.signum() > 0) flow = key.id
                        true
                    }
                    if (gate >= 0 && flow >= 0) {
                        arithmetic.reserve(128L)
                        flowGates.getOrPut(flow, ::linkedSetOf).add(gate)
                        gateFlows.getOrPut(gate, ::linkedSetOf).add(flow)
                    }
                }
                if (!name.endsWith("/side/1") || row.supportSize < 2) return@allPremises true
                val paired = source.premise(name.dropLast(1) + "0") ?: return@allPremises true
                if (paired.guardCount != 0 || paired.integerPinCount != 0 ||
                    !capacityOpposite(paired.inequality, row, arithmetic, control)
                ) return@allPremises true
                val objectiveTerm = row.coefficient(objective)
                if (objectiveTerm != null) {
                    if (bridge != null) return@allPremises false
                    bridge = if (objectiveTerm.signum() < 0) row else paired.inequality
                } else if (row.forEachCoefficient { key, _ -> key.kind == SourceCoordinate.Kind.Real }) {
                    row.forEachCoefficient { key, coefficient ->
                        arithmetic.reserve(64L)
                        control.charge(4L)
                        incidences.getOrPut(key.id, ::mutableListOf).add(End(rowNumber, coefficient))
                        true
                    }
                    rowNumber++
                }
                true
            }
            if (!captured || control()) return null
            val edges = mutableListOf<Edge>()
            val adjacency = linkedMapOf<Int, MutableList<Int>>()
            for ((flow, sides) in incidences) {
                control.charge(4L)
                if (sides.size != 2) continue
                arithmetic.reserve(160L)
                for (side in sides) adjacency.getOrPut(side.row, ::mutableListOf).add(edges.size)
                edges += Edge(flow, sides[0], sides[1])
            }
            observe("CycleColumns", edges.size.toLong())
            return CoupledCapacityCycles(anchor, bridge ?: return null, objective,
                flowGates, gateFlows, edges, adjacency, arithmetic, control, observe)
        }
    }
}
