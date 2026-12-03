package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

private data class FlowIncidence(val row: Int, val sign: Int)
private data class FlowStep(val arc: Int, val to: Int, val direction: Int)
private data class ActivatedFlow(val integer: Int, val arc: Int, val multiplier: BigFraction)

private fun activationFlow(row: SourceInequality): ActivatedFlow? {
    if (row.supportSize != 2 || !row.rhs.isZero) return null
    val terms = row.coefficients.entries
    val real = terms.singleOrNull { it.key.kind == SourceCoordinate.Kind.Real } ?: return null
    val integer = terms.singleOrNull { it.key.kind == SourceCoordinate.Kind.Integer } ?: return null
    if (real.value <= BigFraction.ZERO || integer.value >= BigFraction.ZERO) return null
    return ActivatedFlow(integer.key.id, real.key.id, integer.value.negated() * real.value.reciprocal())
}

internal class LoadedRerouteAdmission private constructor(private val links: List<ActivatedFlow>) {
    fun admits(sample: Sample, control: ExecutionControl): Boolean {
        var active = false
        for (link in links) {
            if (control() || link.integer !in 0 until sample.numIntVars || link.arc !in 0 until sample.numRealVars) {
                return false
            }
            control.charge(6L)
            if (sample.exactIntValue(link.integer) != BIG_ONE) continue
            active = true
            val real = sample.exactReals?.get(link.arc)
            if (real?.isZero ?: (sample.approximateRealValue(link.arc) == 0.0)) return false
        }
        return active
    }

    companion object {
        fun capture(source: SourceProofContext, funding: SourceLpFunding,
            control: ExecutionControl): LoadedRerouteAdmission? {
            if (control() || !funding.reserveAllocation(256L + 112L * source.premiseCount)) return null
            control.charge(16L * source.premiseCount)
            val costs = JointCapacityPoseRank.activationCosts(source, control) ?: return null
            val objective = source.objective.keys.single()
            val links = source.premises.values.mapNotNull { premise ->
                if (control()) return null
                control.charge(8L)
                if (premise.guardCount != 0 || premise.integerPinCount != 0 || premise.inequality.strict) null
                else activationFlow(premise.inequality)?.takeIf { flow ->
                    flow.arc != objective.id && costs[flow.integer]?.let { it > BigFraction.ZERO } == true
                }
            }.groupBy(ActivatedFlow::integer).values.mapNotNull { it.singleOrNull() }
            if (links.isEmpty() || control()) return null
            return LoadedRerouteAdmission(links)
        }
    }
}

internal class LinearCapacityReroute private constructor(
    private val anchor: Sample,
    private val point: List<BigFraction>,
    private val objective: SourceInequality,
    private val objectiveColumn: SourceCoordinate,
    private val endpoints: Array<IntArray>,
    private val adjacency: Array<MutableList<FlowStep>>,
    private val lower: Array<BigFraction?>,
    private val upper: Array<BigFraction?>,
    private val closing: List<ActivatedFlow>,
    val supplyRows: Int,
) {
    var testedClosures = 0
        private set
    var foundPaths = 0
        private set

    fun propose(funding: SourceLpFunding, control: ExecutionControl, accept: (Sample, Int, Int) -> Boolean) {
        val originalReals = requireNotNull(anchor.exactReals)
        for (link in closing) {
            if (control()) break
            val arc = link.arc
            val amount = point[arc]
            if (amount <= BigFraction.ZERO || (lower[arc]?.let { it > BigFraction.ZERO } == true)) continue
            if (!funding.reserveAllocation(512L + 80L * (adjacency.size + point.size))) break
            testedClosures++
            val steps = reroute(arc, amount, point, control) ?: continue
            foundPaths++
            val reals = originalReals.toMutableList()
            val integers = anchor.ints
            integers[link.integer] = 0L
            reals[arc] = BigFraction.ZERO
            for (step in steps) {
                if (step.arc !in reals.indices) continue
                reals[step.arc] = reals[step.arc] + if (step.direction == 1) amount else amount.negated()
            }
            var total = objective.rhs
            val coefficient = checkNotNull(objective.coefficient(objectiveColumn))
            val evaluated = objective.forEachCoefficient { coordinate, cost ->
                if (control()) return@forEachCoefficient false
                if (coordinate != objectiveColumn) {
                    val value = when (coordinate.kind) {
                        SourceCoordinate.Kind.Real -> reals[coordinate.id]
                        SourceCoordinate.Kind.Integer -> BigFraction.ofLong(integers[coordinate.id])
                        SourceCoordinate.Kind.Boolean -> error("unexpected Boolean objective term")
                    }
                    control.charge(4L)
                    total -= cost * value
                }
                true
            }
            if (!evaluated) break
            val nextObjective = total * coefficient.reciprocal()
            if (nextObjective >= point[objectiveColumn.id]) continue
            reals[objectiveColumn.id] = nextObjective
            if (accept(anchor.copy(ints = integers, exactInts = null, exactReals = reals,
                    reals = DoubleArray(reals.size) { reals[it].toDouble() }), link.integer, steps.size)
            ) return
        }
    }

    private fun reroute(
        arc: Int,
        amount: BigFraction,
        point: List<BigFraction>,
        control: ExecutionControl,
    ): List<FlowStep>? {
        val start = endpoints[arc][0]
        val destination = endpoints[arc][1]
        val previous = IntArray(adjacency.size) { -1 }
        val stepTo = arrayOfNulls<FlowStep>(adjacency.size)
        val pending = ArrayDeque<Int>()
        previous[start] = start
        pending.addLast(start)
        while (pending.isNotEmpty() && previous[destination] == -1) {
            val current = pending.removeFirst()
            for (step in adjacency[current]) {
                if (control()) return null
                control.charge(8L)
                if (step.arc == arc || previous[step.to] != -1) continue
                val within = if (step.direction == 1)
                    upper[step.arc]?.let { point[step.arc] + amount <= it } ?: true
                else lower[step.arc]?.let { point[step.arc] - amount >= it } ?: true
                if (!within) continue
                previous[step.to] = current
                stepTo[step.to] = step
                pending.addLast(step.to)
            }
        }
        if (previous[destination] == -1) return null
        return buildList {
            var current = destination
            while (current != start) {
                add(checkNotNull(stepTo[current]))
                current = previous[current]
            }
        }
    }

    companion object {
        fun capture(
            source: SourceProofContext,
            sample: Sample,
            funding: SourceLpFunding,
            control: ExecutionControl,
            requireLoaded: Boolean = false,
        ): LinearCapacityReroute? {
            val reals = requireNotNull(sample.exactReals)
            if (sample.numBoolVars != 0 ||
                !funding.reserveAllocation(1024L + 320L * source.premiseCount + 352L * reals.size)
            ) return null
            val objectiveColumn = source.objective.keys.singleOrNull()?.takeIf {
                it.kind == SourceCoordinate.Kind.Real
            } ?: return null
            control.charge(16L * source.premiseCount)
            val costs = JointCapacityPoseRank.activationCosts(source, control) ?: return null
            val rows = source.premises.values.mapNotNull { premise ->
                if (control()) return null
                if (premise.guardCount == 0 && premise.integerPinCount == 0 && !premise.inequality.strict)
                    premise.inequality else null
            }
            val objective = rows.singleOrNull {
                it.coefficient(objectiveColumn)?.let { coefficient -> coefficient < BigFraction.ZERO } == true
            } ?: return null
            val lower = arrayOfNulls<BigFraction>(reals.size)
            val upper = arrayOfNulls<BigFraction>(reals.size)
            val activations = mutableListOf<ActivatedFlow>()
            val balances = linkedSetOf<SourceInequality>()
            val pairs = mutableSetOf<SourceInequality>()
            for (row in rows) {
                if (control()) return null
                val terms = row.coefficients
                control.charge(24L + 40L * terms.size)
                if (terms.size == 1) {
                    val (coordinate, coefficient) = terms.entries.single()
                    if (coordinate.kind == SourceCoordinate.Kind.Real) {
                        val bound = row.rhs * coefficient.reciprocal()
                        if (coefficient > BigFraction.ZERO) tightenUpper(upper, coordinate.id, bound)
                        else if (lower[coordinate.id]?.let { bound > it } != false) lower[coordinate.id] = bound
                    }
                }
                val activated = activationFlow(row)
                if (activated != null) {
                    val activation = BigFraction.of(sample.exactIntValue(activated.integer), BIG_ONE)
                    tightenUpper(upper, activated.arc, activated.multiplier * activation)
                    activations += activated
                }
                if (terms.size >= 2 && terms.all { (key, value) ->
                        key.kind == SourceCoordinate.Kind.Real && key != objectiveColumn &&
                            (value == BigFraction.ONE || value == BigFraction.MINUS_ONE)
                    }
                ) {
                    val reverse = SourceInequality(terms.mapValues { it.value.negated() }, row.rhs.negated())
                    if (pairs.add(row) && reverse in pairs) balances += reverse
                }
            }
            val realIncidence = Array(reals.size) { mutableListOf<FlowIncidence>() }
            for ((id, row) in balances.withIndex()) {
                if (control()) return null
                row.forEachCoefficient { coordinate, coefficient ->
                    control.charge(8L)
                    realIncidence[coordinate.id] += FlowIncidence(id, if (coefficient == BigFraction.ONE) 1 else -1)
                    true
                }
            }
            val supplies = rows.filter { row ->
                if (control()) return null
                control.charge(6L + 10L * row.supportSize)
                row.supportSize >= 2 && row.forEachCoefficient { coordinate, coefficient ->
                    coordinate.kind == SourceCoordinate.Kind.Real && coordinate != objectiveColumn &&
                        coefficient == BigFraction.ONE && realIncidence[coordinate.id].size == 1
                }
            }
            if (!funding.reserveAllocation(384L * supplies.size)) return null
            val point = reals.toMutableList()
            val reservoir = balances.size + supplies.size
            val nodes = if (supplies.isEmpty()) balances.size else reservoir + 1
            val incidence = Array(reals.size + supplies.size) { arc ->
                if (arc < reals.size) realIncidence[arc] else mutableListOf()
            }
            val capacityLower = lower.copyOf(incidence.size)
            for ((id, supply) in supplies.withIndex()) {
                val node = balances.size + id
                var slack = supply.rhs
                if (!supply.forEachCoefficient { coordinate, _ ->
                        if (control()) return@forEachCoefficient false
                        control.charge(8L)
                        slack -= reals[coordinate.id]
                        incidence[coordinate.id] += FlowIncidence(node, 1)
                        true
                    } || slack < BigFraction.ZERO
                ) return null
                val synthetic = reals.size + id
                incidence[synthetic] += FlowIncidence(node, 1)
                incidence[synthetic] += FlowIncidence(reservoir, -1)
                capacityLower[synthetic] = BigFraction.ZERO
                point += slack
            }
            val directions = orient(incidence, nodes, control) ?: return null
            val adjacency = Array(nodes) { mutableListOf<FlowStep>() }
            val endpoints = Array(incidence.size) { IntArray(0) }
            for ((arc, ends) in incidence.withIndex()) {
                if (arc == objectiveColumn.id && ends.isEmpty()) continue
                if (ends.size != 2 || control()) return null
                val tail = ends.singleOrNull { it.sign * directions[it.row] == -1 } ?: return null
                val head = ends.singleOrNull { it.sign * directions[it.row] == 1 } ?: return null
                adjacency[tail.row] += FlowStep(arc, head.row, 1)
                adjacency[head.row] += FlowStep(arc, tail.row, -1)
                endpoints[arc] = intArrayOf(tail.row, head.row)
            }
            val closing = activations.groupBy { it.integer }.values.mapNotNull { it.singleOrNull() }
                .filter { costs[it.integer]?.let { cost -> cost > BigFraction.ZERO } == true &&
                    sample.exactIntValue(it.integer) == BIG_ONE && endpoints[it.arc].isNotEmpty() }
                .sortedWith { first, second -> costs.getValue(second.integer).compareTo(costs.getValue(first.integer)) }
            if (closing.isEmpty() || (requireLoaded && closing.any { reals[it.arc].isZero })) return null
            return LinearCapacityReroute(sample, point, objective, objectiveColumn, endpoints, adjacency,
                capacityLower, upper.copyOf(incidence.size), closing, supplies.size)
        }

        private fun tightenUpper(bounds: Array<BigFraction?>, column: Int, value: BigFraction) {
            if (bounds[column]?.let { value < it } != false) bounds[column] = value
        }

        private fun orient(
            incidence: Array<MutableList<FlowIncidence>>,
            rows: Int,
            control: ExecutionControl,
        ): IntArray? {
            val links = Array(rows) { mutableListOf<FlowIncidence>() }
            for (ends in incidence) {
                if (ends.isEmpty()) continue
                if (ends.size != 2 || control()) return null
                val (first, second) = ends
                val sign = -first.sign * second.sign
                links[first.row] += FlowIncidence(second.row, sign)
                links[second.row] += FlowIncidence(first.row, sign)
            }
            val direction = IntArray(rows)
            val open = ArrayDeque<Int>()
            for (root in 0 until rows) {
                if (direction[root] != 0) continue
                direction[root] = 1
                open.addLast(root)
                while (open.isNotEmpty()) {
                    val row = open.removeFirst()
                    for (link in links[row]) {
                        if (control()) return null
                        control.charge(6L)
                        val expected = link.sign * direction[row]
                        if (direction[link.row] == -expected) return null
                        if (direction[link.row] == 0) {
                            direction[link.row] = expected
                            open.addLast(link.row)
                        }
                    }
                }
            }
            return direction
        }
    }
}
