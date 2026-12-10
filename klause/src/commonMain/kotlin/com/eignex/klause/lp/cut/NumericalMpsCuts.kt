package com.eignex.klause.lp.cut

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongHashSet
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.round
import kotlin.math.sqrt

internal class NumericalMpsCutSource(val model: LinearSourceProblem, columns: IntArray, val fullMir: Boolean = true) {
    val columns = columns.copyOf()
}

// A directed enclosure is used on the premises before rounding the integral activity. The only LP
// deduction made from the emitted row is a numerical objective bound in the receiving search.
private data class Enclosure(val lower: Double, val upper: Double) {
    operator fun plus(other: Enclosure): Enclosure = when {
        lower == 0.0 && upper == 0.0 -> other
        other.lower == 0.0 && other.upper == 0.0 -> this
        lower.isFinite() && lower == upper && other.lower == other.upper && lower == -other.lower -> ZERO
        else -> Enclosure((lower + other.lower).nextDown(), (upper + other.upper).nextUp())
    }

    fun scaled(value: Double): Enclosure {
        if (value == 1.0) return this
        if (value == 0.0) return ZERO
        val a = lower * value
        val b = upper * value
        return Enclosure(minOf(a, b).nextDown(), maxOf(a, b).nextUp())
    }

    fun dividedBy(value: Double): Enclosure = when {
        this == ZERO || value == 1.0 -> this
        lower == upper && abs(lower) == value -> point(lower / value)
        else -> Enclosure((lower / value).nextDown(), (upper / value).nextUp())
    }

    fun maximumOver(low: Double, high: Double): Double {
        val atLower = if (lower < 0.0) (lower * low).nextUp() else 0.0
        val atUpper = if (upper > 0.0) (upper * high).nextUp() else 0.0
        return maxOf(atLower, atUpper)
    }

    companion object {
        val ZERO = Enclosure(0.0, 0.0)
        fun point(value: Double) = Enclosure(value, value)
    }
}

internal class NumericalMpsCuts(private val source: NumericalMpsCutSource) {
    private class Side(
        val id: Int,
        val columns: IntArray,
        val coefficients: DoubleArray,
        val rhs: Double,
        val hasInteger: Boolean,
    ) {
        fun at(point: DoubleArray): Double = columns.indices.sumOf { coefficients[it] * point[columns[it]] }
    }

    private class Column(val integral: Boolean, val lower: Double, val upper: Double)
    private class Prepared(val columns: List<Column>, val sides: List<Side>, val objective: DoubleArray) {
        val objectiveNorm = sqrt(objective.sumOf { it * it })
    }
    private class Coordinates(
        val point: DoubleArray,
        val first: IntArray,
        val second: IntArray,
        val signs: IntArray,
    )
    private class WeightedSide(val side: Side, val weight: Double)
    private enum class ContinuousShift { KEEP_RESIDUALS, NEAREST_BOUND, PROJECT_RESIDUALS, NEAREST_MIR }

    internal class Selected(
        val sources: IntArray,
        val weights: DoubleArray,
        val columns: IntArray,
        val coefficients: DoubleArray,
        val rhs: Double,
        val score: Double,
        val usesMir: Boolean,
    ) {
        fun scopedRow(id: Long, global: Boolean): LpScopedRow = scopedSourceRow(id, columns, coefficients, rhs, global)
    }

    private class FlowLink(val indicator: Int, val openCapacity: Double, val closedAllowance: Double)
    private class FlowArc(val flow: Int, val indicator: Int, val coefficient: Double, val cap: Double, val allowance: Double)
    private class FlowCover(val columns: IntArray, val coefficients: DoubleArray, val rhs: Double, val score: Double)
    private class DemandRow(val production: IntArray, val incoming: Int, val outgoing: Int, val demand: Double)
    private class DemandArc(val flow: Int, val indicator: Int, val earlierDemand: Double)

    private var prepared: Prepared? = null
    private var acceptedModel: ExactLpModel? = null

    class SourceNode(val model: ExactLpModel, val lower: DoubleArray, val upper: DoubleArray)

    fun sourceNode(session: PropagationSession?, stop: ExecutionControl): SourceNode? {
        val input = prepared ?: prepare(stop) ?: return null
        val base = acceptedModel ?: acceptedModel(input, stop)?.also { acceptedModel = it } ?: return null
        val lower = DoubleArray(base.n)
        val upper = DoubleArray(base.n)
        val columns = List(base.numVars) { j ->
            stop.charge(1L)
            if (stop()) return null
            val original = base.column(j)
            if (j >= base.n) return@List original
            val bound = input.columns[j]
            val reference = source.columns[j]
            val scoped = if (bound.integral && reference != UNMAPPED_TERM && Term.isInt(reference)) {
                session?.intDomain(Term.intVar(reference))
            } else null
            val low = if (bound.integral) ceil(bound.lower) else bound.lower
            val high = if (bound.integral) floor(bound.upper) else bound.upper
            lower[j] = maxOf(low, scoped?.let { outwardLong(it.min, lower = true) } ?: Double.NEGATIVE_INFINITY)
            upper[j] = minOf(high, scoped?.let { outwardLong(it.max, lower = false) } ?: Double.POSITIVE_INFINITY)
            if (lower[j] > upper[j]) return null
            original.copy(bounds = ExactLpBounds(side(lower[j]), side(upper[j])))
        }
        return SourceNode(base.withBoundColumns(columns), lower, upper)
    }

    // Pricing the original objective avoids the split objective column and nominal-only working rows.
    // Discarding an unsupported source row can only relax the source set.
    private fun acceptedModel(input: Prepared, stop: ExecutionControl): ExactLpModel? {
        val objective = source.model.objective ?: return null
        val sign = if (objective.sense == ObjectiveSense.MAXIMIZE) -1.0 else 1.0
        val constant = sign * objective.constant.toDouble()
        val count = input.columns.size
        if (!constant.isFinite() || input.objective.any { !it.isFinite() }) return null
        if (objective.termValues.map { it.column }.distinct().size != objective.termValues.size) return null
        val matrix = List(count) { ArrayList<ExactLpEntry>() }
        val rhs = ArrayList<ExactLpNumber>(input.sides.size)
        val slacks = ArrayList<ExactLpColumn>(input.sides.size)
        val zero = ExactLpNumber.of(0L)
        var index = 0
        while (index < input.sides.size) {
            val row = input.sides[index++]
            val opposite = input.sides.getOrNull(index)?.takeIf { it.id / 2 == row.id / 2 }
            stop.charge(1L + row.columns.size)
            if (stop()) return null
            if (row.columns.toSet().size != row.columns.size) return null
            for (k in row.columns.indices) {
                val value = row.coefficients[k]
                if (value != 0.0) matrix[row.columns[k]].add(ExactLpEntry(rhs.size, ExactLpNumber.ofIeee(value)))
            }
            rhs.add(ExactLpNumber.ofIeee(row.rhs))
            val width = if (opposite == null) null else {
                index++
                (row.rhs + opposite.rhs).nextUp().takeIf { it >= 0.0 }?.let(::side)
            }
            slacks.add(ExactLpColumn(ExactLpBounds(ExactLpSide(zero), width), integral = false))
        }
        val variables = List(count) { ExactLpColumn(ExactLpBounds(), integral = input.columns[it].integral) }
        val costs = input.objective.map(ExactLpNumber::ofIeee) + List(rhs.size) { zero }
        return ExactLpModel(matrix, rhs, variables + slacks, List(rhs.size) { ExactLpRow() },
            ExactLpObjective(costs, externalConstant = ExactLpNumber.ofIeee(constant)))
    }

    private fun side(value: Double): ExactLpSide? = if (value.isFinite()) {
        ExactLpSide(ExactLpNumber.ofIeee(value))
    } else null

    private fun outwardLong(value: Long, lower: Boolean): Double {
        val projected = value.toDouble()
        return when {
            value in -(1L shl 53)..(1L shl 53) -> projected
            lower -> projected.nextDown()
            else -> projected.nextUp()
        }
    }

    // Both mirrored columns can be reduced by their minimum. Every row and the objective keep the
    // same value, and one part reaches zero. The source endpoints bound the remaining part.
    fun representativeUpper(relaxation: LpRelaxation, model: ExactLpModel, stop: ExecutionControl): DoubleArray? {
        val input = prepared ?: prepare(stop) ?: return null
        val realCount = 1 + (relaxation.colRealId.maxOrNull() ?: -1)
        val positive = IntArray(realCount) { -1 }
        val negative = IntArray(realCount) { -1 }
        for (index in relaxation.colRealId.indices) {
            stop.charge(1L)
            if (stop()) return null
            val real = relaxation.colRealId[index]
            if (real >= 0) (if (relaxation.colRealSign[index] > 0) positive else negative)[real] = index
        }
        val upper = DoubleArray(model.n) { Double.POSITIVE_INFINITY }
        for (index in source.columns.indices) {
            stop.charge(1L)
            if (stop()) return null
            val reference = source.columns[index]
            if (!Term.isReal(reference)) continue
            val real = Term.realVar(reference)
            if (real !in positive.indices) continue
            val plus = positive[real]
            val minus = negative[real]
            val band = input.columns[index]
            if (plus < 0 || minus < 0 || !(band.upper.isFinite() || band.lower.isFinite()) ||
                !mirrorPair(model, plus, minus, stop)
            ) continue
            if (band.upper.isFinite()) upper[plus] = maxOf(0.0, band.upper)
            if (band.lower.isFinite()) upper[minus] = maxOf(0.0, -band.lower)
        }
        return upper.takeIf { !stop() && it.any(Double::isFinite) }
    }

    private fun mirrorPair(model: ExactLpModel, plus: Int, minus: Int, stop: ExecutionControl): Boolean {
        val left = model.column(plus)
        val right = model.column(minus)
        if (!left.origin.value.isZero || !right.origin.value.isZero || left.bounds.lower?.number?.value?.isZero != true ||
            right.bounds.lower?.number?.value?.isZero != true ||
            model.objective.cost(plus).value != model.objective.cost(minus).value.negated()
        ) return false
        val first = model.columnEntries(plus)
        val second = model.columnEntries(minus)
        stop.charge(first.size.toLong() + second.size)
        return !stop() && first.size == second.size && first.indices.all {
            first[it].row == second[it].row && first[it].number.value == second[it].number.value.negated()
        }
    }

    @Suppress("ReturnCount")
    private fun prepare(stop: ExecutionControl): Prepared? {
        val model = source.model
        val policy = requireNotNull(model.semantics.effective.feasibilityTolerance)
        val slack = Enclosure.point(policy.absolute.toDouble().nextUp())
        val scale = model.toleranceRowScale(stop) ?: return null
        val columns = model.variableValues.map {
            stop.charge(1L)
            if (stop()) return null
            Column(it.integer,
                it.lower?.let { value -> (value.toDouble().nextDown() - slack.upper).nextDown() }
                    ?: Double.NEGATIVE_INFINITY,
                it.upper?.let { value -> (value.toDouble().nextUp() + slack.upper).nextUp() }
                    ?: Double.POSITIVE_INFINITY)
        }
        val objective = DoubleArray(columns.size)
        model.objective?.let { sourceObjective ->
            val sign = if (sourceObjective.sense == ObjectiveSense.MAXIMIZE) -1.0 else 1.0
            for (term in sourceObjective.termValues) {
                stop.charge(1L)
                if (stop()) return null
                objective[term.column] += sign * term.coefficient.toDouble()
            }
        }
        val sides = ArrayList<Side>()
        for ((index, row) in model.rowValues.withIndex()) {
            stop.charge(1L + row.termValues.size)
            if (stop()) return null
            if (row.indicator != null || row.termValues.isEmpty()) continue
            val widened = slack.scaled(pow2(-scale.exponent(index))).upper
            fun addSide(bound: SemanticRational?, sign: Double, side: Int) {
                val rhs = bound?.let { ((sign * it.toDouble()).nextUp() + widened).nextUp() } ?: return
                if (!rhs.isFinite()) return
                val indices = IntArray(row.termValues.size) { row.termValues[it].column }
                val coefficients = DoubleArray(indices.size) { sign * row.termValues[it].coefficient.toDouble() }
                if (coefficients.any { !it.isFinite() }) return
                sides.add(Side(index * 2 + side, indices, coefficients, rhs, indices.any { columns[it].integral }))
            }
            addSide(row.upper, 1.0, 0)
            addSide(row.lower, -1.0, 1)
        }
        return Prepared(columns, sides, objective).also { prepared = it }
    }

    @Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod")
    fun select(
        relaxation: LpRelaxation,
        primal: DoubleArray,
        stop: ExecutionControl,
        observe: (String, Long) -> Unit,
    ): Selected? {
        val input = prepared ?: prepare(stop) ?: return null
        val modelColumns = source.columns
        val positions = IntArray(modelColumns.size) { -1 }
        val secondPositions = IntArray(modelColumns.size) { -1 }
        val originalReals = IntArray(relaxation.colRealId.filter { it >= 0 }.maxOrNull()?.plus(1) ?: 0) { -1 }
        for (index in modelColumns.indices) {
            val reference = modelColumns[index]
            if (reference == UNMAPPED_TERM) continue
            if (Term.isInt(reference)) {
                positions[index] = relaxation.intColOf.getOrNull(Term.intVar(reference)) ?: -1
            } else {
                val real = Term.realVar(reference)
                if (real in originalReals.indices) originalReals[real] = index
            }
        }
        for (col in relaxation.colRealId.indices) {
            val real = relaxation.colRealId[col]
            if (real < 0) continue
            val index = originalReals[real]
            if (index < 0) continue
            if (positions[index] < 0) positions[index] = col else secondPositions[index] = col
        }
        val point = DoubleArray(positions.size) { index ->
            val col = positions[index]
            if (col < 0) Double.NaN else {
                val second = secondPositions[index]
                primal[col] * relaxation.colRealSign[col] +
                    if (second < 0) 0.0 else primal[second] * relaxation.colRealSign[second]
            }
        }
        return select(input, Coordinates(point, positions, secondPositions, relaxation.colRealSign), 1,
            stop, observe).firstOrNull()
    }

    fun selectInSourceCoordinates(
        primal: DoubleArray,
        lower: DoubleArray,
        upper: DoubleArray,
        stop: ExecutionControl,
        observe: (String, Long) -> Unit,
    ): List<Selected> {
        val input = prepared ?: prepare(stop) ?: return emptyList()
        val scoped = Prepared(input.columns.mapIndexed { index, column ->
            Column(column.integral, lower[index], upper[index])
        }, input.sides, input.objective)
        val size = primal.size
        return select(scoped, Coordinates(primal, IntArray(size) { it }, IntArray(size) { -1 }, IntArray(size) { 1 }),
            SOURCE_BATCH, stop, observe)
    }

    @Suppress("NestedBlockDepth")
    fun selectSourceFlowCovers(
        point: DoubleArray,
        lower: DoubleArray,
        upper: DoubleArray,
        nextId: Long,
        stop: ExecutionControl,
    ): List<LpScopedRow> {
        val input = prepared ?: prepare(stop) ?: return emptyList()
        val links = flowLinks(input, lower, upper, stop) ?: return emptyList()
        val proposals = ArrayList<FlowCover>()
        for (row in input.sides) {
            stop.charge(1L + row.columns.size)
            if (stop()) break
            val arcs = ArrayList<FlowArc>()
            var capacity = row.rhs
            for (i in row.columns.indices) {
                val flow = row.columns[i]
                val a = row.coefficients[i]
                if (!(a > 0.0) || input.columns[flow].integral || !lower[flow].isFinite()) {
                    capacity = Double.NaN
                    break
                }
                capacity = (capacity - (a * lower[flow]).nextDown()).nextUp()
                val link = links[flow] ?: continue
                val cap = (a * link.openCapacity).nextUp()
                val allowance = (a * link.closedAllowance).nextUp()
                if (cap.isFinite() && allowance.isFinite()) arcs.add(FlowArc(flow, link.indicator, a, cap, allowance))
            }
            if (!(capacity >= 0.0) || !capacity.isFinite() || arcs.size < 2) continue
            val orders = listOf(
                arcs.sortedByDescending { point[it.indicator] },
                arcs.sortedBy { it.cap },
                arcs.sortedBy { it.cap * point[it.indicator] + it.allowance -
                    it.coefficient * (point[it.flow] - lower[it.flow]) },
            ).distinct()
            var best: FlowCover? = null
            for (ranked in orders) for (first in ranked.indices) {
                if (stop()) break
                val cover = greedyCover(ranked, first, capacity, stop) ?: continue
                val candidate = flowCover(cover, lower, point, capacity, stop) ?: continue
                if (candidate.score > (best?.score ?: 0.0)) best = candidate
            }
            if (best != null) proposals.add(best)
        }
        return rootRows(proposals, nextId)
    }

    private fun flowLinks(input: Prepared, lower: DoubleArray, upper: DoubleArray, stop: ExecutionControl): Array<FlowLink?>? {
        val links = arrayOfNulls<FlowLink>(input.columns.size)
        for (row in input.sides) {
            stop.charge(1L)
            if (stop()) return null
            if (row.columns.size != 2 || row.coefficients[0] * row.coefficients[1] >= 0.0) continue
            val positive = if (row.coefficients[0] > 0.0) 0 else 1
            val flow = row.columns[positive]
            val indicator = row.columns[1 - positive]
            if (input.columns[flow].integral || !input.columns[indicator].integral || !lower[flow].isFinite() ||
                lower[indicator] < 0.0 || upper[indicator] > 1.0
            ) continue
            val pivot = row.coefficients[positive]
            val cap = (-row.coefficients[1 - positive] / pivot).nextUp()
            val offset = ((row.rhs / pivot).nextUp() - lower[flow]).nextUp()
            if (!cap.isFinite() || !offset.isFinite()) continue
            val link = FlowLink(indicator, cap, maxOf(0.0, offset))
            val previous = links[flow]
            if (previous == null || cap + link.closedAllowance < previous.openCapacity + previous.closedAllowance) {
                links[flow] = link
            }
        }
        return links
    }

    fun selectSourceDemandCovers(
        point: DoubleArray,
        lower: DoubleArray,
        upper: DoubleArray,
        nextId: Long,
        stop: ExecutionControl,
        observe: (String, Long) -> Unit = { _, _ -> },
    ): List<LpScopedRow> {
        val input = prepared ?: prepare(stop) ?: return emptyList()
        val links = flowLinks(input, lower, upper, stop) ?: return emptyList()
        val periods = ArrayList<DemandRow>()
        for (side in input.sides) {
            stop.charge(1L + side.columns.size)
            if (stop()) return emptyList()
            val period = demandRow(input, side, links) ?: continue
            periods.add(period)
        }
        val next = periods.filter { it.incoming >= 0 }.groupBy { it.incoming }
        val proposals = ArrayList<FlowCover>()
        var prefixes = 0L
        observe("MATCHED_PERIODS", periods.size.toLong())
        for (begin in periods) {
            if (stop()) break
            if (begin.incoming >= 0) continue
            val seen = HashSet<DemandRow>()
            val arcs = ArrayList<DemandArc>()
            var period: DemandRow? = begin
            var demand = 0.0
            var required = 0.0
            while (period != null && seen.add(period) && !stop()) {
                stop.charge(1L + period.production.size)
                demand = (demand + period.demand).nextDown()
                for (j in period.production) {
                    val link = requireNotNull(links[j])
                    arcs.add(DemandArc(j, link.indicator, required))
                    demand = (demand - (lower[j] + link.closedAllowance).nextUp()).nextDown()
                }
                val carryLower = if (period.outgoing < 0) 0.0 else lower[period.outgoing]
                val prefix = (demand + carryLower).nextDown()
                if (prefix.isFinite()) required = maxOf(required, prefix)
                if (required > 0.0) {
                    prefixes++
                    demandCover(arcs, required, point, lower, stop)?.let(proposals::add)
                }
                period = next[period.outgoing]?.singleOrNull()
            }
        }
        observe("CHECKED_PREFIXES", prefixes)
        observe("SEPARATING_PREFIXES", proposals.size.toLong())
        return rootRows(proposals, nextId)
    }

    private fun demandRow(input: Prepared, side: Side, links: Array<FlowLink?>): DemandRow? {
        val production = IntArrayList()
        var incoming = -1
        var outgoing = -1
        for (i in side.columns.indices) {
            val column = side.columns[i]
            val a = side.coefficients[i]
            if (input.columns[column].integral || abs(a) != 1.0) return null
            when {
                links[column] != null && a < 0.0 -> production.add(column)
                links[column] != null -> return null
                a < 0.0 && incoming < 0 -> incoming = column
                a > 0.0 && outgoing < 0 -> outgoing = column
                else -> return null
            }
        }
        if (production.size == 0) return null
        return DemandRow(production.toIntArray(), incoming, outgoing, (-side.rhs).nextDown())
    }

    // At the first active omitted setup, earlier included production covers the preceding prefix.
    // Its residual-demand coefficient covers the difference. With no such setup, the whole prefix is required.
    private fun demandCover(
        arcs: List<DemandArc>, required: Double, point: DoubleArray, lower: DoubleArray, stop: ExecutionControl,
    ): FlowCover? {
        val terms = LinkedHashMap<Int, Double>()
        var rhs = -required
        for (arc in arcs) {
            stop.charge(1L)
            if (stop()) return null
            val residual = (required - arc.earlierDemand).nextUp()
            val flow = point[arc.flow] - lower[arc.flow]
            if (flow <= residual * point[arc.indicator]) {
                terms[arc.flow] = (terms[arc.flow] ?: 0.0) - 1.0
                rhs = (rhs - lower[arc.flow]).nextUp()
            } else {
                terms[arc.indicator] = ((terms[arc.indicator] ?: 0.0) - residual).nextDown()
            }
        }
        return rootCover(terms, rhs, point)
    }

    private fun rootRows(proposals: List<FlowCover>, nextId: Long): List<LpScopedRow> =
        proposals.sortedByDescending { it.score }.take(SOURCE_BATCH).mapIndexed { i, cut ->
            scopedSourceRow(nextId + i, cut.columns, cut.coefficients, cut.rhs, global = true)
        }

    private fun greedyCover(ranked: List<FlowArc>, first: Int, capacity: Double, stop: ExecutionControl): List<FlowArc>? {
        val cover = ArrayList<FlowArc>()
        var sum = 0.0
        for (i in ranked.indices) {
            stop.charge(1L)
            if (stop()) return null
            val arc = ranked[if (i == 0) first else if (i <= first) i - 1 else i]
            cover.add(arc)
            sum = (sum + arc.cap).nextDown()
            if (sum > capacity) return cover
        }
        return null
    }

    // With w(i) = max(0, a(i)·(y(i)−lo(i))−allowance(i)), 0 ≤ w(i) ≤ cap(i)·x(i).
    // Apply the usual flow cover to w and substitute its affine lower bound.
    private fun flowCover(
        cover: List<FlowArc>,
        lower: DoubleArray,
        point: DoubleArray,
        capacity: Double,
        stop: ExecutionControl,
    ): FlowCover? {
        val terms = LinkedHashMap<Int, Double>()
        var rhs = capacity
        for (arc in cover) {
            stop.charge(cover.size.toLong())
            if (stop()) return null
            var other = 0.0
            for (member in cover) if (member !== arc) other = (other + member.cap).nextUp()
            val lifting = maxOf(0.0, (capacity - other).nextDown())
            terms[arc.flow] = arc.coefficient
            if (lifting > 0.0) {
                terms[arc.indicator] = ((terms[arc.indicator] ?: 0.0) - lifting).nextDown()
            }
            rhs = (rhs + (arc.coefficient * lower[arc.flow]).nextUp()).nextUp()
            rhs = (rhs + arc.allowance).nextUp()
            rhs = (rhs - lifting).nextUp()
        }
        return rootCover(terms, rhs, point)
    }

    private fun rootCover(terms: Map<Int, Double>, rhs: Double, point: DoubleArray): FlowCover? {
        val efficacy = (terms.entries.sumOf { (j, a) -> a * point[j] } - rhs) / sqrt(terms.values.sumOf { it * it })
        if (!rhs.isFinite() || !efficacy.isFinite() || efficacy < CutPool.MIN_EFFICACY) return null
        val ordered = terms.entries.sortedBy { it.key }
        return FlowCover(ordered.map { it.key }.toIntArray(), ordered.map { it.value }.toDoubleArray(), rhs, efficacy)
    }

    @Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod")
    private fun select(
        input: Prepared,
        coordinates: Coordinates,
        maximum: Int,
        stop: ExecutionControl,
        observe: (String, Long) -> Unit,
    ): List<Selected> {
        val proposals = ArrayList<Selected>()
        var singleAttempts = 0L
        var pairAttempts = 0L
        var projectionAttempts = 0L
        var separating = 0L
        var mirSeparating = 0L
        fun measuredCosine(left: Selected, right: Selected): Double {
            if (source.fullMir) stop.charge(left.columns.size.toLong() + right.columns.size)
            return cosine(left, right)
        }
        fun finish(outcome: String): List<Selected> {
            observe("SINGLE_ATTEMPTS", singleAttempts)
            observe("PAIR_ATTEMPTS", pairAttempts)
            observe("SINGLE_RESIDUAL_ATTEMPTS", projectionAttempts)
            observe("SEPARATING", separating)
            observe("MIR_SEPARATING", mirSeparating)
            observe(outcome, 1L)
            proposals.sortWith(ORDER)
            return selectNonparallelCuts(proposals, maximum, 0.96, cosine = ::measuredCosine)
        }
        fun offer(candidate: Selected) {
            if (source.fullMir && stop()) return
            if (maximum == 1) {
                val best = proposals.firstOrNull()
                if (best == null) proposals.add(candidate)
                else if (ORDER.compare(candidate, best) < 0) proposals[0] = candidate
                return
            }
            val parallel = if (source.fullMir) proposals.indexOfFirst {
                it.sources.contentEquals(candidate.sources) && measuredCosine(it, candidate) > 0.995
            } else -1
            if (parallel >= 0) {
                if (ORDER.compare(candidate, proposals[parallel]) < 0) proposals[parallel] = candidate
                return
            }
            if (proposals.size < SHORTLIST) {
                proposals.add(candidate)
                return
            }
            val worst = proposals.indices.maxWithOrNull(compareBy(ORDER) { proposals[it] }) ?: return
            if (ORDER.compare(candidate, proposals[worst]) < 0) proposals[worst] = candidate
        }
        fun consider(first: WeightedSide, second: WeightedSide?, cancelColumn: Int) {
            if (second == null) singleAttempts++ else pairAttempts++
            fun proposal(shift: ContinuousShift, retained: Int = -1) {
                val candidate = round(input, first, second, cancelColumn, shift, retained,
                    coordinates, stop) ?: return
                separating++
                if (shift == ContinuousShift.NEAREST_MIR) mirSeparating++
                offer(candidate)
            }
            proposal(ContinuousShift.KEEP_RESIDUALS)
            proposal(ContinuousShift.NEAREST_BOUND)
            if (maximum > 1 && source.fullMir) proposal(ContinuousShift.NEAREST_MIR)
            if (second == null) return
            val retained = IntHashSet()
            for (side in listOf(first.side, second.side)) {
                for (column in side.columns) {
                    val band = input.columns[column]
                    if (column == cancelColumn || band.integral || !band.lower.isFinite() ||
                        !band.upper.isFinite() || !retained.add(column)
                    ) continue
                    if (stop()) return
                    projectionAttempts++
                    proposal(ContinuousShift.PROJECT_RESIDUALS, column)
                }
            }
        }
        // Prefer near-active rows in the incidence lists. A loose original side can still separate
        // after combination and rounding, so it remains eligible under the scan budget.
        val usable = ArrayList<Pair<Side, Double>>()
        for (row in input.sides) {
            stop.charge(1L + row.columns.size)
            if (stop()) return finish("SCAN_LIMIT")
            val activity = row.at(coordinates.point)
            if (!activity.isFinite()) continue
            val size = maxOf(1.0, abs(row.rhs), abs(activity))
            usable.add(row to ((row.rhs - activity) / size))
            if (row.hasInteger) consider(WeightedSide(row, 1.0), null, -1)
        }
        usable.sortBy { (_, slack) -> slack }
        val positive = Array(input.columns.size) { IntArrayList() }
        val negative = Array(input.columns.size) { IntArrayList() }
        for ((index, scored) in usable.withIndex()) {
            val row = scored.first
            for (k in row.columns.indices) {
                stop.charge(1L)
                if (stop()) return finish("SCAN_LIMIT")
                val column = row.columns[k]
                if (!input.columns[column].integral) {
                    (if (row.coefficients[k] > 0.0) positive[column] else negative[column]).add(index)
                }
            }
        }
        val tried = LongHashSet()
        for (column in positive.indices) {
            for (i in 0 until positive[column].size) for (j in 0 until negative[column].size) {
                stop.charge(1L)
                if (stop()) return finish("SCAN_LIMIT")
                val a = usable[positive[column][i]].first
                val b = usable[negative[column][j]].first
                if (a.id / 2 == b.id / 2 || !(a.hasInteger || b.hasInteger)) continue
                val key = (a.id.toLong() shl 32) or b.id.toLong()
                if (!tried.add(key)) continue
                if (a.columns.count { it == column } != 1 || b.columns.count { it == column } != 1) continue
                val left = -b.coefficients[b.columns.indexOf(column)]
                val right = a.coefficients[a.columns.indexOf(column)]
                if (!(left > 0.0 && right > 0.0)) continue
                // The two products have identical binary64 operands in opposite order and sign.
                consider(WeightedSide(a, left), WeightedSide(b, right), column)
            }
        }
        return finish(if (proposals.isEmpty()) "NO_SEPARATING_CUT" else "CANDIDATE")
    }

    @Suppress("ReturnCount", "LongMethod", "LongParameterList")
    private fun round(
        input: Prepared,
        first: WeightedSide,
        second: WeightedSide?,
        cancelColumn: Int,
        shift: ContinuousShift,
        retained: Int,
        coordinates: Coordinates,
        stop: ExecutionControl,
    ): Selected? {
        val point = coordinates.point
        stop.charge(1L + first.side.columns.size + (second?.side?.columns?.size ?: 0))
        if (stop()) return null
        val terms = LinkedHashMap<Int, Enclosure>()
        fun add(row: Side, w: Double) {
            for (k in row.columns.indices) {
                val column = row.columns[k]
                if (column == cancelColumn) continue
                val value = Enclosure.point(row.coefficients[k]).scaled(w)
                terms[column] = (terms[column] ?: Enclosure.ZERO) + value
            }
        }
        add(first.side, first.weight)
        if (second != null) add(second.side, second.weight)
        val integerMagnitudes = terms.asSequence().filter { (column, _) -> input.columns[column].integral }
            .map { (_, value) -> abs(value.lower / 2.0 + value.upper / 2.0) }
            .filter { it > 0.0 && it.isFinite() }.toList()
        val largest = integerMagnitudes.maxOrNull() ?: return null
        val unit = integerMagnitudes.filter { it >= largest * UNIT_SCALE_FLOOR }.minOrNull() ?: return null
        val firstRhs = Enclosure.point(first.side.rhs).scaled(first.weight)
        val combinedRhs = if (second == null) firstRhs else
            firstRhs + Enclosure.point(second.side.rhs).scaled(second.weight)
        var rhs = combinedRhs.dividedBy(unit).upper
        if (shift == ContinuousShift.NEAREST_MIR) {
            val rounded = mixedRound(input, terms, unit, rhs, point) ?: return null
            return score(input, first, second, rounded.first, rounded.second, coordinates, usesMir = true)
        }
        val coefficients = LinkedHashMap<Int, Double>()
        val residual = ArrayList<Triple<Int, Double, Double>>()
        for ((index, combined) in terms) {
            val column = input.columns[index]
            val coeff = combined.dividedBy(unit)
            if (coeff == Enclosure.ZERO) continue
            if (column.integral) {
                val integer = round(coeff.lower / 2.0 + coeff.upper / 2.0)
                if (!integer.isFinite() || abs(integer) >= EXACT_INTEGER_LIMIT) return null
                if (coeff.lower != integer || coeff.upper != integer) {
                    val correction = Enclosure((integer - coeff.upper).nextDown(), (integer - coeff.lower).nextUp())
                    rhs = (rhs + correction.maximumOver(column.lower, column.upper)).nextUp()
                }
                if (integer != 0.0) coefficients[index] = integer
            } else {
                val negative = coeff.lower / 2.0 + coeff.upper / 2.0 <= 0.0
                val useLower = when {
                    !column.lower.isFinite() -> false
                    !column.upper.isFinite() -> true
                    shift == ContinuousShift.KEEP_RESIDUALS -> negative
                    shift == ContinuousShift.PROJECT_RESIDUALS -> if (index == retained) negative else !negative
                    else -> abs(point[index] - column.lower) <= abs(point[index] - column.upper)
                }
                val side = if (useLower) column.lower else column.upper
                if (!side.isFinite()) return null
                rhs = (rhs - coeff.scaled(side).lower).nextUp()
                // The shifted coordinate is nonnegative at a lower side and nonpositive at an upper side.
                val slope = if (useLower) minOf(0.0, coeff.lower) else maxOf(0.0, coeff.upper)
                if (slope != 0.0) residual.add(Triple(index, slope, side))
            }
        }
        if (coefficients.isEmpty() || !rhs.isFinite() || abs(rhs) >= EXACT_INTEGER_LIMIT) return null
        val integerRhs = floor(rhs)
        val delta = (integerRhs + 1.0 - rhs).nextDown()
        if (!(delta > 1e-8 && delta < 1.0 - 1e-8)) return null
        rhs = integerRhs
        for ((index, slope, side) in residual) {
            // With s >= 0, q integral and q - s <= k + f imply q - s/(1-f) <= k.
            val grown = if (slope < 0.0) (slope / delta).nextDown() else (slope / delta).nextUp()
            coefficients[index] = grown
            rhs = (rhs + (grown * side).nextUp()).nextUp()
        }
        return score(input, first, second, coefficients, rhs, coordinates)
    }

    private class Shifted(val column: Int, val lower: Boolean, val anchor: Double, val coefficient: Double)

    // MIR on nonnegative steps from the chosen sides. The integer rounding function is monotone in
    // its input coefficient, so each coefficient's lower enclosure yields a valid weakened cut.
    @Suppress("ReturnCount")
    private fun mixedRound(
        input: Prepared,
        terms: Map<Int, Enclosure>,
        unit: Double,
        rightHandSide: Double,
        point: DoubleArray,
    ): Pair<Map<Int, Double>, Double>? {
        var rhs = rightHandSide
        val shifted = ArrayList<Shifted>(terms.size)
        for ((index, raw) in terms) {
            val coefficient = raw.dividedBy(unit)
            if (coefficient == Enclosure.ZERO) continue
            val column = input.columns[index]
            val low = column.lower
            val high = column.upper
            val useLower = low.isFinite() && (!high.isFinite() || abs(point[index] - low) <= abs(high - point[index]))
            val side = if (useLower) low else high
            if (!side.isFinite()) return null
            rhs = (rhs - coefficient.scaled(side).lower).nextUp()
            if (low != high) shifted.add(Shifted(index, useLower, side, if (useLower) coefficient.lower else -coefficient.upper))
        }
        if (!rhs.isFinite() || abs(rhs) >= EXACT_INTEGER_LIMIT || shifted.none { input.columns[it.column].integral }) {
            return null
        }
        val integerRhs = floor(rhs)
        val fraction = (rhs - integerRhs).nextUp()
        if (!(fraction > 1e-8 && fraction < 1.0 - 1e-8)) return null
        val step = 1.0 - fraction
        rhs = integerRhs
        val rounded = LinkedHashMap<Int, Double>()
        for (term in shifted) {
            val a = term.coefficient
            if (!a.isFinite() || abs(a) >= EXACT_INTEGER_LIMIT) return null
            val value = if (input.columns[term.column].integral) {
                mirInteger(a, fraction, step.nextUp())
            } else if (a < 0.0) {
                (a / step.nextDown()).nextDown()
            } else 0.0
            if (value == 0.0) continue
            val coefficient = if (term.lower) value else -value
            rounded[term.column] = coefficient
            rhs = (rhs + (coefficient * term.anchor).nextUp()).nextUp()
        }
        return rounded to rhs
    }

    // floor(a) + max(0, frac(a) - f)/(1 - f). A larger f weakens the fraction term.
    private fun mirInteger(a: Double, fraction: Double, upperStep: Double): Double {
        val integer = floor(a)
        val excess = ((a - integer).nextDown() - fraction).nextDown()
        if (excess <= 0.0) return integer
        return maxOf(integer, (integer + (excess / upperStep).nextDown()).nextDown())
    }

    private fun score(
        input: Prepared,
        first: WeightedSide,
        second: WeightedSide?,
        coefficients: Map<Int, Double>,
        rhs: Double,
        coordinates: Coordinates,
        usesMir: Boolean = false,
    ): Selected? {
        val activity = coefficients.entries.sumOf { (index, coefficient) -> coefficient * coordinates.point[index] }
        val norm = sqrt(coefficients.values.sumOf { it * it })
        val efficacy = (activity - rhs) / norm
        if (!rhs.isFinite() || !efficacy.isFinite() || efficacy < CutPool.MIN_EFFICACY) return null
        val alignment = -coefficients.entries.sumOf { (index, coefficient) -> coefficient * input.objective[index] } /
            (norm * input.objectiveNorm)
        val score = efficacy + (alignment.takeIf { it.isFinite() }?.coerceIn(0.0, 1.0) ?: 0.0)
        val mapped = LinkedHashMap<Int, Double>()
        for ((source, coefficient) in coefficients) {
            val first = coordinates.first[source]
            if (first < 0) return null
            mapped[first] = coefficient * coordinates.signs[first]
            val second = coordinates.second[source]
            if (second >= 0) mapped[second] = coefficient * coordinates.signs[second]
        }
        val ids = if (second == null) intArrayOf(first.side.id) else intArrayOf(first.side.id, second.side.id)
        val weights = if (second == null) doubleArrayOf(first.weight) else doubleArrayOf(first.weight, second.weight)
        val ordered = mapped.entries.sortedBy { it.key }
        return Selected(ids, weights, ordered.map { it.key }.toIntArray(), ordered.map { it.value }.toDoubleArray(),
            rhs, score, usesMir)
    }

    private fun cosine(left: Selected, right: Selected): Double {
        var a = 0
        var b = 0
        var dot = 0.0
        while (a < left.columns.size && b < right.columns.size) {
            val i = left.columns[a]
            val j = right.columns[b]
            if (i == j) dot += left.coefficients[a] * right.coefficients[b]
            if (i <= j) a++
            if (i >= j) b++
        }
        val leftSquared = left.coefficients.sumOf { it * it }
        val rightSquared = right.coefficients.sumOf { it * it }
        return dot / sqrt(leftSquared) / sqrt(rightSquared)
    }

    companion object {
        const val UNMAPPED_TERM = -1
        private const val EXACT_INTEGER_LIMIT = 4_503_599_627_370_496.0
        private const val UNIT_SCALE_FLOOR = 1e-10
        private const val SOURCE_BATCH = 6
        private const val SHORTLIST = 24
        private val ORDER = compareByDescending<Selected> { it.sources.size }.thenByDescending { it.score }
        private fun pow2(exponent: Int): Double = when {
            exponent > 1023 -> Double.POSITIVE_INFINITY
            exponent >= -1022 -> Double.fromBits((exponent + 1023L) shl 52)
            exponent >= -1074 -> Double.fromBits(1L shl (exponent + 1074))
            else -> Double.MIN_VALUE
        }
    }
}

private fun scopedSourceRow(
    id: Long,
    columns: IntArray,
    coefficients: DoubleArray,
    rhs: Double,
    global: Boolean,
): LpScopedRow {
    val terms = columns.indices.map { i -> columns[i] to ExactLpNumber.ofIeee(coefficients[i]) }
    val slack = ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false)
    return LpScopedRow(id, terms, ExactLpNumber.ofIeee(rhs), slack, ExactLpRow(global = global))
}
