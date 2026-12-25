package com.eignex.klause.lp.cut

import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutExpression
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.CutPremise
import com.eignex.klause.lp.engine.CutProofFact
import com.eignex.klause.lp.engine.CutProvenance
import com.eignex.klause.lp.engine.CutSource
import com.eignex.klause.lp.engine.CutSourceKind
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.CutSourceMap
import com.eignex.klause.util.SparseLongRow
import com.eignex.klause.util.sortedRowColumns
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

internal class SchedulingCompletionSeparator(
    private val resourceIds: IntArray,
    private val proofTerms: Int = CutMappingLimits().terms,
) : CutSeparator {
    override val family = CutFamily.SCHEDULING_COMPLETION

    override fun separate(ctx: CutContext): List<Cut> {
        val sources = ctx.relaxation.sourceMap ?: return emptyList()
        if (sources.model !== ctx.problem) return emptyList()
        val search = CompletionCutSearch(ctx, sources, proofTerms)
        val cuts = ArrayList<Cut>()
        try {
            for (id in resourceIds) {
                search.checkpoint()
                val factor = ctx.problem.factors[id] as Cumulative
                search.separate(id, factor)?.let(cuts::add)
            }
        } catch (_: CompletionSeparationStopped) {
            // Only completed rows enter the pool.
        } finally {
            search.flush()
        }
        return cuts
    }
}

private class CompletionCutSearch(
    private val ctx: CutContext,
    private val sources: CutSourceMap,
    private val proofTerms: Int,
) {
    private val declaredOnly = ctx.session.decisionLevel == 0
    private var pending = 0L
    private var remaining = ctx.tuning.separatorWorkLimit

    fun separate(id: Int, factor: Cumulative): Cut? {
        val maxProofTasks = maxProofTasks(factor)
        if (maxProofTasks < 2) return null
        val capacity = if (factor.capacityVar < 0) factor.capacity else endpoint(factor.capacityVar, upper = true)
        if (capacity == null || capacity <= 0L) return null
        val tasks = ArrayList<CompletionTask>()
        for (i in factor.starts.indices) {
            visit()
            task(factor, i, capacity)?.let(tasks::add)
        }
        if (tasks.size < 2) return null
        val sorted = argsortBy(tasks.size) { a, b ->
            visit()
            tasks[a].midpoint.compareTo(tasks[b].midpoint).takeUnless { it == 0 } ?: a.compareTo(b)
        }
        val ordered = Array(tasks.size) { tasks[sorted[it]] }
        val subset = violatedPrefix(ordered, capacity, maxProofTasks) ?: return null
        return toCut(id, factor, ordered, subset, capacity)
    }

    private fun task(factor: Cumulative, i: Int, capacity: Long): CompletionTask? {
        val presence = factor.presents.getOrElse(i) { Lit.NONE }
        if (presence != Lit.NONE && (declaredOnly || ctx.session.boolValue(Lit.variable(presence)) !=
                Lit.isPositive(presence))) return null
        val start = factor.starts[i]
        val release = endpoint(start, upper = false) ?: return null
        val startCol = sourceColumn(start) ?: return null
        val durationVar = factor.durationVars.getOrElse(i) { -1 }
        val duration = if (durationVar < 0) factor.durations[i] else endpoint(durationVar, upper = false) ?: return null
        val demandVar = factor.resourceVars.getOrElse(i) { -1 }
        val demand = if (demandVar < 0) factor.resources[i] else endpoint(demandVar, upper = false) ?: return null
        if (duration <= 0L || demand <= 0L || demand > capacity) return null
        val durationCol = if (durationVar < 0) null else sourceColumn(durationVar)
        // Use the last minimum-duration units when the actual end is in the LP, otherwise the first units.
        val offset = durationCol?.let { ctx.primal[it] - duration * 0.5 } ?: (duration * 0.5)
        return CompletionTask(i, release, duration, demand, startCol, durationCol, ctx.primal[startCol], offset)
    }

    private fun endpoint(variable: Int, upper: Boolean): Long? {
        val stated = ctx.problem.intBounds.schedulingEndpoint(variable, upper)
        if (!declaredOnly) {
            val domain = ctx.session.intDomain(variable)
            return if (upper) minOf(domain.max, stated ?: Long.MAX_VALUE)
            else maxOf(domain.min, stated ?: Long.MIN_VALUE)
        }
        return stated
    }

    private fun sourceColumn(variable: Int): Int? {
        val col = ctx.relaxation.intColOf[variable]
        val definition = sources.column(col) ?: return null
        if (col !in ctx.primal.indices || !ctx.primal[col].isFinite() || ctx.relaxation.model.colContinuous[col] ||
            definition.source.kind != CutSourceKind.INTEGER || definition.source.id != variable ||
            definition.scale != BigFraction.ONE || !definition.offset.isZero) return null
        return col
    }

    private fun maxProofTasks(factor: Cumulative): Int {
        // One task position, one coefficient and one bound fact account for five terms.
        var perTask = 5
        if (factor.durationVars.isNotEmpty()) perTask += 4
        if (factor.resourceVars.isNotEmpty()) perTask += 3
        if (factor.presents.isNotEmpty()) perTask++
        val headers = if (factor.capacityVar < 0) 2 else 5
        return (proofTerms - headers) / perTask
    }

    private fun violatedPrefix(tasks: Array<CompletionTask>, capacity: Long, maxProofTasks: Int): CompletionPrefix? {
        val releases = LongArray(tasks.size) { tasks[it].release }
        visit(tasks.size.toLong() * (Int.SIZE_BITS - tasks.size.countLeadingZeroBits()))
        releases.sort()
        var best: CompletionPrefix? = null
        var bestGap = ctx.tuning.schedulingCompletionMinGap
        for (r in releases.indices) {
            val release = releases[r]
            if (r > 0 && release == releases[r - 1]) continue
            var energy = 0.0
            var moment = 0.0
            var count = 0
            // At a minimizing subset of energy E, each included midpoint lies below r + E / C
            // and each excluded midpoint above it. Filtering by r therefore leaves a prefix.
            for (i in tasks.indices) {
                visit()
                val task = tasks[i]
                if (task.release < release) continue
                count++
                energy += task.energy
                moment += task.energy * ((task.startPoint - release.toDouble()) + task.midpointOffset)
                val gap = energy / (2.0 * capacity) - moment / energy
                if (count >= 2 && gap > bestGap) {
                    best = CompletionPrefix(release, i)
                    bestGap = gap
                }
                if (count >= maxProofTasks) break
            }
        }
        return best
    }

    private fun toCut(
        id: Int,
        factor: Cumulative,
        tasks: Array<CompletionTask>,
        prefix: CompletionPrefix,
        capacity: Long,
    ): Cut? {
        val weights = LinkedHashMap<Int, BigInt>()
        val facts = LinkedHashSet<CutProofFact>()
        val taskIds = IntArrayList()
        addBound(facts, factor.capacityVar, capacity, upper = true)
        var energy = BIG_ZERO
        var durationMoment = BIG_ZERO
        for (i in 0..prefix.last) {
            visit()
            val task = tasks[i]
            if (task.release < prefix.release) continue
            val weight = bigIntOf(task.duration) * bigIntOf(task.demand)
            val index = task.index
            taskIds.add(index)
            energy += weight
            weights[task.startCol] = (weights[task.startCol] ?: BIG_ZERO) + weight
            val moment = weight * bigIntOf(task.duration)
            val durationCol = task.durationCol
            if (durationCol == null) {
                durationMoment -= moment
            } else {
                weights[durationCol] = (weights[durationCol] ?: BIG_ZERO) + weight
                durationMoment += moment
            }
            addBound(facts, factor.starts[index], prefix.release)
            addBound(facts, factor.durationVars.getOrElse(index) { -1 }, task.duration)
            addBound(facts, factor.resourceVars.getOrElse(index) { -1 }, task.demand)
            val presence = factor.presents.getOrElse(index) { Lit.NONE }
            if (presence != Lit.NONE) {
                val premise = CutPremise.Literal(presence)
                facts.add(CutProofFact(premise, sources.isGlobal(premise)))
            }
        }
        // The resource moment is minimized by packing energy at capacity immediately after release.
        // Divide out the coefficient gcd before rounding the integer left side.
        val gcd = weights.values.fold(BIG_ZERO) { divisor, weight -> divisor.gcd(weight) }
        val cap = bigIntOf(capacity)
        val twiceCap = cap + cap
        val numerator = energy * (energy + twiceCap * bigIntOf(prefix.release)) + cap * durationMoment
        val rhs = BigFraction.of(numerator, twiceCap * gcd).ceilLongOrNull() ?: return null
        if (rhs == Long.MIN_VALUE) return null
        val columns = sortedRowColumns(weights)
        val coefficients = try {
            LongArray(columns.size) { (weights.getValue(columns[it]) / gcd).toLongExact() }
        } catch (_: ArithmeticException) {
            return null
        }
        val resource = CutPremise.SchedulingResource(id, taskIds.toIntArray().apply { sort() })
        facts.add(CutProofFact(resource, global = true))
        val proof = CutProvenance(sources.model, sources.epoch, facts.toList(), sources.assumptions,
            family = CutFamily.SCHEDULING_COMPLETION)
        checkpoint()
        return Cut(SparseLongRow.takeSorted(columns, coefficients), Relation.GE, rhs, proof.global, proof)
    }

    private fun addBound(facts: MutableSet<CutProofFact>, variable: Int, bound: Long, upper: Boolean = false) {
        if (variable < 0) return
        val expr = CutExpression(mapOf(CutSource(CutSourceKind.INTEGER, variable) to BigFraction.ONE))
        val premise = CutPremise.Bound(expr, upper, BigFraction.ofLong(bound))
        val declared = ctx.problem.intBounds.schedulingEndpoint(variable, upper)
        val global = declared != null && if (upper) declared <= bound else declared >= bound
        facts.add(CutProofFact(premise, global))
    }

    private fun visit(units: Long = 1L) {
        if (units > remaining) throw CompletionSeparationStopped()
        remaining -= units
        pending += units
        if (pending >= SEPARATOR_POLL_BATCH) checkpoint()
    }

    fun checkpoint() {
        flush()
        if (ctx.cancellation()) throw CompletionSeparationStopped()
    }

    fun flush() {
        if (pending == 0L) return
        val units = pending
        pending = 0L
        ctx.cancellation.charge(units)
        ctx.onWork(units)
    }
}

private class CompletionTask(
    val index: Int,
    val release: Long,
    val duration: Long,
    val demand: Long,
    val startCol: Int,
    val durationCol: Int?,
    val startPoint: Double,
    val midpointOffset: Double,
) {
    val energy = duration.toDouble() * demand
    val midpoint = startPoint + midpointOffset
}

private class CompletionPrefix(val release: Long, val last: Int)

private class CompletionSeparationStopped : RuntimeException()

internal fun IntBounds.schedulingEndpoint(variable: Int, upper: Boolean = false): Long? = when {
    upper && hasUpper(variable) -> this.upper(variable)
    !upper && hasLower(variable) -> lower(variable)
    else -> null
}
