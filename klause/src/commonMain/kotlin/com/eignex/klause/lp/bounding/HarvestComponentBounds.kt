package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPhaseTimer
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.LpProjectionStop
import com.eignex.klause.lp.engine.LpRowIndex
import com.eignex.klause.lp.engine.LpScalingView
import com.eignex.klause.lp.engine.LpSolvePhase
import com.eignex.klause.lp.engine.ceilLong
import com.eignex.klause.lp.engine.certifyLpBoundOnly
import com.eignex.klause.lp.engine.independentColumnComponent
import com.eignex.klause.lp.engine.numericalVariableBound
import com.eignex.klause.lp.engine.rowIndex
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.rootDomainOf
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.saturatedAdd

internal fun LpEngine.harvestIndependentComponentBounds(
    relaxation: LpRelaxation,
    token: ExecutionControl,
): List<ShavedBound> {
    val model = relaxation.model
    if (retainedRootEnabled || problem.numRealVars != 0 || problem.intBounds.hasOpenSides ||
        model.exactState != null || (!numericalDeductions && problem.semantics.relaxesFeasibility)
    ) return emptyList()
    val work = minOf((token.admission?.quotaAvailable ?: return emptyList()) / 8L,
        32L * LP_HARVEST_MAX_RELAXATION_COST)
    if (work / 4L < 4L * model.extent() || token()) return emptyList()
    return HarvestComponentBounds(this, relaxation, token, work).run()
}

private class HarvestComponentBounds(
    private val engine: LpEngine,
    private val relaxation: LpRelaxation,
    private val token: ExecutionControl,
    private val offer: Long,
) {
    private val model = relaxation.model
    private val projection = LpProjectionMeter(offer / 4L, 16L * 1024 * 1024, token)
    private var spent = 0L
    private var pivots = 0
    private var solves = 0
    private var components = 0

    private class Candidates(val model: LpModel) {
        private val variables = IntArrayList()
        private var widestWidth = -1L
        private var widest = 0
        private var next = 0

        fun add(variable: Int, width: Long) {
            if (width > widestWidth) {
                widest = variables.size
                widestWidth = width
            }
            variables.add(variable)
        }

        fun take(): Int = variables[when (next) {
            0 -> widest
            widest -> 0
            else -> next
        }].also { next++ }

        fun hasMore(): Boolean = next < variables.size
    }

    fun run(): List<ShavedBound> {
        val timer = LpPhaseTimer(engine.sink.lp.certificationObserver(LpRoute.ROOT),
            LpSolvePhase.PRESOLVE_COMPONENT_BOUNDS)
        val result = ArrayList<ShavedBound>()
        try {
            runBounds(result)
        } catch (_: LpProjectionStop) {
            // Bounds already checked over the unchanged root relaxation survive a later refusal.
        } catch (_: CheckedLongOverflowException) {
            // A projection that cannot represent a scalar supplies no bound.
        } finally {
            val label = when {
                result.isNotEmpty() -> "NARROWED"
                solves != 0 -> "NO_NARROWING"
                projection.decline != null -> "PREPARATION_STOP"
                else -> "SHAPE"
            }
            timer.finish(label, spent, pivots, result.size)
            engine.sink.lp.observePrimalPhase("PRESOLVE_COMPONENT_BOUNDS_LAYOUT", "VISITED_$components", 0L)
            engine.sink.lp.observePrimalPhase("PRESOLVE_COMPONENT_BOUNDS_PROBES", "SOLVES_$solves", 0L)
        }
        return result
    }

    private fun runBounds(result: MutableList<ShavedBound>) {
        val rows = projected { model.rowIndex(projection) }
        val children = projected {
            projection.reserve(2L * model.n, 12L * model.n, matrix = true)
            arrayOfNulls<LpModel>(model.n)
        }
        val local = IntArray(model.n) { -1 }
        val groups = LinkedHashMap<LpModel, Candidates>()
        try {
            collectCandidates(rows, children, local, groups)
        } catch (_: LpProjectionStop) {
            // Affordable blocks discovered before a later refusal retain their projected layouts.
        }
        val outstanding = ArrayDeque(groups.values)
        while (outstanding.isNotEmpty() && solves < SHAVE_MAX_ITERS && reserve(4L)) {
            val candidates = outstanding.removeFirst()
            val variable = candidates.take()
            if (candidates.hasMore()) outstanding.addLast(candidates)
            val column = local[relaxation.intColOf[variable]]
            val domain = engine.problem.rootDomainOf(variable)
            val min = bound(candidates.model, column, false)?.coerceAtLeast(domain.min) ?: domain.min
            val max = bound(candidates.model, column, true)?.coerceAtMost(domain.max) ?: domain.max
            if (min <= max && (min > domain.min || max < domain.max)) result += ShavedBound(variable, min, max)
        }
    }

    private fun collectCandidates(
        rows: LpRowIndex,
        children: Array<LpModel?>,
        local: IntArray,
        groups: MutableMap<LpModel, Candidates>,
    ) {
        for (variable in 0 until engine.problem.numIntVars) {
            if (!reserve(1L)) return
            val column = relaxation.intColOf[variable]
            if (column < 0 || model.colContinuous[column]) continue
            val domain = engine.problem.rootDomainOf(variable)
            if (domain.min == domain.max) continue
            if (local[column] == -1) prepare(column, rows, children, local)
            val part = children[column] ?: continue
            if (!reserve(4L)) return
            val span = domain.max - domain.min
            groups.getOrPut(part) { Candidates(part) }.add(variable, if (span < 0L) Long.MAX_VALUE else span)
        }
    }

    private fun prepare(column: Int, rows: LpRowIndex, children: Array<LpModel?>, local: IntArray) {
        val block = projected {
            val block = model.independentColumnComponent(column, rows, projection) { count, cols, entries ->
                count * (cols + count) + entries <= LP_HARVEST_MAX_RELAXATION_COST
            }
            projection.reserve(block.columns.size.toLong(), 0L, matrix = true)
            block
        }
        for ((index, original) in block.columns.withIndex()) {
            children[original] = block.part?.model
            local[original] = index
        }
        components++
    }

    private fun bound(part: LpModel, column: Int, upper: Boolean): Long? {
        if (solves >= SHAVE_MAX_ITERS || token()) return null
        val setup = 2L * LpScalingView.constructionWorkBound(part) + part.extent() * LpNodeOverhead.SETUP
        val check = part.extent() * LpNodeOverhead.EXACT
        val limit = minOf((offer - spent - setup - check) / 2L, 32L * part.extent())
        if (limit <= 0L || !reserve(setup)) return null
        val priced = part.withSingleColumnObjective(column, if (upper) -1L else 1L)
        val solver = engine.dualSimplex(priced, token, workLimit = limit)
        solves++
        val point = solver.use {
            try {
                solver.solvePrimal()?.takeIf { it.optimal && solver.lastMetrics.workOps <= limit }
            } finally {
                val metrics = solver.lastMetrics
                pivots += metrics.pivots
                spent = saturatedAdd(spent, engine.observeRootSolve(solver))
            }
        } ?: return null
        if (token()) return null
        val observer = engine.rootCertificationObserver()
        if (engine.numericalDeductions) {
            if (!reserve(check)) return null
            return priced.numericalVariableBound(point, column, upper, false, observer)?.takeUnless { token() }
        }
        val limits = engine.solveContext.reconstructionLimits
        val work = minOf(limits.maxWork, offer - spent)
        if (work <= 0L) return null
        val checked = certifyLpBoundOnly(priced, point.duals, limits.copy(maxWork = work), token, observer,
            engine.solveContext.certificationPolicy)
        debit(checked.metrics.work)
        val ceil = checked.bound?.value?.ceilLong()?.takeUnless { token() } ?: return null
        return if (!upper) ceil else if (ceil == Long.MIN_VALUE) null else -ceil
    }

    private inline fun <T> projected(block: () -> T): T {
        val before = projection.work
        try {
            projection.restrictWork(before + (offer - spent).coerceAtLeast(0L))
            return block()
        } finally {
            debit(projection.work - before)
        }
    }

    private fun reserve(work: Long): Boolean {
        if (work > offer - spent || token()) return false
        debit(work)
        return true
    }

    private fun debit(work: Long) {
        spent = saturatedAdd(spent, work)
        token.charge(work)
        engine.noteRootOverhead(work)
    }
}
