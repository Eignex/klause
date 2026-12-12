package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpNeighborhood
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.LpProjectionStop
import com.eignex.klause.lp.engine.LpRowIndex
import com.eignex.klause.lp.engine.LpScalingView
import com.eignex.klause.lp.engine.ceilLong
import com.eignex.klause.lp.engine.certifyLpBoundOnly
import com.eignex.klause.lp.engine.independentColumnComponent
import com.eignex.klause.lp.engine.restrictTo
import com.eignex.klause.lp.engine.rowIndex
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.subExact

internal fun LpEngine.preparedComponentImplication(token: ExecutionControl): HarvestPreparedImplication? {
    if (retainedRootEnabled || problem.numBoolVars != 0 || problem.numRealVars != 0 ||
        problem.intBounds.hasOpenSides || projections?.builtInRelaxation == false ||
        numericalDeductions || problem.semantics.relaxesFeasibility
    ) return null
    val offer = minOf((token.admission?.quotaAvailable ?: return null) / 8L, 8_000_000L)
    if (offer <= 4L * problem.numIntVars || token()) return null
    val workspace = HarvestPreparedImplication(this, token, offer)
    return workspace.takeIf { it.prepare() }
}

internal class HarvestPreparedImplication(
    private val engine: LpEngine,
    private val token: ExecutionControl,
    private val offer: Long,
) {
    private lateinit var parent: LpRelaxation
    private lateinit var graph: LpRowIndex
    private lateinit var parts: Array<LpNeighborhood?>
    private lateinit var local: IntArray
    private val projection = LpProjectionMeter(offer / 4L, 16L * 1024 * 1024, token)
    private var spent = 0L

    fun prepare(): Boolean {
        val source = engine.problem
        val relaxer = CpToLpRelaxation(source, objective = null, deferred = true, projections = engine.projections,
            reuseSourceTemplates = false)
        val stop = token or ExecutionControl { spent >= offer / 4L }
        return try {
            var assembled: LpRelaxation? = null
            relaxer.prepareBuild(RootDomains(source), stop, onWork = { debit(it * LpNodeOverhead.BUILD) }) {
                assembled = it
            }.forEach { }
            val relaxation = assembled ?: return false
            val model = relaxation.model
            if (stop() || model.exactState != null || model.m < 2 || model.n < 2 ||
                relaxation.rowFactorIds.size != model.m
            ) return false
            parent = relaxation
            projected {
                projection.reserve(2L * model.n, 12L * model.n, matrix = true)
                parts = arrayOfNulls(model.n)
                local = IntArray(model.n) { -1 }
                graph = model.rowIndex(projection)
            }
            !token()
        } catch (_: LpAssemblyCancelled) {
            false
        } catch (_: LpProjectionStop) {
            false
        } catch (_: CheckedLongOverflowException) {
            false
        }
    }

    // Unknown proofs leave the ordinary query available. Each accepted proof is scoped to the
    // retained factors and the finite domains the harvest also keeps when dropping a factor.
    fun redundant(factor: Int, rows: List<LinearRow>, removed: IntHashSet): Boolean? {
        if (token() || spent >= offer) return null
        return try {
            val first = rows.first().takeIf { it.size != 0 } ?: return null
            val seed = parent.intColOf[Term.intVar(first.ref(0))]
            if (seed < 0) return null
            val part = component(seed) ?: return null
            if (rows.any { row ->
                    (0 until row.size).any {
                        val column = parent.intColOf[Term.intVar(row.ref(it))]
                        column < 0 || parts[column] !== part
                    }
                }
            ) return null
            val query = restrict(part, factor, removed) ?: return null
            for (row in rows) {
                if (row.relation != LinearOp.GE && !(bound(query, row, true) ?: return null)) return false
                if (row.relation != LinearOp.LE && !(bound(query, row, false) ?: return null)) return false
            }
            true
        } catch (_: LpProjectionStop) {
            null
        } catch (_: CheckedLongOverflowException) {
            null
        }
    }

    private fun component(seed: Int): LpNeighborhood? {
        if (local[seed] >= 0) return parts[seed]
        val block = projected {
            val model = parent.model
            val block = model.independentColumnComponent(seed, graph, projection) { rows, columns, entries ->
                val localCells = rows * (rows + columns) + entries
                localCells <= minOf((offer - spent) / 8L, model.m.toLong() * model.numVars / 3L)
            }
            projection.reserve(block.columns.size.toLong(), 0L, matrix = true)
            block
        }
        for ((index, column) in block.columns.withIndex()) {
            local[column] = index
            parts[column] = block.part
        }
        return block.part
    }

    private fun restrict(part: LpNeighborhood, factor: Int, removed: IntHashSet): LpModel? {
        val model = part.model
        val effort = 8L * model.extent()
        if (!pay(effort)) return null
        val retained = IntArrayList()
        for (row in part.rows.indices) {
            val origin = parent.rowFactorIds[part.rows[row]]
            if (origin < 0 || origin == factor || origin in removed || !model.rowGlobal[row]) continue
            val source = engine.problem.factors[origin]
            if (source is Linear || source is ExactLinear || source is ExactLinearInterval) retained.add(row)
        }
        if (token()) return null
        val columns = IntArrayList()
        for (column in 0 until model.n) columns.add(column)
        return model.restrictTo(columns, retained, null, copyCosts = false).model
    }

    private fun bound(model: LpModel, row: LinearRow, upper: Boolean): Boolean? {
        val setup = 2L * LpScalingView.constructionWorkBound(model) + 2L * model.extent() + row.size
        val limit = minOf((offer - spent - setup) / 2L, 64L * model.extent(), engine.nodeWorkBudget()
            .takeIf { it > 0L } ?: Long.MAX_VALUE)
        if (limit <= 0L || !pay(setup)) return null
        val columns = IntArray(row.size) { local[parent.intColOf[Term.intVar(row.ref(it))]] }
        val seen = IntHashSet()
        if (columns.any { !seen.add(it) }) return null
        val values = LongArray(row.size) { if (upper) subExact(0L, row.coeff(it)) else row.coeff(it) }
        val priced = model.withRowObjective(columns, values)
        val solver = engine.dualSimplex(priced, token, workLimit = limit)
        val point = solver.use {
            try {
                solver.solvePrimal()?.takeIf { it.optimal && solver.lastMetrics.workOps <= limit }
            } finally {
                spent = saturatedAdd(spent, engine.observeRootSolve(solver))
            }
        } ?: return null
        val target = if (upper) subExact(0L, row.bound) else row.bound
        val observer = engine.rootCertificationObserver()
        if (token()) return null
        val limits = engine.solveContext.reconstructionLimits
        val work = minOf(limits.maxWork, offer - spent)
        if (work <= 0L) return null
        val checked = certifyLpBoundOnly(priced, point.duals, limits.copy(maxWork = work), token, observer,
            engine.solveContext.certificationPolicy)
        debit(checked.metrics.work)
        return checked.bound?.value?.ceilLong()?.let { it >= target }?.takeUnless { token() }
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

    private fun pay(work: Long): Boolean {
        if (work > minOf(offer - spent, token.admission?.quotaAvailable ?: 0L) || token()) return false
        debit(work)
        return true
    }

    private fun debit(work: Long) {
        spent = saturatedAdd(spent, work)
        token.charge(work)
        engine.noteRootOverhead(work)
    }
}
