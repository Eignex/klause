package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.OpenIntBounds
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.exactBoundsInfeasible
import com.eignex.klause.lp.fbbtTightenOpenIntBounds
import com.eignex.klause.lp.longOrNull
import com.eignex.klause.lp.openLpInfeasible
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.lp.structuralIntBounds
import com.eignex.klause.lp.tightenOpenIntBounds
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.LpStatsSink
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.INTEGRAL_DOUBLE_LIMIT
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.ceilDivLong
import com.eignex.util.collections.Bits
import kotlin.math.abs
import kotlin.math.floor

/** What the open-model presolve phase concluded. */
sealed interface OpenPresolveResult {
    /**
     * The model with every provable open side closed.
     *
     * @property spec the same model over tighter bounds; every other part of it is carried through.
     * @property closedSides how many open sides the phase proved a bound for.
     */
    class Tightened(val spec: Problem, val closedSides: Int) : OpenPresolveResult

    /**
     * The model has no solution.
     *
     * Derived over the genuinely open ranges, not inside an invented box, so it refutes the unbounded
     * model itself — the distinction that makes this reportable as `unsat` rather than as `unknown`.
     */
    data object Refuted : OpenPresolveResult
}

// Closes what the model's own rows prove about its open integer sides, only ever narrowing bounds, so the
// factor set the caller's component plan was selected from stays valid. An exact refutation runs first,
// then a relaxation refutation, then optimization-based bound tightening, then structural bounds
// (`structuralIntBounds`) for sides still open. Every bound is the model's own, so closing a side keeps
// the model equisatisfiable and a later `unsat` reportable. A wide row has no `Long` reading and is
// skipped, proving fewer bounds but never a wrong one. A budget spent partway leaves only sound bounds.
// Without `refutes` the phase only narrows bounds: what would refute the model leaves it as it is.
internal fun Problem.closeOpenBounds(
    cancellation: ExecutionControl = ExecutionControl.Never,
    lpStats: LpStatsSink? = null,
    refutes: Boolean = true,
    numericalLp: Boolean = semantics.effective.feasibilityTolerance?.isExact == false,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): OpenPresolveResult {
    if (numIntVars == 0) return OpenPresolveResult.Tightened(this, closedSides = 0)
    return cancellation.presolveBudget().observePreparation(
        PresolvePreparationStage.OPEN_BOUND_ROUTING, PresolveLane.SOURCE, this, cancellation,
        output = { (it as? OpenPresolveResult.Tightened)?.spec ?: this },
        preserveControl = true,
    ) { token, observation ->
        closeDeclaredIntegerBounds(token, lpStats, refutes, numericalLp, lpTuning).also {
            if (it == OpenPresolveResult.Refuted) observation.preparationRefuted()
        }
    }
}

private fun Problem.closeDeclaredIntegerBounds(
    cancellation: ExecutionControl,
    lpStats: LpStatsSink?,
    refutes: Boolean,
    numericalLp: Boolean,
    lpTuning: LpTuning,
): OpenPresolveResult {
    val problem = this
    val unclosed = OpenPresolveResult.Tightened(problem, closedSides = 0)
    val refuted = if (refutes) OpenPresolveResult.Refuted else unclosed
    val columns = problem.numIntVars
    val budget = cancellation.presolveBudget()
    val declared = Array(columns) { v ->
        OpenIntBounds(
            if (problem.intBounds.hasLower(v)) problem.intBounds.lower(v) else null,
            if (problem.intBounds.hasUpper(v)) problem.intBounds.upper(v) else null,
        )
    }
    val loaded = problem.openPresolveRows(cancellation, numericalLp)
    val rows = loaded.rows
    val intRows = rows.filter { it.realVars.isEmpty() }
    // Exact arithmetic refutes ahead of the tightening below, which reads the same rows in `Long` and
    // `Double`. A coefficient times an open bound is the product that leaves 64 bits, so the systems
    // whose forced values are largest are the ones only this pass reaches. Numerical mode never runs
    // zero-tolerance refutation here.
    if (refutes && !numericalLp && budget.observePreparation(
            PresolvePreparationStage.OPEN_BOUND_INTEGER_REFUTATION, PresolveLane.SOURCE, problem, cancellation,
            preserveControl = true,
        ) { token, observation ->
            (loaded.infeasible || exactBoundsInfeasible(declared, intRows, token, lpTuning))
                .also { if (it) observation.preparationRefuted() }
        }
    ) return OpenPresolveResult.Refuted
    // The projected rows can merge distinct integer coefficients in binary64. Only exact mode certifies an LP
    // refutation at source routing, before the open solve owns the terminal verdict.
    val lpContext = LpSolveContext.forProblem(problem, numericalLp, tuning = lpTuning.engine)
    if (refutes && !numericalLp && budget.observePreparation(
            PresolvePreparationStage.OPEN_BOUND_LP_FEASIBILITY, PresolveLane.SOURCE, problem, cancellation,
            preserveControl = true,
        ) { token, observation ->
            openLpInfeasible(
                declared, intRows, token, lpStats?.certificationObserver(LpRoute.STANDALONE), context = lpContext,
            ).also { if (it) observation.preparationRefuted() }
        }
    ) {
        return OpenPresolveResult.Refuted
    }
    // A model with no open side needs no closing but may still deserve refuting, so this exit sits after
    // the exact pass: on this route there is no bake behind it to catch a skipped refutation. Only the
    // exact pass reaches such a model; the relaxation declines a system with nothing open.
    if (declared.none { it.lo == null || it.hi == null }) {
        return unclosed
    }
    val tightened = budget.observePreparation(
        PresolvePreparationStage.OPEN_BOUND_TIGHTENING, PresolveLane.SOURCE, problem, cancellation,
        preserveControl = true,
    ) { token, observation ->
        tightenOpenIntBounds(
            declared,
            intRows,
            cancellation = token,
            realConstraints = rows.filter { it.realVars.isNotEmpty() },
            realLower = problem.realLower,
            realUpper = problem.realUpper,
            observer = lpStats?.certificationObserver(LpRoute.STANDALONE),
            context = lpContext,
            tuning = lpTuning,
            sourceTolerance = problem.semantics.effective.feasibilityTolerance,
        ).also { if (it.refuted) observation.preparationRefuted() }
    }
    if (tightened.refuted) return refuted

    val bounds = if (numericalLp) tightened.bounds else fillFromStructure(tightened.bounds, intRows, cancellation)
    // Both a tightened and a structural bound are necessary conditions on their column, so a pair that
    // crosses has no integer point between them — over the open ranges, not inside a box.
    if (bounds.any { crossed(it) }) return refuted
    if (!numericalLp && bounds.any { it.lo == null || it.hi == null }) {
        closeIntegerDefinitions(bounds, intRows, cancellation)
        if (bounds.any { crossed(it) }) return refuted
    }
    var closed = 0
    for (v in 0 until columns) {
        if (declared[v].lo == null && bounds[v].lo != null) closed++
        if (declared[v].hi == null && bounds[v].hi != null) closed++
    }
    if (declared.indices.all { declared[it].lo == bounds[it].lo && declared[it].hi == bounds[it].hi }) {
        return unclosed
    }
    // The proved range narrows sides that were already closed as well as open ones, and either kind of
    // narrowing can empty a declared value set, so it is taken whether or not an open side closed. A
    // column that stayed open keeps its box; only one the proof closed on both sides is reboxed.
    val tighter = problem.withBounds(bounds) ?: return refuted
    return OpenPresolveResult.Tightened(tighter, closedSides = closed)
}

private class OpenPresolveRows(val rows: List<Linear>, val infeasible: Boolean)

@Suppress("CyclomaticComplexMethod", "LongMethod")
private fun Problem.openPresolveRows(
    cancellation: ExecutionControl,
    numericalLp: Boolean,
): OpenPresolveRows {
    val matrix = PresolveMatrixCodec.load(this, foldSingleVar = false, control = cancellation)
        ?: return OpenPresolveRows(emptyList(), infeasible = false)
    val cols = matrix.columns
    for (slot in 0 until matrix.slotCount) {
        if (!numericalLp && cols.infeasible) break
        val row = matrix.rowOrNull(slot) ?: continue
        if (row.isUnconditional) continue
        if (numericalLp) {
            pinFixedNumericalIndicator(row, cols)
        } else {
            val reduced = row.substituteFixed(cols)
            if (reduced.size == 0) reduced.foldUnconditional(cols)
        }
    }
    val out = ArrayList<Linear>(matrix.liveSlotCount)

    fun emitRow(raw: MatrixRow) {
        val row = if (numericalLp) {
            if (!raw.isUnconditional) {
                val actVal = cols.boolValueOrNull(raw.activator)
                if (actVal != true) return
            }
            raw
        } else {
            val substituted = raw.substituteFixed(cols)
            if (!substituted.isUnconditional ||
                (substituted.size > 0 && (substituted.excluded || substituted.hasBools))
            ) {
                return
            }
            if (substituted.size == 0) {
                substituted.foldUnconditional(cols)
                return
            }
            substituted
        }
        if (row.size == 0 || row.excluded || row.hasBools) return
        if (row !is MatrixRow.DoubleRow && (row.hasReals || !row.hasPlainSides)) return
        if (row is MatrixRow.WideRow && numericalLp) return
        val intCount = row.intCount
        val intVars = IntArray(intCount) { Term.intVar(row.refs[it]) }
        val realVars = IntArray(row.realCount) { Term.realVar(row.refs[intCount + it]) }

        fun emit(op: LinearOp) {
            val isUpper = op == LinearOp.LE
            out += when (row) {
                is MatrixRow.LongRow ->
                    Linear(row.coeffs.copyOf(), intVars, op, if (isUpper) row.upper else row.lower)
                        .let { if (numericalLp) it else roundIntegerRow(it) }
                is MatrixRow.WideRow ->
                    Linear(intVars, row.coeffs.copyOf(), op, checkNotNull(if (isUpper) row.upper else row.lower))
                is MatrixRow.DoubleRow -> Linear(
                    intVars, row.coeffs.copyOfRange(0, intCount), realVars, row.coeffs.copyOfRange(intCount, row.size),
                    op, if (isUpper) row.upper else row.lower, if (isUpper) row.upperStrict else row.lowerStrict,
                )
            }
        }
        if (row.relation == LinearOp.EQ) {
            emit(LinearOp.EQ)
        } else {
            if (row.hasLower) emit(LinearOp.GE)
            if (row.hasUpper) emit(LinearOp.LE)
        }
    }

    for (slot in 0 until matrix.slotCount) {
        if (cols.infeasible) break
        if (!matrix.isLive(slot)) continue
        val row = matrix.rowOrNull(slot)
        if (row != null) {
            emitRow(row)
        } else {
            val f = matrix.factorOrNull(slot) ?: continue
            if (f is Clause) continue
            when {
                f is Linear && f.isImplied &&
                    cols.boolValueOrNull(Lit.variable(f.activatorLit)) == Lit.isPositive(f.activatorLit) -> {
                    val exactRow = !cols.semantics.relaxesRows(f.realVars.size)
                    PresolveMatrixCodec.rowFromLinearUnconditionalOrNull(f, exact = exactRow)?.let(::emitRow)
                }

                else -> for (implied in f.impliedLinearRows) {
                    val realCount = (0 until implied.size).count { Term.isReal(implied.ref(it)) }
                    val exactRow = !cols.semantics.relaxesRows(realCount)
                    PresolveMatrixCodec.rowFromLinearRowExactOrNull(implied, exact = exactRow)?.let(::emitRow)
                }
            }
        }
    }
    return OpenPresolveRows(
        if (!numericalLp && cols.infeasible) emptyList() else out,
        infeasible = !numericalLp && cols.infeasible,
    )
}

// Evaluates a fully-fixed reified indicator row in pure binary64 under source tolerances so fixed MPS
// indicators pin their activator Boolean without running BigInt substitution or asserting refutation.
@Suppress("ReturnCount", "CyclomaticComplexMethod")
private fun pinFixedNumericalIndicator(row: MatrixRow, cols: MatrixColumns) {
    if (row.isUnconditional || row.excluded || row is MatrixRow.WideRow) return
    val actVar = row.activator
    if (cols.boolValueOrNull(actVar) != null) return
    val n = row.size
    if (n == 0) return
    val source = row.inDoubles()
    val coeffs = source.coeffs
    var act = 0.0
    var actMag = 0.0
    var maxAbs = 0.0
    var exactInts = row !is MatrixRow.DoubleRow && source.lowerDivisor == 1.0 && source.upperDivisor == 1.0
    for (k in 0 until n) {
        val c = coeffs[k]
        if (!c.isFinite()) return
        val ac = abs(c)
        if (ac > maxAbs) maxAbs = ac
        val ref = row.refs[k]
        val v = when {
            Term.isBool(ref) -> {
                val lit = Term.lit(ref)
                val b = cols.boolValueOrNull(Lit.variable(lit)) ?: return
                if (b == Lit.isPositive(lit)) 1.0 else 0.0
            }
            Term.isInt(ref) -> {
                val id = Term.intVar(ref)
                if (!cols.isIntFixed(id)) return
                cols.intLower(id).toDouble()
            }
            else -> {
                val id = Term.realVar(ref)
                if (!cols.isRealFixed(id)) return
                cols.realLower(id)
            }
        }
        if (!v.isFinite()) return
        if (exactInts && (ac >= INTEGRAL_DOUBLE_LIMIT || abs(v) >= INTEGRAL_DOUBLE_LIMIT || floor(v) != v)) {
            exactInts = false
        }
        val prod = c * v
        if (!prod.isFinite()) return
        act += prod
        actMag += abs(prod)
    }
    if (!act.isFinite() || !actMag.isFinite()) return
    val err = if (exactInts && actMag < INTEGRAL_DOUBLE_LIMIT) {
        0.0
    } else {
        (n + 4) * UNIT_ROUNDOFF * actMag + n * Double.MIN_VALUE
    }
    val holds = fixedRowHolds(row, source, act, actMag, err, maxAbs, cols) ?: return
    cols.pinBool(actVar, holds)
}

private fun roundIntegerRow(row: Linear): Linear {
    val constants = row.integerConstants ?: return row
    val gcd = PresolveShared.gcdOf(constants.coeffs)
    if (gcd <= 1L) return row
    val bound = when (row.op) {
        LinearOp.LE -> constants.bound.floorDiv(gcd)
        LinearOp.GE -> ceilDivLong(constants.bound, gcd)
        else -> return row
    }
    return Linear(
        LongArray(constants.coeffs.size) { constants.coeffs[it] / gcd },
        row.vars.copyOf(),
        row.op,
        bound,
    )
}

// Runs only while a side is still open: the Hermite reduction behind it is the expensive half.
private fun fillFromStructure(
    tightened: Array<OpenIntBounds>,
    rows: List<Linear>,
    cancellation: ExecutionControl,
): Array<OpenIntBounds> {
    if (tightened.none { it.lo == null || it.hi == null }) return tightened
    val structural = structuralIntBounds(tightened.size, rows, cancellation) ?: return tightened
    return Array(tightened.size) { v ->
        val b = tightened[v]
        if (b.lo != null && b.hi != null) {
            b
        } else {
            OpenIntBounds(
                b.lo ?: structural.lo.getOrNull(v)?.longOrNull(),
                b.hi ?: structural.hi.getOrNull(v)?.longOrNull(),
            )
        }
    }
}

private fun crossed(b: OpenIntBounds): Boolean {
    val lo = b.lo ?: return false
    val hi = b.hi ?: return false
    return lo > hi
}

// Null when the intersection empties a declared value set. The bounds intersect a declared set rather
// than replacing it, so a non-contiguous declaration does not widen to its hull.
private fun Problem.withBounds(bounds: Array<OpenIntBounds>): Problem? {
    val lower = LongArray(bounds.size)
    val upper = LongArray(bounds.size)
    var openLo: Bits? = null
    var openHi: Bits? = null
    for (v in bounds.indices) {
        val lo = bounds[v].lo
        if (lo == null) (openLo ?: Bits(bounds.size).also { openLo = it }).set(v) else lower[v] = lo
        val hi = bounds[v].hi
        if (hi == null) (openHi ?: Bits(bounds.size).also { openHi = it }).set(v) else upper[v] = hi
    }
    val rebounded = declaredIntDomains.rebounded(IntBounds.fromModelBounds(lower, upper, openLo, openHi))
        ?: return null
    return withDeclaredIntDomains(rebounded)
}

// A strict objective row may close the last missing sides. Only unconditional rows may prove a
// bound, even though the finite search will also enforce clauses and guarded rows. A failed
// attempt, including a crossed interval, leaves the original theory round to decide the cutoff.
internal fun Problem.finiteCutoffBox(stop: ExecutionControl, tuning: LpTuning): Problem? {
    if (numRealVars != 0 || semantics.effective.feasibilityTolerance?.isExact == false || stop()) return null
    val cutoff = factors.lastOrNull() as? Linear ?: return null
    if (cutoff.plainIntegerConstants == null) return null
    return stop.presolveBudget().observePreparation(
        PresolvePreparationStage.OPEN_BOUND_TIGHTENING, PresolveLane.SOURCE, this, stop,
        output = { it ?: this }, preserveControl = true,
    ) { token, _ ->
        val rows = ArrayList<Linear>()
        rows.add(cutoff)
        for (i in 0 until factors.lastIndex) {
            token.charge(1L)
            if (token()) return@observePreparation null
            when (val factor = factors[i]) {
                is Clause -> Unit
                is Linear -> {
                    if (!factor.isIntegerOnly || !factor.isSingleComparison || factor.integerConstants == null) {
                        return@observePreparation null
                    }
                    if (factor.isUnconditional) rows.add(factor)
                }
                else -> return@observePreparation null
            }
        }
        token.charge(numIntVars.toLong())
        if (token()) return@observePreparation null
        val initial = Array(numIntVars) { v ->
            OpenIntBounds(
                if (intBounds.hasLower(v)) intBounds.lower(v) else null,
                if (intBounds.hasUpper(v)) intBounds.upper(v) else null,
            )
        }
        val result = fbbtTightenOpenIntBounds(initial, rows, token, maxPasses = tuning.fbbtMaxPasses)
        if (result.refuted || token()) return@observePreparation null
        // Avoid switching into a range that finite preparation would first send back for LP tightening.
        for (bound in result.bounds) {
            val lo = bound.lo ?: return@observePreparation null
            val hi = bound.hi ?: return@observePreparation null
            if (hi - lo !in 0L..settings.largeSpanThreshold) return@observePreparation null
        }
        withBounds(result.bounds)
    }
}
