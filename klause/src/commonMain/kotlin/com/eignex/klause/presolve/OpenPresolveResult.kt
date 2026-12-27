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
        when (row) {
            is MatrixRow.LongRow -> if (!row.hasReals && row.lowerDivisor == com.eignex.util.numbers.BIG_ONE &&
                row.upperDivisor == com.eignex.util.numbers.BIG_ONE
            ) {
                val vars = IntArray(row.size) { Term.intVar(row.refs[it]) }
                fun emitInt(op: LinearOp, bound: Long) {
                    val linear = Linear(row.coeffs.copyOf(), vars, op, bound)
                    out.add(if (numericalLp) linear else roundIntegerRow(linear))
                }
                if (row.hasLower && row.hasUpper && row.lower == row.upper) {
                    emitInt(LinearOp.EQ, row.lower)
                } else {
                    if (row.hasLower) emitInt(LinearOp.GE, row.lower)
                    if (row.hasUpper) emitInt(LinearOp.LE, row.upper)
                }
            }
            is MatrixRow.WideRow -> if (!numericalLp && !row.hasReals &&
                row.lowerDivisor == com.eignex.util.numbers.BIG_ONE &&
                row.upperDivisor == com.eignex.util.numbers.BIG_ONE
            ) {
                val vars = IntArray(row.size) { Term.intVar(row.refs[it]) }
                val lo = row.lower
                val hi = row.upper
                if (lo != null && hi != null && lo == hi) {
                    out.add(Linear(vars, row.coeffs.copyOf(), LinearOp.EQ, lo))
                } else {
                    if (lo != null) out.add(Linear(vars, row.coeffs.copyOf(), LinearOp.GE, lo))
                    if (hi != null) out.add(Linear(vars, row.coeffs.copyOf(), LinearOp.LE, hi))
                }
            }
            is MatrixRow.DoubleRow -> {
                val intCount = row.intCount
                val realCount = row.realCount
                val intVars = IntArray(intCount)
                val intCoeffs = DoubleArray(intCount)
                val realVars = IntArray(realCount)
                val realCoeffs = DoubleArray(realCount)
                var ii = 0
                var ri = 0
                for (k in 0 until row.size) {
                    val ref = row.refs[k]
                    if (Term.isInt(ref)) {
                        intVars[ii] = Term.intVar(ref)
                        intCoeffs[ii] = row.coeffs[k]
                        ii++
                    } else {
                        realVars[ri] = Term.realVar(ref)
                        realCoeffs[ri] = row.coeffs[k]
                        ri++
                    }
                }
                if (row.hasLower && row.hasUpper && row.lower == row.upper && !row.lowerStrict && !row.upperStrict) {
                    out.add(Linear(intVars, intCoeffs, realVars, realCoeffs, LinearOp.EQ, row.lower, false))
                } else {
                    if (row.hasLower) {
                        out.add(
                            Linear(intVars, intCoeffs, realVars, realCoeffs, LinearOp.GE, row.lower, row.lowerStrict),
                        )
                    }
                    if (row.hasUpper) {
                        out.add(
                            Linear(intVars, intCoeffs, realVars, realCoeffs, LinearOp.LE, row.upper, row.upperStrict),
                        )
                    }
                }
            }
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
    val equilScale = maxOf(1.0, 2.0 * maxAbs)
    val lo = source.lower
    val hi = source.upper
    val lowerSlack = if (!row.hasLower || row.lowerStrict) 0.0 else {
        maxOf(cols.absTolerance * maxOf(source.lowerDivisor, equilScale), cols.relTolerance * maxOf(abs(lo), actMag))
    }
    val upperSlack = if (!row.hasUpper || row.upperStrict) 0.0 else {
        maxOf(cols.absTolerance * maxOf(source.upperDivisor, equilScale), cols.relTolerance * maxOf(abs(hi), actMag))
    }
    val lowerViolated = row.hasLower && (if (row.lowerStrict) act + err <= lo else act + err < lo - lowerSlack)
    val upperViolated = row.hasUpper && (if (row.upperStrict) act - err >= hi else act - err > hi + upperSlack)
    if (lowerViolated || upperViolated) {
        cols.pinBool(actVar, false)
        return
    }
    val nominalLower = !row.hasLower || (if (row.lowerStrict) act - err > lo else act - err >= lo)
    val nominalUpper = !row.hasUpper || (if (row.upperStrict) act + err < hi else act + err <= hi)
    if (nominalLower && nominalUpper) {
        cols.pinBool(actVar, true)
    }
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
    return Problem(
        settings = settings,
        semantics = semantics,
        numBoolVars = numBoolVars,
        numIntVars = numIntVars,
        declaredIntDomains = rebounded,
        factors = factors,
        impliedFactorMask = impliedFactorMask,
        hasSymmetryBreaking = hasSymmetryBreaking,
        numRealVars = numRealVars,
        realLower = realLower,
        realUpper = realUpper,
    )
}
