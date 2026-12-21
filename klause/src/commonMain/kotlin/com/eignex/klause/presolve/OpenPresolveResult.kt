package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.internals.ceilDivLong
import com.eignex.klause.factor.arithmetic.internals.floorDivLong
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.lp.OpenIntBounds
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.exactBoundsInfeasible
import com.eignex.klause.lp.longOrNull
import com.eignex.klause.lp.openLpInfeasible
import com.eignex.klause.lp.structuralIntBounds
import com.eignex.klause.lp.tightenOpenIntBounds
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.LpStatsSink
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.solver.result.PresolvePreparationStage
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits

/** What the open-model presolve phase concluded. */
sealed interface OpenPresolveResult {
    /**
     * The model with every provable open side closed.
     *
     * @property spec the same model over tighter bounds; every other part of it is carried through.
     * @property closedSides how many open sides the phase proved a bound for.
     * @property rebuild recovers the columns the phase eliminated, empty when it eliminated none.
     */
    class Tightened internal constructor(
        val spec: Problem,
        val closedSides: Int,
        internal val rebuild: SourceRebuilds,
    ) : OpenPresolveResult {
        /** A closing that eliminated no column, so a witness of [spec] is already one of the input. */
        constructor(spec: Problem, closedSides: Int) : this(spec, closedSides, SourceRebuilds.NONE)

        /**
         * Recover into [bools] the Boolean columns the phase eliminated.
         *
         * A factor pass may resolve a Boolean away and leave its column unconstrained in [spec], so a
         * witness of [spec] is a witness of the input only once this has run over it. [bools] holds the
         * witness indexed by the input model's Boolean ids — the phase leaves an eliminated column in
         * place rather than renumbering — and is written in place.
         */
        fun rebuildEliminatedBooleans(bools: BooleanArray) {
            rebuild.rebuildInto(bools)
        }
    }

    /**
     * The model has no solution.
     *
     * Derived over the genuinely open ranges, not inside an invented box, so it refutes the unbounded
     * model itself — the distinction that makes this reportable as `unsat` rather than as `unknown`.
     */
    data object Refuted : OpenPresolveResult
}

/**
 * Presolve a model whose integer sides are open: source-safe factor passes, then [closeOpenBounds].
 *
 * The two are separable, and callers that route from the prepared model run them apart — the factor
 * passes decide which lane owns what, so they have to finish before ownership is selected.
 *
 * **State what the result is for.** Some source passes discard optimum-equivalent solutions, and what
 * they may discard depends on what the caller is about to do:
 *  - Deciding satisfiability needs nothing stated. Every reduction preserves it.
 *  - Optimizing needs [objective], in the minimize sense [LinearObjective] is written in and indexed in
 *    this model's own variable space. Dual fixing pins a column by the sign of its coefficient, so
 *    leaving this null makes every column cost nothing and pins it to whichever bound its rows allow —
 *    which is an optimum only by accident, and an objective built for a different model pins by whatever
 *    its coefficients happen to land on here.
 *  - Enumerating or counting needs [solutionSetSensitive], which holds every non-preserving pass back.
 *
 * A pass may also resolve a Boolean column away and leave it unconstrained, so a witness of the result
 * is a witness of this model only after [OpenPresolveResult.Tightened.rebuildEliminatedBooleans] has run
 * over it.
 *
 * [config] selects the passes, [cancellation] and [budget] bound them.
 */
fun Problem.presolveOpen(
    config: PresolveConfig = PresolveConfig.DEFAULT,
    objective: LinearObjective? = null,
    solutionSetSensitive: Boolean = false,
    cancellation: ExecutionControl = ExecutionControl.Never,
    budget: PresolveBudget? = null,
): OpenPresolveResult {
    val preparationCancellation = budget?.orSpent(cancellation) ?: cancellation
    val source = PresolvePipeline.prepareSource(
        this,
        config,
        objective,
        solutionSetSensitive,
        preparationCancellation,
        budget,
    )
    if (source.infeasible) return OpenPresolveResult.Refuted
    return when (val closed = source.problem.closeOpenBounds(preparationCancellation)) {
        OpenPresolveResult.Refuted -> closed

        is OpenPresolveResult.Tightened -> {
            val totalClosedSides = countClosedOpenSides(this.intBounds, closed.spec.intBounds)
            OpenPresolveResult.Tightened(closed.spec, totalClosedSides, source.rebuild)
        }
    }
}

private fun countClosedOpenSides(before: IntBounds, after: IntBounds): Int {
    val count = minOf(before.size, after.size)
    var closed = 0
    for (v in 0 until count) {
        if (before.isOpenLower(v) && !after.isOpenLower(v)) closed++
        if (before.isOpenUpper(v) && !after.isOpenUpper(v)) closed++
    }
    return closed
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
): OpenPresolveResult {
    if (numIntVars == 0) return OpenPresolveResult.Tightened(this, closedSides = 0)
    return cancellation.presolveBudget().observePreparation(
        PresolvePreparationStage.OPEN_BOUND_ROUTING, PresolveLane.SOURCE, this, cancellation,
        output = { (it as? OpenPresolveResult.Tightened)?.spec ?: this },
        preserveControl = true,
    ) { token, observation ->
        closeDeclaredIntegerBounds(token, lpStats, refutes, numericalLp).also {
            if (it == OpenPresolveResult.Refuted) observation.preparationRefuted()
        }
    }
}

private fun Problem.closeDeclaredIntegerBounds(
    cancellation: ExecutionControl,
    lpStats: LpStatsSink?,
    refutes: Boolean,
    numericalLp: Boolean,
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
    val rows = problem.openPresolveRows(cancellation)
    val intRows = rows.filter { it.realVars.isEmpty() }
    // Exact arithmetic refutes ahead of the tightening below, which reads the same rows in `Long` and
    // `Double`. A coefficient times an open bound is the product that leaves 64 bits, so the systems
    // whose forced values are largest are the ones only this pass reaches.
    if (refutes && budget.observePreparation(
            PresolvePreparationStage.OPEN_BOUND_INTEGER_REFUTATION, PresolveLane.SOURCE, problem, cancellation,
            preserveControl = true,
        ) { token, observation ->
            exactBoundsInfeasible(declared, intRows, token).also { if (it) observation.preparationRefuted() }
        }
    ) return OpenPresolveResult.Refuted
    // The projected rows can merge distinct integer coefficients in binary64. Only exact mode certifies an LP
    // refutation at source routing, before the open solve owns the terminal verdict.
    val lpContext = LpSolveContext.finite(numericalLp)
    if (refutes && !numericalLp && budget.observePreparation(
            PresolvePreparationStage.OPEN_BOUND_LP_FEASIBILITY, PresolveLane.SOURCE, problem, cancellation,
            preserveControl = true,
        ) { token, observation ->
            openLpInfeasible(declared, intRows, token, lpStats?.certificationObserver(LpRoute.STANDALONE))
                .also { if (it) observation.preparationRefuted() }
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
        ).also { if (it.refuted) observation.preparationRefuted() }
    }
    if (tightened.refuted) return refuted

    val bounds = fillFromStructure(tightened.bounds, intRows, cancellation)
    // Both a tightened and a structural bound are necessary conditions on their column, so a pair that
    // crosses has no integer point between them — over the open ranges, not inside a box.
    if (bounds.any { crossed(it) }) return refuted
    if (bounds.any { it.lo == null || it.hi == null }) {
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

private fun Problem.openPresolveRows(cancellation: ExecutionControl): List<Linear> {
    val matrix = PresolveMatrixCodec.load(this, foldSingleVar = false, control = cancellation) ?: return emptyList()
    val cols = matrix.columns
    for (slot in 0 until matrix.slotCount) {
        val row = matrix.rowOrNull(slot) ?: continue
        if (row.isUnconditional) continue
        val reduced = row.substituteFixed(cols)
        if (reduced.size == 0) reduced.foldUnconditional(cols)
    }
    val out = ArrayList<Linear>(matrix.liveSlotCount)

    fun emitRow(raw: MatrixRow) {
        val row = raw.substituteFixed(cols)
        if (!row.isUnconditional || row.excluded || row.hasBools || row.size == 0) return
        when (row) {
            is MatrixRow.LongRow -> if (!row.hasReals && row.lowerDivisor == com.eignex.util.numbers.BIG_ONE &&
                row.upperDivisor == com.eignex.util.numbers.BIG_ONE
            ) {
                val vars = IntArray(row.size) { Term.intVar(row.refs[it]) }
                if (row.hasLower && row.hasUpper && row.lower == row.upper) {
                    out.add(roundIntegerRow(Linear(row.coeffs.copyOf(), vars, LinearOp.EQ, row.lower)))
                } else {
                    if (row.hasLower) {
                        out.add(roundIntegerRow(Linear(row.coeffs.copyOf(), vars, LinearOp.GE, row.lower)))
                    }
                    if (row.hasUpper) {
                        out.add(roundIntegerRow(Linear(row.coeffs.copyOf(), vars, LinearOp.LE, row.upper)))
                    }
                }
            }
            is MatrixRow.WideRow -> if (!row.hasReals && row.lowerDivisor == com.eignex.util.numbers.BIG_ONE &&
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
        if (!matrix.isLive(slot)) continue
        val row = matrix.rowOrNull(slot)
        if (row != null) {
            emitRow(row)
        } else {
            val f = matrix.factorOrNull(slot) ?: continue
            if (f is Clause) continue
            when {
                f is Linear && f.isImplied &&
                    cols.boolValueOrNull(Lit.variable(f.activatorLit)) == Lit.isPositive(f.activatorLit) ->
                    emitRow(PresolveMatrixCodec.rowFromLinearUnconditional(f))

                else -> for (implied in f.impliedLinearRows) {
                    emitRow(PresolveMatrixCodec.rowFromLinearRow(implied))
                }
            }
        }
    }
    return out
}

private fun roundIntegerRow(row: Linear): Linear {
    val constants = row.integerConstants ?: return row
    val gcd = PresolveShared.gcdOf(constants.coeffs)
    if (gcd <= 1L) return row
    val bound = when (row.op) {
        LinearOp.LE -> floorDivLong(constants.bound, gcd)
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
