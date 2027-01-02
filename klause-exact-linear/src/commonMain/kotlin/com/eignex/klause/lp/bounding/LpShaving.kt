package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.linear.LinearRowSet
import com.eignex.klause.lp.engine.ComponentLpSolverCapability
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundTrail
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.RetainedLpSolver
import com.eignex.klause.lp.engine.acceptNullable
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.integerFarkasRay
import com.eignex.klause.lp.engine.newRetainedLpSolver
import com.eignex.klause.lp.engine.newTableauCutSolver
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.lp.rootDomainOf
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.isAtLeast
import com.eignex.klause.util.numeric.isAtMost
import com.eignex.klause.util.numeric.sumDown
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongHashSet
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExactOrNull
import kotlin.math.ceil
import kotlin.math.floor

// Probes use `pruneNode` at an infinite incumbent, so they fire only on genuine infeasibility, never on
// bound dominance. Returns the largest proven `v + 1`, or null when nothing shaves.
@InternalKlauseApi
fun LpEngine.shaveObjectiveLb(objectiveVar: Int, ascending: Boolean, token: ExecutionControl): Long? {
    if (!ascending || objectiveVar < 0 || lpRelaxer == null) return null
    val root = PropagationSession(problem)
    primalPropagationWork += root.work
    if (root.isUnsatAtRoot) return null
    val domain = root.intDomain(objectiveVar)
    var candidate = domain.min
    val max = domain.max
    var improved: Long? = null
    var iters = 0
    val maxIters = boundingTuning.shaveMaxIters
    while (candidate <= max && iters++ < maxIters && !token()) {
        val s = PropagationSession(problem)
        if (s.isUnsatAtRoot) break
        val infeasible = s.implyIntAtMost(objectiveVar, candidate) is PropagationResult.Unsat ||
            pruneNode(s, Double.POSITIVE_INFINITY, objectiveVar, ascending)
        primalPropagationWork += s.work
        if (!infeasible) break
        if (candidate == Long.MAX_VALUE) break
        candidate += 1
        improved = candidate
    }
    return improved
}

@InternalKlauseApi
class ShavedBound(val varId: Int, val lo: Long, val hi: Long)

// Same probe as shaveObjectiveLb per variable side; `shaveMaxIters` bounds the total across variables.
@InternalKlauseApi
fun LpEngine.shaveVariableBounds(token: ExecutionControl): List<ShavedBound> {
    if (lpRelaxer == null) return emptyList()
    val root = PropagationSession(problem, token)
    primalPropagationWork += root.work
    if (root.isUnsatAtRoot) return emptyList()
    val out = ArrayList<ShavedBound>()
    var probes = 0
    val maxIters = boundingTuning.shaveMaxIters
    for (v in 0 until problem.numIntVars) {
        if (probes >= maxIters || token()) break
        val d = root.intDomain(v)
        var lo = d.min
        var hi = d.max
        if (lo >= hi) continue
        while (lo < hi && probes++ < maxIters && !token() &&
            infeasibleUnder(v, lo, atMost = true, token = token)
        ) {
            lo += 1
        }
        while (hi > lo && probes++ < maxIters && !token() &&
            infeasibleUnder(v, hi, atMost = false, token = token)
        ) {
            hi -= 1
        }
        if (lo != d.min || hi != d.max) out.add(ShavedBound(v, lo, hi))
    }
    return out
}

@InternalKlauseApi
class RedundantReduction(
    val droppedIndices: IntHashSet,
    val replacements: List<Factor>,
    val removedCount: Int,
) {
    val isEmpty: Boolean get() = removedCount == 0
}

// A candidate `a·x <= b` is redundant when a safe upper bound on `a·x` over the constraints still kept is at
// most `b` (Neumaier and Shcherbina, "Safe bounds in linear and mixed-integer linear programming", Math.
// Program. 2004, https://doi.org/10.1007/s10107-003-0433-3); `>=` uses the safe minimum and `=` needs both.
// Two-sided integer `Linear` range rows test each finite side independently so a redundant side can
// drop cleanly while keeping the tight side. Judging each drop against the kept constraints means two
// mutually implied rows are never both removed. The maximisation needs the primal pass (`LpSolver.solvePrimal`);
// the dual simplex cannot optimise it.
@InternalKlauseApi
fun LpEngine.redundantConstraintReductions(token: ExecutionControl): RedundantReduction {
    if (lpRelaxer == null) return RedundantReduction(IntHashSet(), emptyList(), 0)
    val removed = IntHashSet()
    val replacements = ArrayList<Factor>()
    var removedCount = 0
    var probes = 0

    // The source rewrite keeps the real columns, declared value sets and open-side marks that a kept row may
    // address; restating the integer boxes alone would drop them.
    fun othersThan(row: Int): Problem {
        val kept = ArrayList<Factor>(problem.factors.size + replacements.size)
        for (idx in problem.factors.indices) {
            if (idx != row && !removed.contains(idx)) kept.add(problem.factors[idx])
        }
        kept.addAll(replacements)
        return problem.withFactors(kept.toTypedArray())
    }

    val maxIters = boundingTuning.shaveMaxIters
    for (i in problem.factors.indices) {
        if (probes >= maxIters || token()) break
        val f = problem.factors[i] as? Linear ?: continue
        val plain = f.isPlainIntegerRow
        val lo: Long?
        val hi: Long?
        val coeffs: LongArray
        if (plain) {
            if (f.op == LinearOp.NE) continue
            val row = f.integerConstants ?: continue
            lo = row.bound.takeIf { f.op != LinearOp.LE }
            hi = row.bound.takeIf { f.op != LinearOp.GE }
            coeffs = LongArray(f.vars.size) { row.coeff(it) }
        } else if (f.isUnconditional && f.isIntegerOnly && f.isRange) {
            val storage = f.storage as? LinearStorage.Int64 ?: continue
            val interval = storage.accepted as? LinearRowSet.Interval<Long> ?: continue
            lo = interval.lower
            hi = interval.upper
            if (lo == null && hi == null) continue
            coeffs = storage.coefficients.toLongArray()
        } else {
            continue
        }
        probes++
        val others = othersThan(i)
        val a = LongArray(problem.numIntVars)
        var coeffOverflow = false
        for (k in f.vars.indices) {
            val sum = addExactOrNull(a[f.vars[k]], coeffs[k])
            if (sum == null) {
                coeffOverflow = true
                break
            }
            a[f.vars[k]] = sum
        }
        if (coeffOverflow) continue
        val hiRedundant = hi != null && (safeMax(others, a, token)?.isAtMost(hi) ?: false)
        // A plain row goes whole or stays, so its lower side is not probed once the upper one binds.
        if (plain && hi != null && !hiRedundant) continue
        val loRedundant = lo != null && (safeMin(others, a, token)?.isAtLeast(lo) ?: false)
        if (!hiRedundant && !loRedundant) continue
        val dropAll = (lo == null || loRedundant) && (hi == null || hiRedundant)
        if (plain && !dropAll) continue
        removed.add(i)
        if (dropAll) {
            removedCount += if (lo != null && hi != null && lo != hi) 2 else 1
        } else if (hiRedundant && lo != null) {
            replacements.add(Linear(coeffs, f.vars, LinearOp.GE, lo))
            removedCount++
        } else if (loRedundant && hi != null) {
            replacements.add(Linear(coeffs, f.vars, LinearOp.LE, hi))
            removedCount++
        }
    }
    return RedundantReduction(removed, replacements, removedCount)
}

// Two-term unit differences `±(x − y)` whose safe min/max bracket holds exactly one integer `c`, returned as
// `= c` rows for affine elimination. Candidates are existing unit-difference rows, avoiding an O(n²) pair
// scan.
@InternalKlauseApi
fun LpEngine.impliedEqualities(token: ExecutionControl): List<Linear> {
    if (lpRelaxer == null) return emptyList()
    val out = ArrayList<Linear>()
    val probed = LongHashSet()
    var probes = 0
    val maxIters = boundingTuning.shaveMaxIters
    for (f in problem.factors) {
        if (probes >= maxIters || token()) break
        if (f !is Linear || !f.isPlainIntegerRow || f.op == LinearOp.EQ || f.vars.size != 2) continue
        val row = f.integerConstants ?: continue
        val c0 = row.coeff(0)
        val c1 = row.coeff(1)
        if (!((c0 == 1L && c1 == -1L) || (c0 == -1L && c1 == 1L))) continue
        val v0 = f.vars[0]
        val v1 = f.vars[1]
        if (v0 == v1 || !probed.add((minOf(v0, v1).toLong() shl Int.SIZE_BITS) or maxOf(v0, v1).toLong())) continue
        probes++
        val e = LongArray(problem.numIntVars)
        e[v0] = c0
        e[v1] = c1
        val lo = safeMin(problem, e, token) ?: continue
        val hi = safeMax(problem, e, token) ?: continue
        val eqPinTol = equalityPinTolerance(solveContext.feasibilityTolerance)
        val cLo = ceil(lo - eqPinTol)
        if (cLo != floor(hi + eqPinTol) || !cLo.isFinite()) continue
        out.add(Linear(longArrayOf(c0, c1), intArrayOf(v0, v1), LinearOp.EQ, cLo.toLong()))
    }
    return out
}

// Uses the primal pass: the dual simplex cannot optimise an arbitrary objective from its dual-feasible start.
private fun LpEngine.certifiedMinimum(relaxation: LpRelaxation, token: ExecutionControl): Double? {
    val simplex = dualSimplex(relaxation.model, token)
    val result = observedRootSolve(simplex) {
        try {
            simplex.solvePrimal()
        } catch (_: CheckedLongOverflowException) {
            null
        }
    } ?: return null
    val lower = objectiveLowerBound(relaxation.model, result.duals, rootCertificationObserver()) ?: return null
    return sumDown(lower, relaxation.objectiveConstant)
}

private fun LpEngine.safeMin(prob: Problem, coeffs: LongArray, token: ExecutionControl): Double? {
    val selected = projections?.forEngineView(prob)
    val session = PropagationSession(if (selected == null) PropagationProblem(prob)
    else PropagationProblem(prob, selected))
    if (session.isUnsatAtRoot) return null
    val relaxation = try {
        primalRelaxer(LinearObjective(intCoefficients = coeffs), prob, selected)
            .build(session, cancellation = token)
    } catch (_: LpAssemblyCancelled) {
        return null
    }
    if (relaxation.model.n == 0) return null
    return certifiedMinimum(relaxation, token)
}

private fun LpEngine.safeMax(prob: Problem, coeffs: LongArray, token: ExecutionControl): Double? =
    negateCoefficientsOrNull(coeffs)?.let { safeMin(prob, it, token) }?.let { -it }

private inline fun builtOrNull(build: () -> LpRelaxation): LpRelaxation? = try {
    build()
} catch (_: CheckedLongOverflowException) {
    null
} catch (_: LpAssemblyCancelled) {
    null
}

private fun negateCoefficientsOrNull(coeffs: LongArray): LongArray? {
    val negated = LongArray(coeffs.size)
    for (i in coeffs.indices) {
        val c = coeffs[i]
        if (c == Long.MIN_VALUE) return null
        negated[i] = -c
    }
    return negated
}

private fun LpEngine.openPreBakeSolver(model: LpModel, token: ExecutionControl): RetainedLpSolver {
    requireOpen()
    return newRetainedLpSolver(
        model,
        token,
        workLimit = nodeWorkBudget(),
        factory = solveContext.tunedEngineFactory,
        pricing = pricingOptions,
        feasibilityTolerance = solveContext.feasibilityTolerance,
        numericalDeductions = numericalDeductions,
        tuning = solveContext.tuning,
    )
}

private fun LpEngine.solvePreBake(solver: RetainedLpSolver, reused: Boolean): FloatLpResult? = try {
    if (reused) solver.resolveBounds() else solver.solvePrimal()
} catch (_: CheckedLongOverflowException) {
    null
} finally {
    observeRootSolve(solver)
}

// Optimisation-based bound tightening from the declared domains: builds one pre-bake relaxation and carries
// a retained solver across unit objectives, stopping once an initial phase cannot finish on budget.
@InternalKlauseApi
fun LpEngine.rootLpBoundsNoBake(
    token: ExecutionControl,
    minimumSpan: Long = 0L,
    maxFruitlessColumns: Int? = null,
): List<ShavedBound> {
    val obbtMaxVars = boundingTuning.obbtMaxVars
    val fruitlessLimit = maxFruitlessColumns ?: obbtMaxVars
    if (lpRelaxer == null || obbtMaxVars == 0 || fruitlessLimit <= 0 || token()) return emptyList()
    val candidates = widestFirst(problem.numIntVars, minimumSpan)
    val relaxation = candidates.takeIf { it.isNotEmpty() }?.let {
        builtOrNull { primalRelaxer(LinearObjective()).buildPreBake(RootDomains(problem), token) }
    }?.takeIf { it.model.n > 0 && !token() } ?: return emptyList()
    val trail = relaxation.model.authoritativeModel(token)?.let(::LpBoundTrail) ?: return emptyList()
    val zero = ExactLpNumber.of(0L)
    val plusOne = ExactLpNumber.of(1L)
    val minusOne = ExactLpNumber.of(-1L)
    val numVars = trail.state.model.numVars
    val out = ArrayList<ShavedBound>()
    var done = 0
    var fruitless = 0
    var owner: RetainedLpSolver? = null
    var feasible = false
    var stopped = false
    val eqPinTol = equalityPinTolerance(solveContext.feasibilityTolerance)
    fun probeMin(col: Int, sign: Long): Double? {
        if (stopped || token()) return null
        val costs = MutableList(numVars) { zero }
        costs[col] = if (sign < 0L) minusOne else plusOne
        if (!trail.replaceObjective(ExactLpObjective(costs), token)) return null
        val state = trail.state
        val model = state.ownerWorkingModel(LpProjectionMeter(cancellation = token)) ?: return null
        val retained = owner
        val reused = retained?.adopt(state, token) == true
        val solver = if (reused) {
            checkNotNull(retained)
        } else {
            feasible = false
            owner = null
            retained?.close()
            if (token()) return null
            openPreBakeSolver(model, token).also { owner = it }
        }
        val result = solvePreBake(solver, reused)
        if (result == null) {
            val lostFactors = solver !is ComponentLpSolverCapability && !solver.hasRetainedFactors
            when (solver.lastTermination) {
                LpFloatTermination.UNBOUNDED_CANDIDATE -> feasible = true
                LpFloatTermination.INFEASIBLE_CANDIDATE, LpFloatTermination.CANCELLED -> stopped = true
                LpFloatTermination.WORK, LpFloatTermination.PIVOTS ->
                    if (!feasible) stopped = true else if (lostFactors) feasible = false
                else -> if (lostFactors) feasible = false
            }
            return null
        }
        feasible = true
        return objectiveLowerBound(model, result.duals, rootCertificationObserver())
    }
    try {
        for (v in candidates) {
            if (done >= obbtMaxVars || fruitless >= fruitlessLimit || stopped || token()) break
            val d = problem.rootDomainOf(v)
            if (d.min >= d.max) continue
            done++
            val col = relaxation.intColOf.getOrElse(v) { -1 }
            if (col < 0) {
                fruitless++
                continue
            }
            val lo = probeMin(col, 1L)?.let { ceil(it - eqPinTol).toLong() }?.coerceAtLeast(d.min) ?: d.min
            val hi = probeMin(col, -1L)?.let { floor(-it + eqPinTol).toLong() }?.coerceAtMost(d.max) ?: d.max
            // An empty domain is rootLpInfeasibleNoBake's verdict to make.
            if (lo <= hi && (lo > d.min || hi < d.max)) {
                out.add(ShavedBound(v, lo, hi))
                fruitless = 0
            } else {
                fruitless++
            }
        }
    } finally {
        owner?.close()
    }
    return out
}

// Widest first, so the capped OBBT solves land where a bound is worth proving rather than on whichever
// variables come first. A domain whose width overflows Long sorts first.
private fun LpEngine.widestFirst(n: Int, minimumSpan: Long): List<Int> {
    val width = LongArray(n) { v ->
        val d = problem.rootDomainOf(v)
        val span = d.max - d.min
        if (span < 0L) Long.MAX_VALUE else span
    }
    return (0 until n).filter { width[it] > minimumSpan }.sortedByDescending { width[it] }
}

// A root already Unsat under propagation is left to the bake's own report.
@InternalKlauseApi
fun LpEngine.rootInfeasible(token: ExecutionControl): Boolean {
    if (lpRelaxer == null || token()) return false
    val s = PropagationSession(problem, token)
    if (s.isUnsatAtRoot || s.fixpointCancelled || token()) return false
    return pruneNode(s, Double.POSITIVE_INFINITY, -1, true)
}

// Built from the declared domains, so it skips the O(span) bake a PropagationSession runs on construction.
@InternalKlauseApi
fun LpEngine.rootLpInfeasibleNoBake(token: ExecutionControl): Boolean {
    val relaxer = lpRelaxer ?: return false
    if (token()) return false
    val model = builtOrNull { relaxer.buildPreBake(RootDomains(problem), token) }?.model ?: return false
    if (model.n == 0 || token()) return false
    val simplex = newTableauCutSolver(
        model,
        token,
        factory = solveContext.tunedEngineFactory,
        pricing = pricingOptions,
        feasibilityTolerance = solveContext.feasibilityTolerance,
        numericalDeductions = numericalDeductions,
    )
    return simplex.use {
        // Exact deductions need a dual-unbounded ray that survives Farkas checking.
        val result = try {
            simplex.solve()
        } finally {
            observeRootSolve(simplex)
        }
        if (result != null) return@use false
        if (numericalDeductions) {
            return@use simplex.lastTermination == LpFloatTermination.INFEASIBLE_CANDIDATE
        }
        val floatRay = simplex.infeasibleRay ?: return@use false
        solveContext.certificationPolicy.acceptNullable(
            LpCertifier.EXACT_FARKAS,
            integerFarkasRay(
                model, floatRay, scaleBits = solveContext.tuning.defaultDualScaleBits,
                observer = rootCertificationObserver(), tuning = solveContext.tuning,
            ),
        ) != null
    }
}

private fun CpToLpRelaxation.buildPreBake(domains: RootDomains, token: ExecutionControl): LpRelaxation {
    if (token.accounting == null) return build(domains, cancellation = token)
    var result: LpRelaxation? = null
    prepareBuild(domains, token, onWork = { token.charge(it * LpNodeOverhead.BUILD) }, stopAfterCharge = true) {
        result = it
    }.forEach { }
    return checkNotNull(result)
}

@InternalKlauseApi
class RootRelaxationSize(val cols: Int, val rows: Int, val nnz: Int) {
    // Per-solve cost proxy the harvest's probe total scales with.
    val cost: Long get() = rows.toLong() * (cols + rows) + nnz
}

@InternalKlauseApi
fun LpEngine.rootRelaxationSize(): RootRelaxationSize? {
    val relaxer = lpRelaxer ?: return null
    cachedRootRelaxationModel()?.let { model ->
        val nnz = (model.doubleView?.colPtr ?: model.csc.colPtr)[model.n]
        return RootRelaxationSize(model.n, model.m, nnz)
    }
    if (params.cancellation()) return null
    val session = PropagationSession(problem, params.cancellation)
    if (session.isUnsatAtRoot || session.fixpointCancelled || params.cancellation()) return null
    val model = builtOrNull { relaxer.build(session, cancellation = params.cancellation) }?.model ?: return null
    return RootRelaxationSize(model.n, model.m, (model.doubleView?.colPtr ?: model.csc.colPtr)[model.n])
}

private fun LpEngine.infeasibleUnder(v: Int, bound: Long, atMost: Boolean, token: ExecutionControl): Boolean {
    val s = PropagationSession(problem, token)
    if (s.isUnsatAtRoot || s.fixpointCancelled || token()) return false
    val assumed = if (atMost) s.implyIntAtMost(v, bound) else s.implyIntAtLeast(v, bound)
    val infeasible = assumed is PropagationResult.Unsat || pruneNode(s, Double.POSITIVE_INFINITY, -1, true)
    primalPropagationWork += s.work
    return infeasible
}
