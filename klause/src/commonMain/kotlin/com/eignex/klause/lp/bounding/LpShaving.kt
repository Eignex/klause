package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.acceptNullable
import com.eignex.klause.lp.engine.integerFarkasRay
import com.eignex.klause.lp.engine.newTableauCutSolver
import com.eignex.klause.lp.engine.numericalRefutationRay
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
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongHashSet
import com.eignex.util.numbers.CheckedLongOverflowException
import kotlin.math.ceil
import kotlin.math.floor

// Probes use `pruneNode` at an infinite incumbent, so they fire only on genuine infeasibility, never on
// bound dominance. Returns the largest proven `v + 1`, or null when nothing shaves.
internal fun LpEngine.shaveObjectiveLb(objectiveVar: Int, ascending: Boolean, token: ExecutionControl): Long? {
    if (!ascending || objectiveVar < 0 || lpRelaxer == null) return null
    val root = PropagationSession(problem)
    primalPropagationWork += root.work
    if (root.isUnsatAtRoot) return null
    var candidate = root.intDomain(objectiveVar).min
    var improved: Long? = null
    var iters = 0
    while (iters++ < SHAVE_MAX_ITERS && !token()) {
        val s = PropagationSession(problem)
        if (s.isUnsatAtRoot) break
        val infeasible = s.implyIntAtMost(objectiveVar, candidate) is PropagationResult.Unsat ||
            pruneNode(s, Double.POSITIVE_INFINITY, objectiveVar, ascending)
        primalPropagationWork += s.work
        if (!infeasible) break
        candidate += 1
        improved = candidate
    }
    return improved
}

internal class ShavedBound(val varId: Int, val lo: Long, val hi: Long)

// Same probe as shaveObjectiveLb per variable side; SHAVE_MAX_ITERS bounds the total across variables.
internal fun LpEngine.shaveVariableBounds(token: ExecutionControl): List<ShavedBound> {
    if (lpRelaxer == null) return emptyList()
    val root = PropagationSession(problem, token)
    primalPropagationWork += root.work
    if (root.isUnsatAtRoot) return emptyList()
    val out = ArrayList<ShavedBound>()
    var probes = 0
    for (v in 0 until problem.numIntVars) {
        if (probes >= SHAVE_MAX_ITERS || token()) break
        val d = root.intDomain(v)
        var lo = d.min
        var hi = d.max
        if (lo >= hi) continue
        while (lo < hi && probes++ < SHAVE_MAX_ITERS && !token() &&
            infeasibleUnder(v, lo, atMost = true, token = token)
        ) {
            lo += 1
        }
        while (hi > lo && probes++ < SHAVE_MAX_ITERS && !token() &&
            infeasibleUnder(v, hi, atMost = false, token = token)
        ) {
            hi -= 1
        }
        if (lo != d.min || hi != d.max) out.add(ShavedBound(v, lo, hi))
    }
    return out
}

internal class RedundantReduction(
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
internal fun LpEngine.redundantConstraintReductions(token: ExecutionControl): RedundantReduction {
    if (lpRelaxer == null) return RedundantReduction(IntHashSet(), emptyList(), 0)
    val removed = IntHashSet()
    val replacements = ArrayList<Factor>()
    var removedCount = 0
    var probes = 0
    for (i in problem.factors.indices) {
        if (probes >= SHAVE_MAX_ITERS || token()) break
        val f = problem.factors[i]
        when (f) {
            is Linear -> {
                if (f.isPlainIntegerRow) {
                    val relation = f.op
                    if (relation == LinearOp.NE) continue
                    val row = f.integerConstants ?: continue
                    probes++
                    val kept = ArrayList<Factor>(problem.factors.size + replacements.size)
                    for (idx in problem.factors.indices) {
                        if (idx != i && !removed.contains(idx)) kept.add(problem.factors[idx])
                    }
                    kept.addAll(replacements)
                    // The source rewrite keeps the real columns, declared value sets and open-side marks that a kept
                    // row may address; restating the integer boxes alone would drop them.
                    val others = problem.withFactors(kept.toTypedArray())
                    val a = LongArray(problem.numIntVars)
                    for (k in f.vars.indices) a[f.vars[k]] += row.coeff(k)
                    val b = row.bound.toDouble()
                    val redundant = when (relation) {
                        LinearOp.LE -> safeMax(others, a, token)?.let { it <= b } ?: false
                        LinearOp.GE -> safeMin(others, a, token)?.let { it >= b } ?: false
                        LinearOp.EQ -> {
                            val mx = safeMax(others, a, token)
                            mx != null && mx <= b && (safeMin(others, a, token)?.let { it >= b } ?: false)
                        }
                    }
                    if (redundant) {
                        removed.add(i)
                        removedCount++
                    }
                } else if (f.isUnconditional && f.isIntegerOnly && f.isRange) {
                    val storage = f.storage as? LinearStorage.Int64 ?: continue
                    val interval = storage.accepted as? LinearRowSet.Interval<Long> ?: continue
                    val lo = interval.lower
                    val hi = interval.upper
                    if (lo == null && hi == null) continue
                    probes++
                    val kept = ArrayList<Factor>(problem.factors.size + replacements.size)
                    for (idx in problem.factors.indices) {
                        if (idx != i && !removed.contains(idx)) kept.add(problem.factors[idx])
                    }
                    kept.addAll(replacements)
                    val others = problem.withFactors(kept.toTypedArray())
                    val a = LongArray(problem.numIntVars)
                    val coeffs = storage.coefficients.toLongArray()
                    for (k in f.vars.indices) a[f.vars[k]] += coeffs[k]
                    val hiBound = hi?.toDouble()
                    val loBound = lo?.toDouble()
                    val hiRedundant = hiBound != null && (safeMax(others, a, token)?.let { it <= hiBound } ?: false)
                    val loRedundant = loBound != null && (safeMin(others, a, token)?.let { it >= loBound } ?: false)
                    if (!hiRedundant && !loRedundant) continue
                    removed.add(i)
                    val dropAll = (lo == null || loRedundant) && (hi == null || hiRedundant)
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
            }
            else -> continue
        }
    }
    return RedundantReduction(removed, replacements, removedCount)
}

internal fun LpEngine.redundantConstraints(token: ExecutionControl): List<Int> =
    redundantConstraintReductions(token).droppedIndices.toIntArray().also(IntArray::sort).toList()

// Two-term unit differences `±(x − y)` whose safe min/max bracket holds exactly one integer `c`, returned as
// `= c` rows for affine elimination. Candidates are existing unit-difference rows, avoiding an O(n²) pair
// scan.
internal fun LpEngine.impliedEqualities(token: ExecutionControl): List<Linear> {
    if (lpRelaxer == null) return emptyList()
    val out = ArrayList<Linear>()
    val probed = LongHashSet()
    var probes = 0
    for (f in problem.factors) {
        if (probes >= SHAVE_MAX_ITERS || token()) break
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
        val cLo = ceil(lo - EQ_PIN_TOL)
        if (cLo != floor(hi + EQ_PIN_TOL) || !cLo.isFinite()) continue
        out.add(Linear(longArrayOf(c0, c1), intArrayOf(v0, v1), LinearOp.EQ, cLo.toLong()))
    }
    return out
}

// Uses the primal pass: the dual simplex cannot optimise an arbitrary objective from its dual-feasible start.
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
    val simplex = dualSimplex(relaxation.model, token)
    val result = try {
        simplex.solvePrimal()
    } catch (_: CheckedLongOverflowException) {
        null
    } finally {
        try {
            observeRootSolve(simplex)
        } finally {
            simplex.close()
        }
    }
    result ?: return null
    val lower = objectiveLowerBound(relaxation.model, result.duals, rootCertificationObserver()) ?: return null
    return lower + relaxation.objectiveConstant.toDouble()
}

private fun LpEngine.safeMax(prob: Problem, coeffs: LongArray, token: ExecutionControl): Double? =
    safeMin(prob, LongArray(coeffs.size) { -coeffs[it] }, token)?.let { -it }

// Builds from the declared domains without the O(span) bake, for pre-bake OBBT on wide domains.
private fun LpEngine.safeMinNoBake(coeffs: LongArray, token: ExecutionControl): Double? {
    val relaxation = try {
        primalRelaxer(LinearObjective(intCoefficients = coeffs)).buildPreBake(RootDomains(problem), token)
    } catch (_: CheckedLongOverflowException) {
        return null
    } catch (_: LpAssemblyCancelled) {
        return null
    }
    if (relaxation.model.n == 0 || token()) return null
    val simplex = dualSimplex(relaxation.model, token)
    val result = try {
        simplex.solvePrimal()
    } catch (_: CheckedLongOverflowException) {
        null
    } finally {
        try {
            observeRootSolve(simplex)
        } finally {
            simplex.close()
        }
    }
    result ?: return null
    val lower = objectiveLowerBound(relaxation.model, result.duals, rootCertificationObserver()) ?: return null
    return lower + relaxation.objectiveConstant.toDouble()
}

private fun LpEngine.safeMaxNoBake(coeffs: LongArray, token: ExecutionControl): Double? =
    safeMinNoBake(LongArray(coeffs.size) { -coeffs[it] }, token)?.let { -it }

// Optimisation-based bound tightening from the declared domains: one LP solve per bound, independent of
// the domain span, where the root bake would grind a wide domain down one step per round.
internal fun LpEngine.rootLpBoundsNoBake(
    token: ExecutionControl,
    minimumSpan: Long = 0L,
    maxFruitlessColumns: Int = OBBT_MAX_VARS,
): List<ShavedBound> {
    if (lpRelaxer == null || token()) return emptyList()
    val n = problem.numIntVars
    val out = ArrayList<ShavedBound>()
    var done = 0
    var fruitless = 0
    for (v in widestFirst(n, minimumSpan)) {
        if (done >= OBBT_MAX_VARS || fruitless >= maxFruitlessColumns || token()) break
        val d = problem.rootDomainOf(v)
        if (d.min >= d.max) continue
        done++
        val coeffs = LongArray(n).also { it[v] = 1L }
        val lo = safeMinNoBake(coeffs, token)?.let { ceil(it - EQ_PIN_TOL).toLong() }?.coerceAtLeast(d.min) ?: d.min
        val hi = safeMaxNoBake(coeffs, token)?.let { floor(it + EQ_PIN_TOL).toLong() }?.coerceAtMost(d.max) ?: d.max
        // An empty domain is rootLpInfeasibleNoBake's verdict to make.
        if (lo <= hi && (lo > d.min || hi < d.max)) {
            out.add(ShavedBound(v, lo, hi))
            fruitless = 0
        } else {
            fruitless++
        }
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
internal fun LpEngine.rootInfeasible(token: ExecutionControl): Boolean {
    if (lpRelaxer == null || token()) return false
    val s = PropagationSession(problem, token)
    if (s.isUnsatAtRoot || s.fixpointCancelled || token()) return false
    return pruneNode(s, Double.POSITIVE_INFINITY, -1, true)
}

// Built from the declared domains, so it skips the O(span) bake a PropagationSession runs on construction.
internal fun LpEngine.rootLpInfeasibleNoBake(token: ExecutionControl): Boolean {
    val relaxer = lpRelaxer ?: return false
    if (token()) return false
    val model = try {
        relaxer.buildPreBake(RootDomains(problem), token).model
    } catch (_: CheckedLongOverflowException) {
        return false
    } catch (_: LpAssemblyCancelled) {
        return false
    }
    if (model.n == 0 || token()) return false
    val simplex = newTableauCutSolver(
        model,
        token,
        factory = solveContext.engineFactory,
        pricing = pricingOptions,
    )
    return simplex.use {
        // Only a dual-unbounded ray that survives Farkas checking proves infeasibility.
        val result = try {
            simplex.solve()
        } finally {
            observeRootSolve(simplex)
        }
        if (result != null) return@use false
        val floatRay = simplex.infeasibleRay ?: return@use false
        if (numericalDeductions) return@use numericalRefutationRay(model, floatRay) != null
        solveContext.certificationPolicy.acceptNullable(
            LpCertifier.EXACT_FARKAS,
            integerFarkasRay(model, floatRay, observer = rootCertificationObserver()),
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

internal class RootRelaxationSize(val cols: Int, val rows: Int, val nnz: Int) {
    // Per-solve cost proxy the harvest's probe total scales with.
    val cost: Long get() = rows.toLong() * (cols + rows) + nnz
}

internal fun LpEngine.rootRelaxationSize(): RootRelaxationSize? {
    val relaxer = lpRelaxer ?: return null
    cachedRootRelaxationModel()?.let { model ->
        val nnz = (model.doubleView?.colPtr ?: model.csc.colPtr)[model.n]
        return RootRelaxationSize(model.n, model.m, nnz)
    }
    if (params.cancellation()) return null
    val session = PropagationSession(problem, params.cancellation)
    if (session.isUnsatAtRoot || session.fixpointCancelled || params.cancellation()) return null
    val model = try {
        relaxer.build(session, cancellation = params.cancellation).model
    } catch (_: CheckedLongOverflowException) {
        return null
    } catch (_: LpAssemblyCancelled) {
        return null
    }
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

// Probe cap for each shaving, redundancy and implied-equality pass.
private const val SHAVE_MAX_ITERS = 64

// Caps pre-bake OBBT cost (two LP solves per variable); the root bake and harvest cover the rest.
private const val OBBT_MAX_VARS = 64

// Widening this slack only drops removals.
private const val EQ_PIN_TOL = 1e-6
