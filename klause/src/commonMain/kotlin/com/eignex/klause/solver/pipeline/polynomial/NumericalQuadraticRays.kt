package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.bnb.SpatialBnbGraphBuild
import com.eignex.klause.bnb.linear.integralRay
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.ir.SourceEuclideanNorm
import com.eignex.klause.ir.SourceExponentialFunction
import com.eignex.klause.ir.SourceLogarithmFunction
import com.eignex.klause.ir.SourceLogisticFunction
import com.eignex.klause.ir.SourceNumericalFunction
import com.eignex.klause.ir.SourcePolynomialFunction
import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.newLpSolver
import com.eignex.klause.lp.relaxation.simplexFeasibilityTolerance
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.source.PreparedLinearSource
import com.eignex.klause.solver.source.check
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.solver.validation.checkNumericalQuadraticSourceRecession
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.INTEGRAL_DOUBLE_LIMIT
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs

internal class CheckedQuadraticSourceRay(
    val sample: Sample,
    val objective: BigFraction,
    val direction: List<BigFraction>,
)

// Pure-numerical recession-ray search for quadratic and polynomial sources (QP, MIQP, QCQP, NLP, MINLP).
// Proposes candidate rays from the unbounded relaxation ray, a linearized homogeneous float LP cone, and
// work-funded negative-curvature probes over the linear homogeneous cone; every candidate is confirmed
// numerically against the original source by `checkNumericalQuadraticSourceRecession`.
@Suppress("LongParameterList", "TooManyFunctions")
internal class NumericalQuadraticRays(
    private val source: PreparedLinearSource,
    private val quadratic: QuadraticSourceProblem,
    private val build: SpatialBnbGraphBuild,
    private val policy: SourceTolerance,
    private val lpTuning: LpTuning,
    private val integralityTolerance: Double,
    private val canMapDirectRay: Boolean,
    private val assumptions: Assumptions,
    private val reconstruct: (Sample) -> Sample?,
    private val admitsAnchor: (Sample, ExecutionControl) -> Boolean,
) {
    private val linearized = quadratic.linearized
    private val origCount = quadratic.originalColumnCount
    private val totalCount = linearized.variableValues.size
    private val maximize = linearized.objective?.sense == ObjectiveSense.MAXIMIZE
    private val allowedFall = BooleanArray(totalCount) { col ->
        col !in linearized.binaryColumns &&
            linearized.variableValues[col].lower == null &&
            assumptionPermitsDirection(col, falling = true)
    }
    private val allowedRise = BooleanArray(totalCount) { col ->
        col !in linearized.binaryColumns &&
            linearized.variableValues[col].upper == null &&
            assumptionPermitsDirection(col, falling = false)
    }
    private val hasUnboundedOriginal: Boolean = (0 until origCount).any { col ->
        allowedFall[col] || allowedRise[col]
    }

    private var probedAnchor: DoubleArray? = null
    private var coneHoldLargerDone: Boolean = false
    private var coneHoldSmallerDone: Boolean = false
    private var unitRaysDone: Boolean = false
    private var nextCurvatureIndex: Int = 0
    private var cachedCurvaturePlan: CurvaturePlan? = null
    private var curvaturePlanPrepared: Boolean = false

    val mayDescend: Boolean get() = linearized.objective != null && hasUnboundedOriginal

    @Suppress("ReturnCount")
    private fun assumptionPermitsDirection(col: Int, falling: Boolean): Boolean {
        if (col >= origCount || col >= source.view.columns.size) return true
        val ref = source.view.columns[col]
        if (Term.isBool(ref)) return false
        if (!Term.isInt(ref)) return true
        val id = Term.intVar(ref)
        if (assumptions.intValueOrNull(id) != null) return false
        val deductions = assumptions.deductions
        if (deductions.isEmpty) return true
        if (deductions.intSetKeys.binarySearchInt(id) >= 0) return false
        if (deductions.intHoleVarIds.binarySearchInt(id) >= 0) return false
        return if (falling) {
            deductions.intMinKeys.binarySearchInt(id) < 0
        } else {
            deductions.intMaxKeys.binarySearchInt(id) < 0
        }
    }

    @Suppress("ReturnCount")
    fun check(
        primal: DoubleArray,
        direction: DoubleArray,
        fallbackIncumbent: Sample?,
        stop: ExecutionControl,
    ): CheckedQuadraticSourceRay? {
        if (!mayDescend || stop()) return null
        val anchor = findAnchor(primal, fallbackIncumbent, stop) ?: return null
        val (anchorSample, base) = anchor

        // 1. Direct projection of the relaxation LP's recession ray onto original columns.
        if (canMapDirectRay) {
            directOriginalDirection(direction, stop)?.let { cand ->
                confirm(anchorSample, base, cand, stop)?.let { return it }
            }
        }

        val baseValues = base.values
        val anchorKey = DoubleArray(origCount) { col -> baseValues[col].toDouble() }
        if (probedAnchor?.contentEquals(anchorKey) != true) {
            probedAnchor = anchorKey
            coneHoldLargerDone = false
            coneHoldSmallerDone = false
            unitRaysDone = false
            nextCurvatureIndex = 0
        }

        // 2. Linearized homogeneous recession cone (holding one operand of each product).
        if (!coneHoldLargerDone && !stop()) {
            probeLinearizedCone(anchorSample, base, holdLarger = true, stop)?.let { return it }
            if (!stop()) coneHoldLargerDone = true
        }
        if (!coneHoldSmallerDone && !stop()) {
            probeLinearizedCone(anchorSample, base, holdLarger = false, stop)?.let { return it }
            if (!stop()) coneHoldSmallerDone = true
        }

        // 3. Work-funded concave / indefinite quadratic curvature probes over the linear homogeneous cone.
        return probeQuadraticCurvature(anchorSample, base, stop)
    }

    @Suppress("ReturnCount")
    private fun findAnchor(
        primal: DoubleArray,
        fallbackIncumbent: Sample?,
        stop: ExecutionControl,
    ): Pair<Sample, LinearSourceWitness>? {
        fun trySample(sample: Sample?, checkAdmits: Boolean): Pair<Sample, LinearSourceWitness>? {
            if (sample == null || stop()) return null
            if (checkAdmits && !admitsAnchor(sample, stop)) return null
            val accepted = source.check(sample, stop) as? LinearSourceCheck.Accepted ?: return null
            val obj = accepted.witness.objective ?: return null
            if (!obj.toDouble().isFinite()) return null
            return source.originalNumericalSample(sample) to accepted.witness
        }
        val rounded = build.roundedPoint(primal, stop)
            ?.let { build.toSample(it, integralityTolerance) }
            ?.let(reconstruct)
        trySample(rounded, checkAdmits = true)?.let { return it }
        val raw = build.toSample(primal, integralityTolerance)?.let(reconstruct)
        if (raw != null && raw !== rounded) {
            trySample(raw, checkAdmits = true)?.let { return it }
        }
        return trySample(fallbackIncumbent, checkAdmits = false)
    }

    @Suppress("ReturnCount")
    private fun confirm(
        sample: Sample,
        base: LinearSourceWitness,
        direction: DoubleArray,
        stop: ExecutionControl,
    ): CheckedQuadraticSourceRay? {
        if (direction.size != origCount || direction.all { it == 0.0 }) return null
        for (col in 0 until origCount) {
            val step = direction[col]
            if (!step.isFinite()) return null
            if ((step < 0.0 && !allowedFall[col]) || (step > 0.0 && !allowedRise[col])) return null
        }
        val obj = base.objective ?: return null
        if (!checkNumericalQuadraticSourceRecession(base, quadratic, direction, stop, withinRounding = true)) {
            return null
        }
        val packed = ArrayList<BigFraction>(origCount)
        for (col in 0 until origCount) {
            packed.add(BigFraction.ofDouble(direction[col]) ?: return null)
        }
        return CheckedQuadraticSourceRay(sample, obj, packed)
    }

    @Suppress("ReturnCount")
    private fun directOriginalDirection(direction: DoubleArray, stop: ExecutionControl): DoubleArray? {
        val raw = DoubleArray(origCount)
        var anyNonZero = false
        for (col in 0 until origCount) {
            if (stop.stoppedAfter()) return null
            val ref = source.view.columns[col]
            val idx = when {
                Term.isReal(ref) -> build.realOffset + Term.realVar(ref)
                Term.isInt(ref) -> build.intOffset + Term.intVar(ref)
                else -> -1
            }
            if (idx !in direction.indices) continue
            val step = direction[idx]
            if (!step.isFinite() || step == 0.0) continue
            if ((step < 0.0 && !allowedFall[col]) || (step > 0.0 && !allowedRise[col])) continue
            raw[col] = step
            anyNonZero = true
        }
        if (!anyNonZero) return null
        return toNumericDirection(raw, stop)
    }

    @Suppress("ReturnCount")
    private fun toNumericDirection(raw: DoubleArray, stop: ExecutionControl): DoubleArray? {
        val realCols = ArrayList<Int>()
        val intCols = ArrayList<Int>()
        for (col in 0 until origCount) {
            if (linearized.variableValues[col].integer) intCols.add(col) else realCols.add(col)
        }
        val ordered = DoubleArray(realCols.size + intCols.size)
        for (i in realCols.indices) ordered[i] = raw[realCols[i]]
        for (i in intCols.indices) ordered[realCols.size + i] = raw[intCols[i]]
        val scaled = ordered.integralRay(realCols.size, stop) ?: return null
        val out = DoubleArray(origCount)
        for (i in realCols.indices) {
            val step = scaled.reals[i]
            if (!step.isFinite()) return null
            out[realCols[i]] = step
        }
        for (i in intCols.indices) {
            val step = scaled.integers[i].toDouble()
            if (!step.isFinite() || abs(step) >= INTEGRAL_DOUBLE_LIMIT) return null
            out[intCols[i]] = step
        }
        return out
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun probeLinearizedCone(
        sample: Sample,
        base: LinearSourceWitness,
        holdLarger: Boolean,
        stop: ExecutionControl,
    ): CheckedQuadraticSourceRay? {
        val obj = linearized.objective ?: return null
        val falls = allowedFall.copyOf()
        val rises = allowedRise.copyOf()
        fun hold(col: Int) {
            if (col in 0 until totalCount) {
                falls[col] = false
                rises[col] = false
            }
        }
        fun moves(col: Int): Boolean = col in 0 until totalCount && (falls[col] || rises[col])

        val baseDoubles = DoubleArray(totalCount) { col ->
            base.evaluatedCoordinate(col)?.toDouble() ?: 0.0
        }
        val extraRows = ArrayList<ConeRow>()

        for (definition in quadratic.definitions) {
            if (stop.stoppedAfter()) return null
            val r = definition.result
            if (r >= totalCount) break
            when (definition) {
                is QuadraticSourceDefinition.Product -> {
                    val u = definition.left
                    val v = definition.right
                    val vu = baseDoubles[u]
                    val vv = baseDoubles[v]
                    if (!vu.isFinite() || !vv.isFinite()) {
                        hold(u)
                        hold(v)
                        hold(r)
                        continue
                    }
                    if (u == v) {
                        hold(u)
                        hold(r)
                        continue
                    }
                    if (moves(u) && moves(v)) {
                        hold(if ((abs(vu) >= abs(vv)) == holdLarger) u else v)
                    }
                    if (!moves(u) && !moves(v)) {
                        hold(r)
                    } else {
                        val cols = intArrayOf(r, u, v)
                        val coeffs = doubleArrayOf(-1.0, vv, vu)
                        extraRows.add(ConeRow(cols, coeffs, Relation.EQ))
                    }
                }
                is QuadraticSourceDefinition.Affine -> {
                    affineConeRow(definition)?.let { extraRows.add(it) } ?: hold(r)
                }
                else -> holdDefinition(definition, ::hold)
            }
        }
        holdNonPolynomialColumns(::hold)

        val costs = DoubleArray(totalCount)
        val sign = if (maximize) -1.0 else 1.0
        for (term in obj.termValues) {
            val c = term.coefficient.toDouble()
            if (!c.isFinite()) return null
            costs[term.column] += sign * c
        }
        if ((0 until totalCount).none { col ->
                (costs[col] > 0.0 && falls[col]) || (costs[col] < 0.0 && rises[col])
            }
        ) {
            return null
        }

        val builder = LpBuilder()
        for (col in 0 until totalCount) {
            builder.addRealVar(
                lower = if (falls[col]) -1.0 else 0.0,
                upper = if (rises[col]) 1.0 else 0.0,
                cost = costs[col],
            )
        }
        for (row in extraRows) {
            builder.addRealRow(row.cols, row.coeffs, row.relation, 0.0)
        }
        val enforced = extractEnforcedHomogeneousRows(base, null, stop) ?: return null
        for (row in enforced) {
            builder.addRealRow(row.cols, row.coeffs, row.relation, 0.0)
        }

        val solved = solveConeLp(builder, stop) ?: return null
        if (solved.size < origCount) return null
        val cand = toNumericDirection(solved.copyOf(origCount), stop) ?: return null
        return confirm(sample, base, cand, stop)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun prepareCurvaturePlan(stop: ExecutionControl): CurvaturePlan? {
        if (curvaturePlanPrepared) return cachedCurvaturePlan
        val obj = linearized.objective ?: return null
        val prodByResult = HashMap<Int, QuadraticSourceDefinition.Product>()
        val linearColumns = BooleanArray(totalCount) { it < origCount }
        val held = BooleanArray(totalCount) { col -> col in linearized.binaryColumns }
        val affineRows = ArrayList<ConeRow>()

        fun hold(col: Int) {
            if (col in 0 until totalCount) held[col] = true
        }

        for (definition in quadratic.definitions) {
            if (stop.stoppedAfter()) return null
            val r = definition.result
            if (r >= totalCount) break
            when (definition) {
                is QuadraticSourceDefinition.Product -> prodByResult[r] = definition
                is QuadraticSourceDefinition.Affine -> {
                    if (definition.terms.all { it.column < totalCount && linearColumns[it.column] }) {
                        linearColumns[r] = true
                        affineConeRow(definition)?.let { affineRows.add(it) } ?: hold(r)
                    }
                }
                else -> holdDefinition(definition, ::hold)
            }
        }
        if (prodByResult.isEmpty()) {
            curvaturePlanPrepared = true
            cachedCurvaturePlan = null
            return null
        }
        holdNonPolynomialColumns(::hold)

        val sign = if (maximize) -1.0 else 1.0
        val objCost = DoubleArray(totalCount)
        for (term in obj.termValues) {
            val c = term.coefficient.toDouble()
            if (c.isFinite()) objCost[term.column] += sign * c
        }
        for (i in quadratic.definitions.lastIndex downTo 0) {
            val definition = quadratic.definitions[i]
            if (definition !is QuadraticSourceDefinition.Affine) continue
            val r = definition.result
            if (r >= totalCount) continue
            val cR = objCost[r]
            if (cR == 0.0) continue
            for (term in definition.terms) {
                if (term.column >= totalCount) continue
                val c = term.coefficient.toDouble()
                if (c.isFinite()) objCost[term.column] += cR * c
            }
        }

        val falls = BooleanArray(totalCount) { col -> linearColumns[col] && !held[col] && allowedFall[col] }
        val rises = BooleanArray(totalCount) { col -> linearColumns[col] && !held[col] && allowedRise[col] }

        val unitCandidates = LinkedHashSet<Pair<Int, Double>>()
        val targets = LinkedHashSet<CurvatureTarget>()
        for ((r, prod) in prodByResult) {
            if (stop.stoppedAfter()) return null
            val cost = objCost[r]
            if (cost == 0.0) continue
            val u = prod.left
            val v = prod.right
            if (u >= totalCount || v >= totalCount || !linearColumns[u] || !linearColumns[v]) continue
            if (u == v) {
                if (cost >= 0.0) continue
                if (rises[u]) {
                    if (u < origCount) unitCandidates.add(u to 1.0)
                    targets.add(CurvatureTarget(u, u, 1))
                }
                if (falls[u]) {
                    if (u < origCount) unitCandidates.add(u to -1.0)
                    targets.add(CurvatureTarget(u, u, -1))
                }
            } else {
                val wantSameSign = cost < 0.0
                if (wantSameSign) {
                    if (rises[u] && rises[v]) targets.add(CurvatureTarget(u, v, 1))
                    if (falls[u] && falls[v]) targets.add(CurvatureTarget(u, v, -1))
                } else {
                    if (rises[u] && falls[v]) targets.add(CurvatureTarget(u, v, 2))
                    if (falls[u] && rises[v]) targets.add(CurvatureTarget(u, v, -2))
                }
            }
        }
        val plan = if (unitCandidates.isEmpty() && targets.isEmpty()) {
            null
        } else {
            CurvaturePlan(linearColumns, falls, rises, affineRows, unitCandidates.toList(), targets.toList())
        }
        curvaturePlanPrepared = true
        cachedCurvaturePlan = plan
        return plan
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun probeQuadraticCurvature(
        sample: Sample,
        base: LinearSourceWitness,
        stop: ExecutionControl,
    ): CheckedQuadraticSourceRay? {
        val plan = prepareCurvaturePlan(stop) ?: return null

        // Fast zero-LP check: coordinate rays +/- e_u for negative-curvature squares.
        if (!unitRaysDone && !stop()) {
            for ((col, step) in plan.unitCandidates) {
                if (stop.stoppedAfter()) return null
                val dir = DoubleArray(origCount).also { it[col] = step }
                confirm(sample, base, dir, stop)?.let { return it }
            }
            if (!stop()) unitRaysDone = true
        }
        if (nextCurvatureIndex >= plan.targets.size || stop()) return null

        val enforced = extractEnforcedHomogeneousRows(base, plan.linearColumns, stop) ?: return null
        while (nextCurvatureIndex < plan.targets.size && !stop()) {
            val target = plan.targets[nextCurvatureIndex]
            val probeCosts = DoubleArray(totalCount)
            when (target.mode) {
                1 -> {
                    probeCosts[target.u] = -1.0
                    if (target.v != target.u) probeCosts[target.v] = -1.0
                }
                -1 -> {
                    probeCosts[target.u] = 1.0
                    if (target.v != target.u) probeCosts[target.v] = 1.0
                }
                2 -> {
                    probeCosts[target.u] = -1.0
                    probeCosts[target.v] = 1.0
                }
                -2 -> {
                    probeCosts[target.u] = 1.0
                    probeCosts[target.v] = -1.0
                }
            }
            val builder = LpBuilder()
            for (col in 0 until totalCount) {
                builder.addRealVar(
                    lower = if (plan.falls[col]) -1.0 else 0.0,
                    upper = if (plan.rises[col]) 1.0 else 0.0,
                    cost = probeCosts[col],
                )
            }
            for (row in plan.affineRows) {
                builder.addRealRow(row.cols, row.coeffs, row.relation, 0.0)
            }
            for (row in enforced) {
                builder.addRealRow(row.cols, row.coeffs, row.relation, 0.0)
            }
            val solved = solveConeLp(builder, stop)
            if (stop()) return null
            nextCurvatureIndex++
            if (solved == null || solved.size < origCount) continue
            val cand = toNumericDirection(solved.copyOf(origCount), stop) ?: continue
            confirm(sample, base, cand, stop)?.let { return it }
        }
        return null
    }

    private fun affineConeRow(definition: QuadraticSourceDefinition.Affine): ConeRow? {
        val cols = IntArray(definition.terms.size + 1)
        val coeffs = DoubleArray(definition.terms.size + 1)
        cols[0] = definition.result
        coeffs[0] = -1.0
        for ((i, term) in definition.terms.withIndex()) {
            val c = term.coefficient.toDouble()
            if (term.column >= totalCount || !c.isFinite()) return null
            cols[i + 1] = term.column
            coeffs[i + 1] = c
        }
        return ConeRow(cols, coeffs, Relation.EQ)
    }

    @Suppress("ReturnCount")
    private fun extractEnforcedHomogeneousRows(
        base: LinearSourceWitness,
        allowedColumns: BooleanArray?,
        stop: ExecutionControl,
    ): List<ConeRow>? {
        val rows = ArrayList<ConeRow>()
        for (row in linearized.rowValues) {
            if (stop.stoppedAfter()) return null
            val guard = row.indicator
            if (guard != null) {
                val guardVal = base.evaluatedCoordinate(guard.column) ?: return null
                val required = if (guard.whenOne) BigFraction.ONE else BigFraction.ZERO
                if (guardVal != required) continue
            }
            if (allowedColumns != null &&
                row.termValues.any { it.column >= totalCount || !allowedColumns[it.column] }
            ) {
                continue
            }
            val cols = IntArray(row.termValues.size)
            val coeffs = DoubleArray(row.termValues.size)
            for ((i, term) in row.termValues.withIndex()) {
                val c = term.coefficient.toDouble()
                if (!c.isFinite()) return null
                cols[i] = term.column
                coeffs[i] = c
            }
            val hasLo = row.lower != null
            val hasHi = row.upper != null
            val relation = when {
                hasLo && hasHi -> Relation.EQ
                hasLo -> Relation.GE
                hasHi -> Relation.LE
                else -> continue
            }
            rows.add(ConeRow(cols, coeffs, relation))
        }
        return rows
    }

    @Suppress("ReturnCount")
    private fun solveConeLp(builder: LpBuilder, stop: ExecutionControl): DoubleArray? {
        val model = builder.build(Sense.MINIMIZE)
        val feasibilityTolerance = policy.simplexFeasibilityTolerance()
        val result = newLpSolver(
            model,
            cancellation = stop,
            numericalDeductions = true,
            feasibilityTolerance = feasibilityTolerance,
            tuning = lpTuning.engine,
        ).use { solver ->
            val solved = solver.solve()
            stop.charge(solver.lastMetrics.workOps)
            solved
        } ?: return null
        if (!result.optimal || !result.objective.isFinite() || result.objective >= 0.0) return null
        return result.primal
    }

    private fun holdNonPolynomialColumns(hold: (Int) -> Unit) {
        for (extension in linearized.extensions) holdExtension(extension, hold)
        for (function in quadratic.functions) holdFunction(function, hold)
        for (fr in quadratic.functionResults) {
            hold(fr.result)
            hold(fr.expected)
        }
    }

    private class ConeRow(val cols: IntArray, val coeffs: DoubleArray, val relation: Relation)

    private data class CurvatureTarget(val u: Int, val v: Int, val mode: Int)

    private class CurvaturePlan(
        val linearColumns: BooleanArray,
        val falls: BooleanArray,
        val rises: BooleanArray,
        val affineRows: List<ConeRow>,
        val unitCandidates: List<Pair<Int, Double>>,
        val targets: List<CurvatureTarget>,
    )
}

private fun holdDefinition(definition: QuadraticSourceDefinition, hold: (Int) -> Unit) {
    hold(definition.result)
    when (definition) {
        is QuadraticSourceDefinition.Product -> {
            hold(definition.left)
            hold(definition.right)
        }
        is QuadraticSourceDefinition.Affine -> definition.terms.forEach { hold(it.column) }
        is QuadraticSourceDefinition.PrincipalRoot -> hold(definition.radicand)
        is QuadraticSourceDefinition.Reciprocal -> hold(definition.argument)
        is QuadraticSourceDefinition.Exponential -> hold(definition.argument)
        is QuadraticSourceDefinition.Logarithm -> hold(definition.argument)
        is QuadraticSourceDefinition.Circular -> hold(definition.argument)
        is QuadraticSourceDefinition.Elementary -> hold(definition.argument)
        is QuadraticSourceDefinition.Atan2 -> {
            hold(definition.ordinate)
            hold(definition.abscissa)
            definition.negativeZeroOrdinate?.let(hold)
            definition.negativeZeroAbscissa?.let(hold)
        }
        is QuadraticSourceDefinition.Selection -> {
            hold(definition.whenTrue)
            hold(definition.whenFalse)
            holdLogical(definition.condition, hold)
        }
        is QuadraticSourceDefinition.Extremum -> definition.operands.forEach(hold)
    }
}

private fun holdExtension(extension: LinearSourceExtension, hold: (Int) -> Unit) {
    when (extension) {
        is LinearSourceExtension.OrderedSet -> extension.columns.forEach(hold)
        is LinearSourceExtension.SemiRange -> hold(extension.column)
        is LinearSourceExtension.Complementarity -> {
            hold(extension.column)
            hold(extension.body)
        }
        is LinearSourceExtension.Logical -> holdLogical(extension, hold)
        is LinearSourceExtension.Extremum -> {
            hold(extension.result)
            extension.operands.forEach { hold(it.column) }
        }
        is LinearSourceExtension.BooleanFold -> {
            hold(extension.result)
            extension.operands.forEach(hold)
        }
        is LinearSourceExtension.AbsoluteSum -> {
            hold(extension.result)
            extension.operands.forEach(hold)
        }
        is LinearSourceExtension.NonzeroCount -> {
            hold(extension.result)
            extension.operands.forEach(hold)
        }
        is LinearSourceExtension.Piecewise -> {
            hold(extension.input)
            hold(extension.result)
        }
    }
}

private fun holdFunction(function: SourceNumericalFunction, hold: (Int) -> Unit) {
    hold(function.result)
    hold(function.expected)
    when (function) {
        is SourceEuclideanNorm -> function.inputs.forEach(hold)
        is SourcePolynomialFunction -> function.input?.let(hold)
        is SourceRationalPower -> hold(function.input)
        is SourceExponentialFunction -> hold(function.input)
        is SourceLogarithmFunction -> hold(function.input)
        is SourceLogisticFunction -> hold(function.input)
        is SourceCircularFunction -> hold(function.input)
    }
}

private fun holdLogical(condition: LinearSourceExtension.Logical, hold: (Int) -> Unit) {
    for (node in condition.nodes) {
        when (node) {
            is LinearSourcePredicate.Comparison -> node.difference.terms.forEach { hold(it.column) }
            is LinearSourcePredicate.Distinct -> node.operands.forEach { a -> a.terms.forEach { hold(it.column) } }
            is LinearSourcePredicate.Fixed,
            is LinearSourcePredicate.Not,
            is LinearSourcePredicate.Junction,
            -> Unit
        }
    }
}
