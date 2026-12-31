package com.eignex.klause.bnb

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.ProductChoices
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.NonlinearOperator
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.ToleranceRowScale
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.absoluteRowSlack
import com.eignex.klause.ir.mapBounds
import com.eignex.klause.ir.toNonlinearOperator
import com.eignex.klause.lowering.LinearSourceView
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.STRICT_MARGIN_SLACK_FRACTION
import com.eignex.klause.solver.validation.capturedSourceSlack
import com.eignex.klause.solver.validation.marginRow
import com.eignex.klause.solver.validation.statesStrictMargin
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.solver.validation.strictRowMargin
import com.eignex.klause.util.CircularFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.klause.util.toLongOrNull
import com.eignex.klause.util.toOutwardLowerDouble
import com.eignex.klause.util.toOutwardUpperDouble
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import kotlin.math.abs
import kotlin.math.round

internal data class SpatialBnbGraphBuild(
    val graph: SpatialExpressionGraph,
    val boolOffset: Int,
    val intOffset: Int,
    val realOffset: Int,
    val sourceBoolCount: Int,
    val sourceIntCount: Int,
    val sourceRealCount: Int,
) {
    fun toSample(point: DoubleArray, integralityTolerance: Double): Sample? {
        val bools = BooleanArray(sourceBoolCount) { b ->
            val v = point[boolOffset + b]
            if (!v.isFinite()) return null
            v >= 0.5
        }
        val ints = LongArray(sourceIntCount) { i ->
            val v = point[intOffset + i]
            if (!v.isFinite()) return null
            val r = round(v)
            if (abs(v - r) > integralityTolerance) return null
            r.toLongOrNull() ?: return null
        }
        val reals = DoubleArray(sourceRealCount) { r ->
            val v = point[realOffset + r]
            if (!v.isFinite()) return null
            v
        }
        val reconstructed = if (graph.eliminatedLinearDefs.isNotEmpty() || graph.eliminatedProducts.isNotEmpty()) {
            point.copyOf(graph.numColumns)
        } else {
            null
        }
        if (reconstructed != null) {
            for ((colA, colB, colW) in graph.eliminatedProducts) {
                val prod = reconstructed[colA] * reconstructed[colB]
                if (!prod.isFinite()) return null
                reconstructed[colW] = prod
                val realIdx = colW - realOffset
                if (realIdx in 0 until sourceRealCount) reals[realIdx] = prod
            }
            for (idx in graph.eliminatedLinearDefs.indices.reversed()) {
                val def = graph.eliminatedLinearDefs[idx]
                var v = def.constant
                for (k in def.columns.indices) v += def.coefficients[k] * reconstructed[def.columns[k]]
                if (!v.isFinite()) return null
                reconstructed[def.targetColumn] = v
                val realIdx = def.targetColumn - realOffset
                if (realIdx in 0 until sourceRealCount) reals[realIdx] = v
            }
        }
        return Sample(bools, ints, reals)
    }

    fun withNumericalQuadraticReformulation(
        stop: ExecutionControl,
        maxEigenDim: Int,
        hasOperatorSlack: Boolean = false,
    ): SpatialBnbGraphBuild {
        val next = reformulateNumericalQuadratics(graph, stop, maxEigenDim, hasOperatorSlack)
        return if (next === graph) this else copy(graph = next)
    }

    // Discrete columns at their nearest integers, with operator results recomputed from them.
    fun roundedPoint(point: DoubleArray, stop: ExecutionControl): DoubleArray? {
        val rounded = point.copyOf(graph.numColumns)
        for (column in rounded.indices) {
            if (!rounded[column].isFinite()) return null
            if (graph.columns[column].kind != BnbColumnKind.REAL) rounded[column] = round(rounded[column])
        }
        return graph.repairForwardNumerical(rounded, stop)
    }
}

/**
 * Builds a unified [SpatialExpressionGraph] directly from a factor [Problem] and, when a linear source
 * is given, the nonlinear definitions of its [LinearSourceView] and [QuadraticSourceProblem], with the real
 * columns of its function results (exponentials, logarithms, logistics, circulars, atan2, products, powers,
 * roots, extrema), so Boolean, integer, and nonlinear real coordinates are searched together in [BnbEngine].
 */
internal sealed interface SpatialBnbGraphResult {
    data class Ready(val build: SpatialBnbGraphBuild) : SpatialBnbGraphResult
    data object Infeasible : SpatialBnbGraphResult
    data object Unsupported : SpatialBnbGraphResult
}

internal object SpatialBnbGraphBuilder {

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    fun build(
        problem: Problem,
        objective: LinearObjective?,
        maximize: Boolean,
        assumptions: Assumptions,
        view: LinearSourceView?,
        quadratic: QuadraticSourceProblem?,
        functionReals: List<Pair<Int, Int>>?,
        stop: ExecutionControl = ExecutionControl.Never,
        toleranceSource: Problem = problem,
        sourceFactorIds: IntArray? = null,
        retainedCoordinates: VarRemap? = null,
        hasCoordinateRebuilds: Boolean = false,
    ): SpatialBnbGraphResult {
        val boolCount = problem.numBoolVars
        val intCount = problem.numIntVars
        val realCount = problem.numRealVars
        val sourceFactorCount = toleranceSource.numFactors
        val boolOffset = 0
        val intOffset = boolCount
        val realOffset = boolCount + intCount
        val tolerancePolicy = toleranceSource.semantics.effective.feasibilityTolerance?.takeUnless { it.isExact }
        val toleranceScope = if (tolerancePolicy != null && view == null) {
            RealToleranceScope.of(toleranceSource)
        } else {
            null
        }
        val toleranceRowScale = if (tolerancePolicy != null && view == null) {
            toleranceSource.toleranceRowScale(stop) ?: return SpatialBnbGraphResult.Unsupported
        } else {
            null
        }
        val quadraticRowScale = if (tolerancePolicy != null && view != null) {
            view.source.toleranceRowScale(stop) ?: return SpatialBnbGraphResult.Unsupported
        } else {
            null
        }
        var problemRowScaleComputed = false
        var cachedProblemRowScale: ToleranceRowScale? = null
        fun problemRowScale(): ToleranceRowScale? {
            if (!problemRowScaleComputed) {
                problemRowScaleComputed = true
                cachedProblemRowScale = if (tolerancePolicy != null) problem.toleranceRowScale(stop) else null
            }
            return cachedProblemRowScale
        }
        val policyAbs = tolerancePolicy?.absolute?.fraction()
            ?: BigFraction.ZERO
        val policyRel = tolerancePolicy?.relative?.fraction()
            ?: BigFraction.ZERO

        val columns = ArrayList<SpatialColumnSpec>(boolCount + intCount + realCount)
        for (b in 0 until boolCount) {
            val pinned = assumptions.boolValueOrNull(b)
            val lo = if (pinned == true) 1.0 else 0.0
            val hi = if (pinned == false) 0.0 else 1.0
            columns.add(
                SpatialColumnSpec(
                    name = "b$b",
                    kind = BnbColumnKind.BOOLEAN,
                    lower = lo,
                    upper = hi,
                    exactLower = if (pinned == true) BigFraction.ONE else BigFraction.ZERO,
                    exactUpper = if (pinned == false) BigFraction.ZERO else BigFraction.ONE,
                    boolVarId = b,
                ),
            )
        }
        for (i in 0 until intCount) {
            val pinned = assumptions.intValueOrNull(i)
            val hasLo = problem.intBounds.hasLower(i)
            val hasHi = problem.intBounds.hasUpper(i)
            val loLong = pinned ?: if (hasLo) problem.intBounds.lower(i) else null
            val hiLong = pinned ?: if (hasHi) problem.intBounds.upper(i) else null
            if (loLong != null && hiLong != null && loLong > hiLong) return SpatialBnbGraphResult.Infeasible
            columns.add(
                SpatialColumnSpec(
                    name = "i$i",
                    kind = BnbColumnKind.INTEGER,
                    lower = loLong?.toDouble() ?: Double.NEGATIVE_INFINITY,
                    upper = hiLong?.toDouble() ?: Double.POSITIVE_INFINITY,
                    exactLower = loLong?.let { BigFraction.ofLong(it) },
                    exactUpper = hiLong?.let { BigFraction.ofLong(it) },
                    intVarId = i,
                ),
            )
        }
        for (r in 0 until realCount) {
            val lo = problem.realLower[r]
            val hi = problem.realUpper[r]
            if (lo > hi) return SpatialBnbGraphResult.Infeasible
            val exactLo = lo.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) }
            val exactHi = hi.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) }
            columns.add(
                SpatialColumnSpec(
                    name = "r$r",
                    kind = BnbColumnKind.REAL,
                    lower = lo,
                    upper = hi,
                    exactLower = exactLo,
                    exactUpper = exactHi,
                ),
            )
        }

        val linearRows = ArrayList<SpatialLinearRow>()
        val guardedRows = ArrayList<SpatialGuardedRow>()
        val ops = ArrayList<SpatialOpNode>()

        fun addOp(
            operator: NonlinearOperator,
            arguments: IntArray,
            result: Int,
            readsSlack: Boolean = true,
            quotientDivisorArg: Int = -1,
        ) {
            ops += SpatialOpNode(ops.size, operator, arguments, result, readsSlack, quotientDivisorArg)
        }

        fun termColumn(ref: Int): Int? = when {
            Term.isBool(ref) && Lit.isPositive(Term.lit(ref)) -> boolOffset + Lit.variable(Term.lit(ref))
            Term.isInt(ref) -> intOffset + Term.intVar(ref)
            Term.isReal(ref) -> realOffset + Term.realVar(ref)
            else -> null
        }

        fun retainedTermColumn(ref: Int): Int? {
            if (hasCoordinateRebuilds && !Term.isReal(ref)) {
                val map = retainedCoordinates ?: return null
                if (Term.isInt(ref)) {
                    val id = Term.intVar(ref)
                    if (id !in 0 until map.intCount || map.int(id) < 0) return null
                } else if (Term.isBool(ref)) {
                    val id = Lit.variable(Term.lit(ref))
                    if (id !in 0 until map.boolCount || map.bool(id) < 0) return null
                }
            }
            return termColumn(ref)
        }

        fun powerColumn(coordinate: Power.Coordinate): Int = when (coordinate) {
            is Power.Coordinate.Integer -> intOffset + coordinate.id.index
            is Power.Coordinate.Real -> realOffset + coordinate.id.index
        }

        fun addAuxBool(): Int {
            val id = columns.size
            columns.add(
                SpatialColumnSpec(
                    name = "_aux_b$id",
                    kind = BnbColumnKind.BOOLEAN,
                    lower = 0.0,
                    upper = 1.0,
                    exactLower = BigFraction.ZERO,
                    exactUpper = BigFraction.ONE,
                ),
            )
            return id
        }

        fun selectMember(
            variable: Int,
            count: Int,
            valueAt: (Int) -> Double,
            choices: ProductChoices? = null,
            selected: Int? = null,
        ): Boolean {
            val policy = tolerancePolicy?.takeUnless { toleranceScope?.isExact(variable) == true }
            val selectors = linkedMapOf<Double, Int>()
            for (index in 0 until count) {
                if (stop.stoppedAfter()) return false
                val value = valueAt(index)
                val selector = if (count == 1 && choices?.hasGuards != true) null else
                    selectors.getOrPut(value) { addAuxBool() }
                if (choices?.hasGuards == true) {
                    val literal = choices.literalAt(index)
                    val positive = Lit.isPositive(literal)
                    val rhs = if (positive) 0.0 else 1.0
                    linearRows += SpatialLinearRow(
                        intArrayOf(checkNotNull(selector), boolOffset + Lit.variable(literal)),
                        doubleArrayOf(1.0, if (positive) -1.0 else 1.0), lower = rhs, upper = rhs,
                    )
                }
                if (index > 0 && value == valueAt(index - 1)) continue
                fun enforce(row: SpatialLinearRow) {
                    if (selector == null) linearRows += row
                    else guardedRows += SpatialGuardedRow(selector, true, row)
                }
                // Membership reads the declaration slack of the chosen value, independent of the operand.
                val slack = capturedSourceSlack(policy, checkNotNull(BigFraction.ofDouble(value)))
                enforce(SpatialLinearRow(intArrayOf(realOffset + variable), doubleArrayOf(1.0),
                    lower = value, upper = value, readsSlack = !slack.isZero, exactRowAbsTol = slack))
                if (selected != null) {
                    enforce(SpatialLinearRow(intArrayOf(selected), doubleArrayOf(1.0), lower = value, upper = value))
                }
            }
            if (selectors.isNotEmpty()) {
                linearRows += SpatialLinearRow(selectors.values.toIntArray(), DoubleArray(selectors.size) { 1.0 },
                    lower = 1.0, upper = 1.0)
            }
            return true
        }

        // One selector per admitted index. Constant entries need only their selected sum, whose relaxation is the hull
        // of the array; variable entries hold as guarded equalities.
        fun selectEntry(factor: Element): SpatialBnbGraphResult? {
            val reads = tolerancePolicy != null && toleranceScope?.isExact(factor.result) == false
            val rowAbs = if (reads) policyAbs else BigFraction.ZERO
            val rowRel = if (reads) policyRel else BigFraction.ZERO
            val index = intOffset + factor.idx
            val result = realOffset + factor.result
            val selectors = IntArrayList()
            val positions = IntArrayList()
            for (position in 0 until factor.size) {
                if (stop.stoppedAfter()) return SpatialBnbGraphResult.Unsupported
                val value = position.toDouble() + factor.indexOffset
                if (value < columns[index].lower || value > columns[index].upper) continue
                val selector = addAuxBool()
                selectors.add(selector)
                positions.add(position)
                if (factor.arrIsVars && factor.realEntries[position] != factor.result) {
                    guardedRows += SpatialGuardedRow(selector, true, SpatialLinearRow(
                        intArrayOf(result, realOffset + factor.realEntries[position]), doubleArrayOf(1.0, -1.0),
                        lower = 0.0, upper = 0.0, readsSlack = reads,
                        exactRowAbsTol = rowAbs, exactRowRelTol = rowRel,
                    ))
                }
            }
            if (selectors.isEmpty()) return SpatialBnbGraphResult.Infeasible
            val chosen = selectors.toIntArray()
            linearRows += SpatialLinearRow(chosen, DoubleArray(chosen.size) { 1.0 }, lower = 1.0, upper = 1.0)
            val indices = DoubleArray(chosen.size) { positions[it].toDouble() + factor.indexOffset }
            linearRows += SpatialLinearRow(chosen + index, indices + -1.0, lower = 0.0, upper = 0.0)
            if (!factor.arrIsVars) {
                val constants = DoubleArray(chosen.size) { factor.realConstants[positions[it]] }
                linearRows += SpatialLinearRow(chosen + result, constants + -1.0,
                    lower = 0.0, upper = 0.0, readsSlack = reads, exactRowAbsTol = rowAbs, exactRowRelTol = rowRel)
            }
            return null
        }

        val strictMargin = problem.semantics.effective.feasibilityTolerance.strictMargin()
        for ((factorIdx, factor) in problem.factors.withIndex()) {
            val origIdx = if (sourceFactorIds != null) sourceFactorIds[factorIdx] else factorIdx
            when (factor) {
                is Linear -> {
                    val isStrictMargin = factor.statesStrictMargin(strictMargin)
                    val rowStrictMargin = if (!strictMargin.isZero && factor.realVars.isNotEmpty()) {
                        val marginScale = if (origIdx >= 0) toleranceRowScale else problemRowScale()
                        val marginIdx = if (origIdx >= 0) origIdx else factorIdx
                        strictRowMargin(strictMargin, marginScale, marginIdx)
                    } else BigFraction.ZERO
                    val effective = if (isStrictMargin) factor.marginRow(rowStrictMargin) else factor
                    val quadraticRowIdx = if (view != null && origIdx >= 0) view.sourceRowIndex(origIdx) else -1
                    val readsRowSlack = if (view != null) {
                        tolerancePolicy != null && !isStrictMargin && (if (origIdx >= 0) quadraticRowIdx >= 0 else true)
                    } else {
                        val inScope = if (origIdx >= 0) {
                            origIdx < sourceFactorCount &&
                                factor.variables.reals.isNotEmpty() &&
                                factor.variables.reals[0] < toleranceSource.numRealVars &&
                                toleranceScope?.isExact(factor.variables.reals[0]) == false
                        } else {
                            factor.variables.reals.isNotEmpty() &&
                                factor.variables.reals.all {
                                    it < toleranceSource.numRealVars && toleranceScope?.isExact(it) == false
                                }
                        }
                        tolerancePolicy != null && toleranceScope != null && !isStrictMargin && inScope
                    }
                    val rowAbs = if (!readsRowSlack) {
                        BigFraction.ZERO
                    } else if (view != null) {
                        if (origIdx >= 0) {
                            val scale = requireNotNull(quadraticRowScale)
                            val sourceAbs = if (quadraticRowIdx < view.source.rowValues.size) {
                                scale.absoluteSlack(policyAbs, scale.exponent(quadraticRowIdx))
                            } else {
                                policyAbs
                            }
                            val denomScale = view.sourceRowScale(origIdx)
                            if (denomScale == BIG_ONE || sourceAbs.isZero) {
                                sourceAbs
                            } else {
                                sourceAbs * BigFraction.ofInteger(denomScale)
                            }
                        } else {
                            val pScale = problemRowScale()
                            if (stop()) return SpatialBnbGraphResult.Unsupported
                            val exp = minOf(0, pScale?.exponent(factorIdx, 0) ?: 0)
                            absoluteRowSlack(policyAbs, exp)
                        }
                    } else {
                        val rowCount = (factor.linearForm?.rows?.size ?: 1).coerceAtLeast(1)
                        val scale = if (origIdx >= 0) toleranceRowScale else problemRowScale()
                        if (origIdx < 0 && stop()) return SpatialBnbGraphResult.Unsupported
                        val scaleIdx = if (origIdx >= 0) origIdx else factorIdx
                        var minExp = scale?.exponent(scaleIdx, 0) ?: 0
                        for (pos in 1 until rowCount) {
                            minExp = minOf(minExp, scale?.exponent(scaleIdx, pos) ?: 0)
                        }
                        absoluteRowSlack(policyAbs, minExp)
                    }
                    if (!readsRowSlack && !isStrictMargin &&
                        effective.reification == Linear.Reification.NONE && effective.size == 1
                    ) {
                        when (tryFoldUnconditionalBound(
                            effective, boolOffset, intOffset, realOffset, columns,
                            canRefuteCrossed = tolerancePolicy == null,
                        )) {
                            BoundFoldOutcome.FOLDED -> continue
                            BoundFoldOutcome.INFEASIBLE -> return SpatialBnbGraphResult.Infeasible
                            BoundFoldOutcome.RETAIN -> Unit
                        }
                    }
                    val cappedStrictAbs = if (isStrictMargin && !rowStrictMargin.isZero) {
                        val cap = rowStrictMargin * STRICT_MARGIN_SLACK_FRACTION
                        if (policyRel.isZero && !policyAbs.isZero) {
                            val rowScale = if (origIdx >= 0) toleranceRowScale else problemRowScale()
                            val scaleIdx = if (origIdx >= 0) origIdx else factorIdx
                            val uncapped = absoluteRowSlack(policyAbs, rowScale?.exponent(scaleIdx, 0) ?: 0)
                            if (uncapped < cap) uncapped else cap
                        } else {
                            cap
                        }
                    } else null
                    val emitSlack = readsRowSlack || cappedStrictAbs != null
                    val emitAbs = cappedStrictAbs ?: rowAbs
                    val emitRel = if (cappedStrictAbs != null || !readsRowSlack) BigFraction.ZERO else policyRel
                    if (!emitLinearFactor(
                            effective, boolOffset, intOffset, realOffset,
                            emitSlack, emitAbs, emitRel,
                            if (isStrictMargin) BigFraction.ZERO else rowStrictMargin,
                            ::addAuxBool, linearRows, guardedRows,
                        )
                    ) {
                        return SpatialBnbGraphResult.Unsupported
                    }
                }
                is Clause -> {
                    // Clause l_1 v ... v l_k <=> sum_{pos} b_i + sum_{neg} (1 - b_j) >= 1.
                    val lits = factor.literals
                    if (lits.isEmpty()) return SpatialBnbGraphResult.Infeasible
                    val cCols = IntArray(lits.size)
                    val cCoeffs = DoubleArray(lits.size)
                    val cExact = ArrayList<BigFraction>(lits.size)
                    var negCount = 0L
                    for (k in lits.indices) {
                        val lit = lits[k]
                        cCols[k] = boolOffset + Lit.variable(lit)
                        if (Lit.isPositive(lit)) {
                            cCoeffs[k] = 1.0
                            cExact.add(BigFraction.ONE)
                        } else {
                            cCoeffs[k] = -1.0
                            cExact.add(BigFraction.MINUS_ONE)
                            negCount++
                        }
                    }
                    val rhs = 1L - negCount
                    linearRows.add(
                        SpatialLinearRow(
                            columns = cCols,
                            coefficients = cCoeffs,
                            exactCoefficients = cExact,
                            lower = rhs.toDouble(),
                            upper = Double.POSITIVE_INFINITY,
                            exactLower = BigFraction.ofLong(rhs),
                            exactUpper = null,
                        ),
                    )
                }
                is RealFiniteDomain -> {
                    if (factor.size == 0) return SpatialBnbGraphResult.Infeasible
                    if (!selectMember(factor.variable, factor.size, factor::valueAt)) {
                        return SpatialBnbGraphResult.Unsupported
                    }
                }
                is Element -> if (factor.isReal) selectEntry(factor)?.let { return it }
                is Product -> {
                    val choices = factor.finiteChoices
                    if (choices != null) {
                        if (choices.size == 0) return SpatialBnbGraphResult.Infeasible
                        // The product uses the member itself, even when the operand lies elsewhere in its band.
                        val member = columns.size
                        columns += SpatialColumnSpec("_member_$member", BnbColumnKind.REAL,
                            choices.valueAt(0), choices.valueAt(choices.size - 1))
                        if (!selectMember(choices.operand, choices.size, choices::valueAt, choices, member)) {
                            return SpatialBnbGraphResult.Unsupported
                        }
                        val other = if (choices.operand == factor.a) factor.b else factor.a
                        val divArg = if (!factor.quotientTolerance) -1 else if (choices.operand == factor.a) 0 else 1
                        addOp(
                            NonlinearOperator.Product,
                            intArrayOf(member, realOffset + other),
                            realOffset + factor.result,
                            quotientDivisorArg = divArg,
                        )
                        continue
                    }
                    val colA = termColumn(factor.aRef) ?: return SpatialBnbGraphResult.Unsupported
                    val colB = termColumn(factor.bRef) ?: return SpatialBnbGraphResult.Unsupported
                    val colR = termColumn(factor.resultRef) ?: return SpatialBnbGraphResult.Unsupported
                    val opReadsSlack = origIdx in 0 until sourceFactorCount
                    if (factor.quotientTolerance) {
                        val rowReadsSlack = tolerancePolicy != null && opReadsSlack &&
                            (toleranceScope == null ||
                                (factor.result < toleranceSource.numRealVars &&
                                    !toleranceScope.isExact(factor.result)))
                        if (tryEmitQuotientLinearRow(
                                colA, colB, colR, columns, rowReadsSlack, policyAbs, policyRel, linearRows,
                            )
                        ) {
                            continue
                        }
                    }
                    val divArg = if (factor.quotientTolerance) 0 else -1
                    if (colA == colB && !opReadsSlack && columns[colA].isBinary) {
                        linearRows += SpatialLinearRow(
                            columns = intArrayOf(colR, colA),
                            coefficients = doubleArrayOf(1.0, -1.0),
                            exactCoefficients = listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                            lower = 0.0,
                            upper = 0.0,
                            exactLower = BigFraction.ZERO,
                            exactUpper = BigFraction.ZERO,
                        )
                    } else if (colA == colB) {
                        addOp(NonlinearOperator.Square, intArrayOf(colA), colR, opReadsSlack, divArg)
                    } else {
                        addOp(NonlinearOperator.Product, intArrayOf(colA, colB), colR, opReadsSlack, divArg)
                    }
                }
                is Power -> {
                    val op = if (factor.exponent == 2) NonlinearOperator.Square
                    else NonlinearOperator.IntPower(factor.exponent)
                    addOp(op, intArrayOf(powerColumn(factor.base)), powerColumn(factor.result))
                }
                is RealFunction -> {
                    val argCols = IntArray(factor.arguments.size) { realOffset + factor.arguments[it] }
                    addOp(factor.toNonlinearOperator(), argCols, realOffset + factor.result)
                }
                is Abs -> {
                    val coords = factor.storage as? com.eignex.klause.factor.arithmetic.AbsStorage.Coordinates
                    if (coords != null) {
                        val xCol = if (coords.isReal) realOffset + coords.operand else intOffset + coords.operand
                        val yCol = if (coords.isReal) realOffset + coords.result else intOffset + coords.result
                        addOp(NonlinearOperator.Abs, intArrayOf(xCol), yCol)
                    } else if (factor.variables.reals.isNotEmpty()) {
                        return SpatialBnbGraphResult.Unsupported
                    }
                }
                is ArrayMinMax -> {
                    if (factor.isReal) {
                        val operands = IntArray(factor.xs.size) { realOffset + factor.xs[it] }
                        val argCols = factor.realConstant?.let { value ->
                            val id = columns.size
                            val exact = checkNotNull(BigFraction.ofDouble(value))
                            columns.add(
                                SpatialColumnSpec(
                                    name = "_extremum_$id", kind = BnbColumnKind.REAL,
                                    lower = value, upper = value, exactLower = exact, exactUpper = exact,
                                ),
                            )
                            operands + id
                        } ?: operands
                        val resCol = realOffset + factor.result
                        val op = if (factor.max) NonlinearOperator.Maximum(argCols.size)
                        else NonlinearOperator.Minimum(argCols.size)
                        addOp(op, argCols, resCol)
                    } else {
                        // Integer ArrayMinMax stays enforced by CP PropagationSession; add valid LP inequalities.
                        val resCol = intOffset + factor.result
                        for (v in factor.xs) {
                            // The maximum lies above every operand and the minimum below.
                            linearRows += SpatialLinearRow(
                                intArrayOf(resCol, intOffset + v),
                                doubleArrayOf(1.0, -1.0),
                                listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                                lower = if (factor.max) 0.0 else Double.NEGATIVE_INFINITY,
                                upper = if (factor.max) Double.POSITIVE_INFINITY else 0.0,
                            )
                        }
                    }
                }
                else -> {
                    // Finite-only factors (e.g. Cardinality, AllDifferent, Table, etc.) are enforced by
                    // the LCA-synced CP PropagationSession; if a non-handled factor touches real columns, decline.
                    if (factor.variables.reals.isNotEmpty()) return SpatialBnbGraphResult.Unsupported
                }
            }
        }

        // Attach nonlinear analytic operators from the linear source.
        if (view != null) {
            for (expDef in view.exponentialCoordinates) {
                addOp(NonlinearOperator.Exp, intArrayOf(realOffset + expDef.argument), realOffset + expDef.result)
            }
            for (circDef in view.circularCoordinates) {
                val op = when (circDef.function) {
                    CircularFunction.SIN -> NonlinearOperator.Sin
                    CircularFunction.COS -> NonlinearOperator.Cos
                    CircularFunction.TAN -> NonlinearOperator.Tan
                    CircularFunction.ASIN -> NonlinearOperator.Asin
                    CircularFunction.ACOS -> NonlinearOperator.Acos
                    CircularFunction.ATAN -> NonlinearOperator.Atan
                }
                addOp(op, intArrayOf(realOffset + circDef.argument), realOffset + circDef.result)
            }

            // Null while the bounds leave the zero's sign open.
            fun negativeZero(flag: Int?): Boolean? = when {
                flag == null -> false
                problem.realLower[flag] > 0.5 -> true
                problem.realUpper[flag] < 0.5 -> false
                else -> null
            }
            for (angDef in view.atan2Coordinates) {
                addOp(
                    NonlinearOperator.Atan2(
                        negativeZeroOrdinate = negativeZero(angDef.negativeZeroOrdinate),
                        negativeZeroAbscissa = negativeZero(angDef.negativeZeroAbscissa),
                    ),
                    intArrayOf(realOffset + angDef.ordinate, realOffset + angDef.abscissa),
                    realOffset + angDef.result,
                )
            }
            for (elemDef in view.elementaryCoordinates) {
                addOp(elemDef.function.toNonlinearOperator(), intArrayOf(realOffset + elemDef.argument),
                    realOffset + elemDef.result)
            }
            // Add direct Logistic / EuclideanNorm operators when present on the quadratic source
            // so FBBT and S-curve estimators tighten them directly without waiting for auxiliary chains.
            val expectedByResult = functionReals.orEmpty().toMap()
            val terms = view.columns

            fun resultColumn(result: Int, expected: Int): Int? {
                val term = terms[result]
                val real = if (Term.isReal(term)) expectedByResult[Term.realVar(term)] else null
                return if (real != null) realOffset + real
                else if (expected in terms.indices) retainedTermColumn(terms[expected])
                else null
            }
            for (fn in quadratic?.functions.orEmpty()) {
                when (fn) {
                    is com.eignex.klause.ir.SourceLogisticFunction -> {
                        if (fn.input !in terms.indices || fn.result !in terms.indices) continue
                        val inCol = retainedTermColumn(terms[fn.input]) ?: continue
                        val outCol = resultColumn(fn.result, fn.expected)
                        if (outCol != null) addOp(NonlinearOperator.Logistic, intArrayOf(inCol), outCol)
                    }
                    is com.eignex.klause.ir.SourceEuclideanNorm -> {
                        if (fn.result !in terms.indices || fn.inputs.any { it !in terms.indices }) continue
                        val inCols = fn.inputs.mapNotNull { retainedTermColumn(terms[it]) }
                        val outCol = resultColumn(fn.result, fn.expected)
                        if (inCols.size == fn.inputs.size && inCols.isNotEmpty() && outCol != null) {
                            addOp(NonlinearOperator.EuclideanNorm(inCols.size), inCols.toIntArray(), outCol)
                        }
                    }
                    else -> Unit
                }
            }
        }

        val spatialObjective = objective?.let { obj ->
            val sign = if (maximize) -1.0 else 1.0
            val coeffs = DoubleArray(columns.size)
            for (b in 0 until minOf(boolCount, obj.boolWeightValues.size)) {
                coeffs[boolOffset + b] = sign * obj.boolWeightValues[b].toDouble()
            }
            for (i in 0 until minOf(intCount, obj.intCoefficientValues.size)) {
                coeffs[intOffset + i] = sign * obj.intCoefficientValues[i].toDouble()
            }
            for (r in 0 until minOf(realCount, obj.realCoefficientValues.size)) {
                coeffs[realOffset + r] = sign * obj.realCoefficientValues[r]
            }
            if (coeffs.any { !it.isFinite() }) return SpatialBnbGraphResult.Unsupported
            val constant = sign * obj.constant.toDouble()
            if (!constant.isFinite()) return SpatialBnbGraphResult.Unsupported
            SpatialObjective(coeffs, constant = constant)
        }

        val graph = SpatialExpressionGraph(
            columns = columns,
            linearRows = linearRows,
            ops = ops,
            objective = spatialObjective,
            guardedRows = guardedRows,
        )
        return SpatialBnbGraphResult.Ready(
            SpatialBnbGraphBuild(
                graph = graph,
                boolOffset = boolOffset,
                intOffset = intOffset,
                realOffset = realOffset,
                sourceBoolCount = boolCount,
                sourceIntCount = intCount,
                sourceRealCount = realCount,
            ),
        )
    }

    private enum class BoundFoldOutcome { FOLDED, INFEASIBLE, RETAIN }

    // Null for a binary64 value without an exact reading.
    private fun Linear.exactCoefficientAt(index: Int): BigFraction? = when (val storage = storage) {
        is LinearStorage.Int64 -> BigFraction.ofLong(storage.coefficients.at(index))
        is LinearStorage.Wide -> BigFraction.ofInteger(storage.coefficients.at(index))
        is LinearStorage.Float64 -> {
            val discrete = boolLits.size + vars.size
            if (index < discrete) storage.discreteCoefficients.exactAt(index)
            else storage.realCoefficients.exactAt(index - discrete)
        }
    }

    private fun Linear.exactAccepted(shift: BigFraction): LinearRowSet<BigFraction>? = when (val storage = storage) {
        is LinearStorage.Int64 -> storage.accepted.mapBounds { BigFraction.ofLong(it) - shift }
        is LinearStorage.Wide -> storage.accepted.mapBounds { BigFraction.ofInteger(it) - shift }
        is LinearStorage.Float64 ->
            storage.accepted.mapBounds { (BigFraction.ofDouble(it) ?: return null) - shift }
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun tryFoldUnconditionalBound(
        factor: Linear,
        boolOffset: Int,
        intOffset: Int,
        realOffset: Int,
        columns: MutableList<SpatialColumnSpec>,
        canRefuteCrossed: Boolean,
    ): BoundFoldOutcome {
        val coeff: BigFraction
        val col: Int
        var rhsShift = BigFraction.ZERO
        val rawCoeff = factor.exactCoefficientAt(0) ?: return BoundFoldOutcome.RETAIN
        when {
            factor.boolLits.isNotEmpty() -> {
                val lit = factor.boolLits[0]
                col = boolOffset + Lit.variable(lit)
                if (Lit.isPositive(lit)) {
                    coeff = rawCoeff
                } else {
                    rhsShift = rawCoeff
                    coeff = rawCoeff.negated()
                }
            }
            factor.vars.isNotEmpty() -> {
                col = intOffset + factor.vars[0]
                coeff = rawCoeff
            }
            factor.realVars.isNotEmpty() -> {
                col = realOffset + factor.realVars[0]
                coeff = rawCoeff
            }
            else -> return BoundFoldOutcome.RETAIN
        }
        if (coeff.isZero) return BoundFoldOutcome.RETAIN
        val accepted = factor.exactAccepted(rhsShift)
        val interval = accepted as? LinearRowSet.Interval ?: return BoundFoldOutcome.RETAIN
        val inv = coeff.reciprocal()
        val positive = coeff.signum() > 0
        var derivedLo = if (positive) interval.lower?.let { it * inv } else interval.upper?.let { it * inv }
        var derivedHi = if (positive) interval.upper?.let { it * inv } else interval.lower?.let { it * inv }
        var derivedLoStrict = if (positive) interval.lowerStrict else interval.upperStrict
        var derivedHiStrict = if (positive) interval.upperStrict else interval.lowerStrict
        val spec = columns[col]
        if (spec.kind != BnbColumnKind.REAL) {
            if (derivedLo != null) {
                val ceilInt = derivedLo.ceilInteger()
                val bumped = if (derivedLoStrict && derivedLo.isInteger) ceilInt + BIG_ONE else ceilInt
                derivedLo = BigFraction.ofInteger(bumped)
                derivedLoStrict = false
            }
            if (derivedHi != null) {
                val floorInt = derivedHi.floorInteger()
                val bumped = if (derivedHiStrict && derivedHi.isInteger) floorInt - BIG_ONE else floorInt
                derivedHi = BigFraction.ofInteger(bumped)
                derivedHiStrict = false
            }
        }
        var nextExactLo = spec.exactLower
        var nextLoStrict = spec.strictLower
        if (derivedLo != null) {
            val cmp = nextExactLo?.let { derivedLo.compareTo(it) } ?: 1
            if (cmp > 0 || (cmp == 0 && derivedLoStrict && !nextLoStrict)) {
                nextExactLo = derivedLo
                nextLoStrict = derivedLoStrict
            }
        }
        var nextExactHi = spec.exactUpper
        var nextHiStrict = spec.strictUpper
        if (derivedHi != null) {
            val cmp = nextExactHi?.let { derivedHi.compareTo(it) } ?: -1
            if (cmp < 0 || (cmp == 0 && derivedHiStrict && !nextHiStrict)) {
                nextExactHi = derivedHi
                nextHiStrict = derivedHiStrict
            }
        }
        if (nextExactLo != null && nextExactHi != null) {
            val cmp = nextExactLo.compareTo(nextExactHi)
            if (cmp > 0 || (cmp == 0 && (nextLoStrict || nextHiStrict))) {
                return if (canRefuteCrossed) BoundFoldOutcome.INFEASIBLE else BoundFoldOutcome.RETAIN
            }
        }
        val nextLoD = nextExactLo?.toOutwardLowerDouble() ?: Double.NEGATIVE_INFINITY
        val nextHiD = nextExactHi?.toOutwardUpperDouble() ?: Double.POSITIVE_INFINITY
        if ((nextExactLo != null && !nextLoD.isFinite()) || (nextExactHi != null && !nextHiD.isFinite())) {
            return BoundFoldOutcome.RETAIN
        }
        // Keep exact non-dyadic real point equality as a tight double box [loD, hiD] without losing exactLower/Upper.
        columns[col] = spec.copy(
            lower = nextLoD,
            upper = nextHiD,
            exactLower = nextExactLo,
            exactUpper = nextExactHi,
            strictLower = nextLoStrict,
            strictUpper = nextHiStrict,
        )
        return BoundFoldOutcome.FOLDED
    }

    @Suppress("LongParameterList", "CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun emitLinearFactor(
        factor: Linear,
        boolOffset: Int,
        intOffset: Int,
        realOffset: Int,
        readsSlack: Boolean,
        rowAbsTol: BigFraction,
        rowRelTol: BigFraction,
        rowStrictMargin: BigFraction,
        addAuxBool: () -> Int,
        linearRows: MutableList<SpatialLinearRow>,
        guardedRows: MutableList<SpatialGuardedRow>,
    ): Boolean {
        val totalTerms = factor.size
        val cols = IntArray(totalTerms)
        val dblCoeffs = DoubleArray(totalTerms)
        val exactCoeffs = ArrayList<BigFraction>(totalTerms)
        var rhsShiftExact = BigFraction.ZERO

        var idx = 0
        fun addTerm(column: Int, exact: BigFraction, value: Double): Boolean {
            cols[idx] = column
            exactCoeffs.add(exact)
            dblCoeffs[idx++] = value
            return value.isFinite()
        }
        for (lit in factor.boolLits) {
            val c = factor.exactCoefficientAt(idx) ?: return false
            val column = boolOffset + Lit.variable(lit)
            val finite = if (Lit.isPositive(lit)) addTerm(column, c, c.toDouble()) else {
                // c * (1 - b) = c - c*b -> move c to RHS (subtract c from lower & upper)
                rhsShiftExact += c
                addTerm(column, c.negated(), -c.toDouble())
            }
            if (!finite) return false
        }
        for (variable in factor.vars) {
            val c = factor.exactCoefficientAt(idx) ?: return false
            if (!addTerm(intOffset + variable, c, c.toDouble())) return false
        }
        for (variable in factor.realVars) {
            val c = factor.exactCoefficientAt(idx) ?: return false
            if (!addTerm(realOffset + variable, c, c.toDouble())) return false
        }

        val accepted = factor.exactAccepted(rhsShiftExact) ?: return false

        val effectiveAbsTol = if (readsSlack && !rhsShiftExact.isZero && !rowRelTol.isZero) {
            val shiftMag = rhsShiftExact.abs()
            rowAbsTol + rowRelTol * shiftMag
        } else {
            rowAbsTol
        }
        val integerActivity = factor.realVars.isEmpty() && exactCoeffs.all { it.isInteger }

        fun makeRow(
            lo: BigFraction?,
            hi: BigFraction?,
            lStrict: Boolean = false,
            uStrict: Boolean = false,
            withSlack: Boolean = false,
            absTolOverride: BigFraction? = null,
            relTolOverride: BigFraction? = null,
        ): SpatialLinearRow {
            val loD = lo?.toOutwardLowerDouble() ?: Double.NEGATIVE_INFINITY
            val hiD = hi?.toOutwardUpperDouble() ?: Double.POSITIVE_INFINITY
            val rowAbs = if (withSlack) absTolOverride ?: effectiveAbsTol else BigFraction.ZERO
            val rowRel = if (withSlack) relTolOverride ?: rowRelTol else BigFraction.ZERO
            return SpatialLinearRow(
                columns = cols,
                coefficients = dblCoeffs,
                exactCoefficients = exactCoeffs,
                lower = loD,
                upper = hiD,
                exactLower = lo,
                exactUpper = hi,
                strictLower = lStrict,
                strictUpper = uStrict,
                readsSlack = withSlack,
                exactRowAbsTol = rowAbs,
                exactRowRelTol = rowRel,
            )
        }

        fun strictShift(bound: BigFraction, strict: Boolean): BigFraction = when {
            !strict -> BigFraction.ZERO
            integerActivity && bound.isInteger -> BigFraction.ONE
            !rowStrictMargin.isZero -> rowStrictMargin
            else -> BigFraction.ZERO
        }

        val strictCappedAbs: BigFraction by lazy(LazyThreadSafetyMode.NONE) {
            val cap = rowStrictMargin * STRICT_MARGIN_SLACK_FRACTION
            if (readsSlack && rowRelTol.isZero && !effectiveAbsTol.isZero && effectiveAbsTol < cap) {
                effectiveAbsTol
            } else {
                cap
            }
        }

        fun shiftedRow(
            lo: BigFraction?,
            hi: BigFraction?,
            lStrict: Boolean,
            uStrict: Boolean,
            usesRealMargin: Boolean,
        ): SpatialLinearRow = if (usesRealMargin) {
            makeRow(lo, hi, lStrict, uStrict, withSlack = true, strictCappedAbs, BigFraction.ZERO)
        } else {
            makeRow(lo, hi, lStrict, uStrict, withSlack = readsSlack && !lStrict && !uStrict)
        }

        fun below(bound: BigFraction, strict: Boolean): SpatialLinearRow {
            val margin = strictShift(bound, strict)
            val usesRealMargin = !margin.isZero && !rowStrictMargin.isZero && !(integerActivity && bound.isInteger)
            return shiftedRow(null, bound - margin, lStrict = false, uStrict = strict && margin.isZero, usesRealMargin)
        }

        fun above(bound: BigFraction, strict: Boolean): SpatialLinearRow {
            val margin = strictShift(bound, strict)
            val usesRealMargin = !margin.isZero && !rowStrictMargin.isZero && !(integerActivity && bound.isInteger)
            return shiftedRow(bound + margin, null, lStrict = strict && margin.isZero, uStrict = false, usesRealMargin)
        }

        fun guard(lit: Int, row: SpatialLinearRow) {
            guardedRows.add(SpatialGuardedRow(boolOffset + Lit.variable(lit), Lit.isPositive(lit), row))
        }

        // A true `lit` forces one of two indicators: aL + aR >= act, or >= 1 - act for a negative literal.
        fun guardSides(lit: Int, left: SpatialLinearRow, right: SpatialLinearRow) {
            val positive = Lit.isPositive(lit)
            val aL = addAuxBool()
            val aR = addAuxBool()
            linearRows.add(
                SpatialLinearRow(
                    intArrayOf(aL, aR, boolOffset + Lit.variable(lit)),
                    doubleArrayOf(1.0, 1.0, if (positive) -1.0 else 1.0),
                    listOf(BigFraction.ONE, BigFraction.ONE, if (positive) BigFraction.MINUS_ONE else BigFraction.ONE),
                    lower = if (positive) 0.0 else 1.0,
                    exactLower = if (positive) BigFraction.ZERO else BigFraction.ONE,
                ),
            )
            guardedRows.add(SpatialGuardedRow(aL, activeWhenTrue = true, left))
            guardedRows.add(SpatialGuardedRow(aR, activeWhenTrue = true, right))
        }

        val activator = factor.activatorLit
        when (accepted) {
            is LinearRowSet.Excluded -> {
                // `a^T x != p` -> disjunction via auxiliary Boolean selector (left: < p, right: > p).
                val left = below(accepted.point, strict = true)
                val right = above(accepted.point, strict = true)
                when (factor.reification) {
                    Linear.Reification.NONE -> {
                        val sel = addAuxBool()
                        guardedRows.add(SpatialGuardedRow(sel, activeWhenTrue = true, left))
                        guardedRows.add(SpatialGuardedRow(sel, activeWhenTrue = false, right))
                    }
                    Linear.Reification.IMPLIED -> guardSides(activator, left, right)
                    Linear.Reification.EQUIVALENT -> {
                        guard(
                            Lit.negate(activator),
                            makeRow(accepted.point, accepted.point, withSlack = readsSlack),
                        )
                        guardSides(activator, left, right)
                    }
                }
            }
            is LinearRowSet.Interval -> {
                val loShift = accepted.lower?.let { strictShift(it, accepted.lowerStrict) } ?: BigFraction.ZERO
                val hiShift = accepted.upper?.let { strictShift(it, accepted.upperStrict) } ?: BigFraction.ZERO
                val lo = accepted.lower?.let { it + loShift }
                val hi = accepted.upper?.let { it - hiShift }
                val loMargin = accepted.lower != null && !loShift.isZero && !rowStrictMargin.isZero && !integerActivity
                val hiMargin = accepted.upper != null && !hiShift.isZero && !rowStrictMargin.isZero && !integerActivity
                fun emitActive(row: SpatialLinearRow) {
                    if (factor.reification == Linear.Reification.NONE) linearRows.add(row) else guard(activator, row)
                }
                if (lo != null && hi != null && loMargin != hiMargin) {
                    emitActive(shiftedRow(lo, null, accepted.lowerStrict && loShift.isZero, false, loMargin))
                    emitActive(shiftedRow(null, hi, false, accepted.upperStrict && hiShift.isZero, hiMargin))
                } else {
                    emitActive(
                        shiftedRow(
                            lo,
                            hi,
                            accepted.lowerStrict && loShift.isZero,
                            accepted.upperStrict && hiShift.isZero,
                            loMargin || hiMargin,
                        ),
                    )
                }
                if (factor.reification == Linear.Reification.EQUIVALENT) {
                    // !(lo <= a^T x <= hi) <=> a^T x < lo OR a^T x > hi
                    val left = accepted.lower?.let { below(it, strict = !accepted.lowerStrict) }
                    val right = accepted.upper?.let { above(it, strict = !accepted.upperStrict) }
                    val inactive = Lit.negate(activator)
                    if (left != null && right != null) guardSides(inactive, left, right)
                    else (left ?: right)?.let { guard(inactive, it) }
                }
            }
        }
        return true
    }

    @Suppress("LongParameterList", "CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun tryEmitQuotientLinearRow(
        colA: Int,
        colB: Int,
        colR: Int,
        columns: List<SpatialColumnSpec>,
        readsSlack: Boolean,
        policyAbs: BigFraction,
        policyRel: BigFraction,
        linearRows: MutableList<SpatialLinearRow>,
    ): Boolean {
        fun fixedExact(col: Int): BigFraction? {
            val spec = columns[col]
            val lo = spec.exactLower ?: return null
            val hi = spec.exactUpper ?: return null
            return if (!spec.strictLower && !spec.strictUpper && lo == hi) lo else null
        }
        val exactA = fixedExact(colA)
        val exactB = if (exactA == null) fixedExact(colB) else null
        val fixed = exactA ?: exactB ?: return false
        val varCol = if (exactA != null) colB else colA
        val divCol = if (exactA == null && readsSlack) colA else -1
        val absTol = when {
            !readsSlack || policyAbs.isZero -> BigFraction.ZERO
            exactA != null -> {
                val divMag = exactA.abs()
                if (divMag < BigFraction.ONE) policyAbs * divMag else policyAbs
            }
            else -> policyAbs
        }
        val baseRel = if (readsSlack) policyRel else BigFraction.ZERO
        val rowCols: IntArray
        val rowCoeffs: DoubleArray
        val rowExact: List<BigFraction>
        val relTol: BigFraction
        when {
            varCol == colR -> {
                val merged = fixed - BigFraction.ONE
                if (merged.isZero) return true
                val mergedDouble = merged.toDouble()
                if (!mergedDouble.isFinite()) return false
                rowCols = intArrayOf(varCol)
                rowCoeffs = doubleArrayOf(mergedDouble)
                rowExact = listOf(merged)
                relTol = if (baseRel.isZero) {
                    BigFraction.ZERO
                } else {
                    baseRel * (fixed.abs() + BigFraction.ONE) * merged.abs().reciprocal()
                }
            }
            fixed.isZero -> {
                rowCols = intArrayOf(colR)
                rowCoeffs = doubleArrayOf(-1.0)
                rowExact = listOf(BigFraction.MINUS_ONE)
                relTol = baseRel
            }
            else -> {
                val fixedDouble = fixed.toDouble()
                if (!fixedDouble.isFinite()) return false
                rowCols = intArrayOf(varCol, colR)
                rowCoeffs = doubleArrayOf(fixedDouble, -1.0)
                rowExact = listOf(fixed, BigFraction.MINUS_ONE)
                relTol = baseRel
            }
        }
        linearRows += SpatialLinearRow(
            columns = rowCols,
            coefficients = rowCoeffs,
            exactCoefficients = rowExact,
            lower = 0.0,
            upper = 0.0,
            exactLower = BigFraction.ZERO,
            exactUpper = BigFraction.ZERO,
            readsSlack = readsSlack,
            exactRowAbsTol = absTol,
            exactRowRelTol = relTol,
            quotientDivisorCol = divCol,
        )
        return true
    }
}
