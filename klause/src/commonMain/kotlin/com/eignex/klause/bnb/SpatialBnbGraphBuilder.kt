package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.toNonlinearOperator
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
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.absoluteRowSlack
import com.eignex.klause.ir.mapBounds
import com.eignex.klause.lowering.LinearSourceView
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.capturedSourceSlack
import com.eignex.klause.solver.validation.marginRow
import com.eignex.klause.solver.validation.statesStrictMargin
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.solver.validation.strictRowMargin
import com.eignex.klause.util.CircularFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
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
    fun toSample(point: DoubleArray): Sample? {
        val bools = BooleanArray(sourceBoolCount) { b ->
            val v = point[boolOffset + b]
            if (!v.isFinite()) return null
            v >= 0.5
        }
        val ints = LongArray(sourceIntCount) { i ->
            val v = point[intOffset + i]
            if (!v.isFinite()) return null
            val r = round(v)
            if (abs(v - r) > 1e-5 || r < Long.MIN_VALUE.toDouble() || r >= Long.MAX_VALUE.toDouble()) return null
            r.toLong()
        }
        val reals = DoubleArray(sourceRealCount) { r ->
            val v = point[realOffset + r]
            if (!v.isFinite()) return null
            v
        }
        return Sample(bools, ints, reals)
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

    fun fromSample(sample: Sample, basePoint: DoubleArray): DoubleArray {
        val out = basePoint.copyOf(graph.numColumns)
        for (b in 0 until minOf(sourceBoolCount, sample.numBoolVars)) {
            out[boolOffset + b] = if (sample.boolValue(b)) 1.0 else 0.0
        }
        for (i in 0 until minOf(sourceIntCount, sample.numIntVars)) {
            out[intOffset + i] = sample.intValue(i).toDouble()
        }
        for (r in 0 until minOf(sourceRealCount, sample.numRealVars)) {
            out[realOffset + r] = sample.approximateRealValue(r)
        }
        return out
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
    ): SpatialBnbGraphResult {
        val boolCount = problem.numBoolVars
        val intCount = problem.numIntVars
        val realCount = problem.numRealVars
        val boolOffset = 0
        val intOffset = boolCount
        val realOffset = boolCount + intCount
        val tolerancePolicy = problem.semantics.effective.feasibilityTolerance?.takeUnless { it.isExact }
        val toleranceScope = if (tolerancePolicy != null && view == null) {
            RealToleranceScope.of(problem)
        } else {
            null
        }
        val toleranceRowScale = if (tolerancePolicy != null && view == null) {
            problem.toleranceRowScale(stop) ?: return SpatialBnbGraphResult.Unsupported
        } else {
            null
        }
        val quadraticRowScale = if (tolerancePolicy != null && view != null) {
            view.source.toleranceRowScale(stop) ?: return SpatialBnbGraphResult.Unsupported
        } else {
            null
        }
        val policyAbs = tolerancePolicy?.let { BigFraction.of(it.absolute.numerator, it.absolute.denominator) }
            ?: BigFraction.ZERO
        val policyRel = tolerancePolicy?.let { BigFraction.of(it.relative.numerator, it.relative.denominator) }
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
                    realVarId = r,
                    nominalLower = lo,
                    nominalUpper = hi,
                ),
            )
        }

        val linearRows = ArrayList<SpatialLinearRow>()
        val guardedRows = ArrayList<SpatialGuardedRow>()
        val ops = ArrayList<SpatialOpNode>()

        fun addOp(operator: NonlinearOperator, arguments: IntArray, result: Int) {
            ops += SpatialOpNode(ops.size, operator, arguments, result)
        }

        fun termColumn(ref: Int): Int? = when {
            Term.isBool(ref) && Lit.isPositive(Term.lit(ref)) -> boolOffset + Lit.variable(Term.lit(ref))
            Term.isInt(ref) -> intOffset + Term.intVar(ref)
            Term.isReal(ref) -> realOffset + Term.realVar(ref)
            else -> null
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
                    isOriginal = false,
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
                stop.charge(1)
                if (stop()) return false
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
                stop.charge(1)
                if (stop()) return SpatialBnbGraphResult.Unsupported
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
            when (factor) {
                is Linear -> {
                    val isStrictMargin = factor.statesStrictMargin(strictMargin)
                    val effective = if (isStrictMargin) {
                        factor.marginRow(strictRowMargin(strictMargin, toleranceRowScale, factorIdx))
                    } else factor
                    val quadraticRowIdx = view?.sourceRowIndex(factorIdx) ?: -1
                    val readsRowSlack = if (view != null) {
                        tolerancePolicy != null && !isStrictMargin && quadraticRowIdx >= 0
                    } else {
                        tolerancePolicy != null && toleranceScope != null &&
                            !isStrictMargin &&
                            factor.variables.reals.isNotEmpty() &&
                            !toleranceScope.isExact(factor.variables.reals[0])
                    }
                    val rowAbs = if (!readsRowSlack) {
                        BigFraction.ZERO
                    } else if (view != null) {
                        val scale = requireNotNull(quadraticRowScale)
                        if (quadraticRowIdx < view.source.rowValues.size) {
                            scale.absoluteSlack(policyAbs, scale.exponent(quadraticRowIdx))
                        } else {
                            policyAbs
                        }
                    } else {
                        val rowCount = (factor.linearForm?.rows?.size ?: 1).coerceAtLeast(1)
                        var minExp = toleranceRowScale?.exponent(factorIdx, 0) ?: 0
                        for (pos in 1 until rowCount) {
                            minExp = minOf(minExp, toleranceRowScale?.exponent(factorIdx, pos) ?: 0)
                        }
                        absoluteRowSlack(policyAbs, minExp)
                    }
                    if (!emitLinearFactor(
                            effective, boolOffset, intOffset, realOffset,
                            readsRowSlack, rowAbs, if (readsRowSlack) policyRel else BigFraction.ZERO,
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
                            choices.valueAt(0), choices.valueAt(choices.size - 1), isOriginal = false)
                        if (!selectMember(choices.operand, choices.size, choices::valueAt, choices, member)) {
                            return SpatialBnbGraphResult.Unsupported
                        }
                        val other = if (choices.operand == factor.a) factor.b else factor.a
                        addOp(NonlinearOperator.Product, intArrayOf(member, realOffset + other),
                            realOffset + factor.result)
                        continue
                    }
                    val colA = termColumn(factor.aRef) ?: return SpatialBnbGraphResult.Unsupported
                    val colB = termColumn(factor.bRef) ?: return SpatialBnbGraphResult.Unsupported
                    val colR = termColumn(factor.resultRef) ?: return SpatialBnbGraphResult.Unsupported
                    if (colA == colB) addOp(NonlinearOperator.Square, intArrayOf(colA), colR)
                    else addOp(NonlinearOperator.Product, intArrayOf(colA, colB), colR)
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
                                    isOriginal = false,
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
                else if (expected in terms.indices) termColumn(terms[expected])
                else null
            }
            for (fn in quadratic?.functions.orEmpty()) {
                when (fn) {
                    is com.eignex.klause.ir.SourceLogisticFunction -> {
                        if (fn.input !in terms.indices || fn.result !in terms.indices) continue
                        val inCol = termColumn(terms[fn.input]) ?: continue
                        val outCol = resultColumn(fn.result, fn.expected)
                        if (outCol != null) addOp(NonlinearOperator.Logistic, intArrayOf(inCol), outCol)
                    }
                    is com.eignex.klause.ir.SourceEuclideanNorm -> {
                        if (fn.result !in terms.indices || fn.inputs.any { it !in terms.indices }) continue
                        val inCols = fn.inputs.mapNotNull { termColumn(terms[it]) }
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

    @Suppress("LongParameterList", "CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun emitLinearFactor(
        factor: Linear,
        boolOffset: Int,
        intOffset: Int,
        realOffset: Int,
        readsSlack: Boolean,
        rowAbsTol: BigFraction,
        rowRelTol: BigFraction,
        addAuxBool: () -> Int,
        linearRows: MutableList<SpatialLinearRow>,
        guardedRows: MutableList<SpatialGuardedRow>,
    ): Boolean {
        val totalTerms = factor.size
        val cols = IntArray(totalTerms)
        val dblCoeffs = DoubleArray(totalTerms)
        val exactCoeffs = ArrayList<BigFraction>(totalTerms)
        var rhsShiftExact = BigFraction.ZERO

        fun fillTerms(readCoeff: (Int) -> BigFraction?): Boolean {
            var idx = 0
            fun addTerm(column: Int, exact: BigFraction, value: Double): Boolean {
                cols[idx] = column
                exactCoeffs.add(exact)
                dblCoeffs[idx++] = value
                return value.isFinite()
            }
            for (lit in factor.boolLits) {
                val c = readCoeff(idx) ?: return false
                val column = boolOffset + Lit.variable(lit)
                val finite = if (Lit.isPositive(lit)) addTerm(column, c, c.toDouble()) else {
                    // c * (1 - b) = c - c*b -> move c to RHS (subtract c from lower & upper)
                    rhsShiftExact += c
                    addTerm(column, c.negated(), -c.toDouble())
                }
                if (!finite) return false
            }
            for (variable in factor.vars) {
                val c = readCoeff(idx) ?: return false
                if (!addTerm(intOffset + variable, c, c.toDouble())) return false
            }
            for (variable in factor.realVars) {
                val c = readCoeff(idx) ?: return false
                if (!addTerm(realOffset + variable, c, c.toDouble())) return false
            }
            return true
        }

        val accepted = when (val storage = factor.storage) {
            is LinearStorage.Int64 -> {
                if (!fillTerms { BigFraction.ofLong(storage.coefficients.at(it)) }) return false
                storage.accepted.mapBounds { BigFraction.ofLong(it) - rhsShiftExact }
            }
            is LinearStorage.Wide -> {
                if (!fillTerms { BigFraction.of(storage.coefficients.at(it), BIG_ONE) }) return false
                storage.accepted.mapBounds { BigFraction.of(it, BIG_ONE) - rhsShiftExact }
            }
            is LinearStorage.Float64 -> {
                val discCount = factor.boolLits.size + factor.vars.size
                if (!fillTerms { k ->
                        if (k < discCount) storage.discreteCoefficients.exactAt(k)
                        else storage.realCoefficients.exactAt(k - discCount)
                    }
                ) return false
                storage.accepted.mapBounds { (BigFraction.ofDouble(it) ?: return false) - rhsShiftExact }
            }
        }

        val effectiveAbsTol = if (readsSlack && !rhsShiftExact.isZero && !rowRelTol.isZero) {
            val shiftMag = if (rhsShiftExact.signum() < 0) rhsShiftExact.negated() else rhsShiftExact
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
        ): SpatialLinearRow {
            val loD = lo?.toOutwardLowerDouble() ?: Double.NEGATIVE_INFINITY
            val hiD = hi?.toOutwardUpperDouble() ?: Double.POSITIVE_INFINITY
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
                exactRowAbsTol = if (withSlack) effectiveAbsTol else BigFraction.ZERO,
                exactRowRelTol = if (withSlack) rowRelTol else BigFraction.ZERO,
            )
        }

        fun complementMargin(bound: BigFraction, strict: Boolean): BigFraction =
            if (strict && integerActivity && bound.isInteger) BigFraction.ONE else BigFraction.ZERO

        fun below(bound: BigFraction, strict: Boolean): SpatialLinearRow {
            val margin = complementMargin(bound, strict)
            return makeRow(null, bound - margin, uStrict = strict && margin.isZero)
        }

        fun above(bound: BigFraction, strict: Boolean): SpatialLinearRow {
            val margin = complementMargin(bound, strict)
            return makeRow(bound + margin, null, lStrict = strict && margin.isZero)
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
                        guard(Lit.negate(activator), makeRow(accepted.point, accepted.point))
                        guardSides(activator, left, right)
                    }
                }
            }
            is LinearRowSet.Interval -> {
                val lo = accepted.lower
                val hi = accepted.upper
                val row = makeRow(lo, hi, accepted.lowerStrict, accepted.upperStrict, withSlack = readsSlack)
                if (factor.reification == Linear.Reification.NONE) linearRows.add(row) else guard(activator, row)
                if (factor.reification == Linear.Reification.EQUIVALENT) {
                    // !(lo <= a^T x <= hi) <=> a^T x < lo OR a^T x > hi
                    val left = lo?.let { below(it, strict = !accepted.lowerStrict) }
                    val right = hi?.let { above(it, strict = !accepted.upperStrict) }
                    val inactive = Lit.negate(activator)
                    if (left != null && right != null) guardSides(inactive, left, right)
                    else (left ?: right)?.let { guard(inactive, it) }
                }
            }
        }
        return true
    }
}
