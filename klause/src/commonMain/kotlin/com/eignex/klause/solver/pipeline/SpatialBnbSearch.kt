package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.toNonlinearOperator
import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.transcendental.CircularFunction
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.BnbConfig
import com.eignex.klause.bnb.BnbEngine
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.bnb.SpatialBnbAdapter
import com.eignex.klause.bnb.SpatialBnbConfig
import com.eignex.klause.bnb.SpatialColumnSpec
import com.eignex.klause.bnb.SpatialExpressionGraph
import com.eignex.klause.bnb.SpatialGuardedRow
import com.eignex.klause.bnb.SpatialLinearRow
import com.eignex.klause.bnb.SpatialObjective
import com.eignex.klause.bnb.SpatialOpNode
import com.eignex.klause.bnb.SpatialWitnessChecker
import com.eignex.klause.bnb.SpatialWitnessOutcome
import com.eignex.klause.bnb.toOutwardLowerDouble
import com.eignex.klause.bnb.toOutwardUpperDouble
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.absoluteRowSlack
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.capturedSourceSlack
import com.eignex.klause.solver.validation.marginRow
import com.eignex.klause.solver.validation.statesStrictMargin
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.theory.qfnra.PolynomialAtom
import com.eignex.klause.theory.qfnra.PolynomialBooleanCondition
import com.eignex.klause.theory.qfnra.PolynomialEnvelopeColumns
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.util.ExecutionControl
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
 * Builds a unified [SpatialExpressionGraph] directly from a factor [Problem] and optional
 * [PreparedLinearSource] nonlinear definitions (exponentials, logarithms, logistics, circulars,
 * atan2, products, powers, roots, extrema) so Boolean, integer, and nonlinear real coordinates
 * are searched together in [BnbEngine].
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
        quadraticSource: PreparedLinearSource?,
        stop: ExecutionControl = ExecutionControl.Never,
    ): SpatialBnbGraphResult {
        val boolCount = problem.numBoolVars
        val intCount = problem.numIntVars
        val realCount = problem.numRealVars
        val boolOffset = 0
        val intOffset = boolCount
        val realOffset = boolCount + intCount
        val tolerancePolicy = if (quadraticSource == null) {
            problem.semantics.effective.feasibilityTolerance?.takeUnless { it.isExact }
        } else {
            null
        }
        val toleranceScope = if (tolerancePolicy != null) RealToleranceScope.of(problem) else null
        val toleranceRowScale = if (tolerancePolicy != null) {
            problem.toleranceRowScale(stop) ?: return SpatialBnbGraphResult.Unsupported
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
            val exactLoRaw = lo.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) }
            val exactHiRaw = hi.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) }
            val relaxDecl = tolerancePolicy != null && toleranceScope != null && !toleranceScope.isExact(r)
            val exactLo = if (relaxDecl && exactLoRaw != null) {
                exactLoRaw - capturedSourceSlack(tolerancePolicy, exactLoRaw)
            } else {
                exactLoRaw
            }
            val exactHi = if (relaxDecl && exactHiRaw != null) {
                exactHiRaw + capturedSourceSlack(tolerancePolicy, exactHiRaw)
            } else {
                exactHiRaw
            }
            columns.add(
                SpatialColumnSpec(
                    name = "r$r",
                    kind = BnbColumnKind.REAL,
                    lower = exactLo?.toOutwardLowerDouble() ?: Double.NEGATIVE_INFINITY,
                    upper = exactHi?.toOutwardUpperDouble() ?: Double.POSITIVE_INFINITY,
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
        var nextOpId = 0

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

        val strictMargin = problem.semantics.effective.feasibilityTolerance.strictMargin()
        for ((factorIdx, factor) in problem.factors.withIndex()) {
            when (factor) {
                is Linear -> {
                    val isStrictMargin = factor.statesStrictMargin(strictMargin)
                    val effective = if (isStrictMargin) factor.marginRow(strictMargin) else factor
                    val readsRowSlack = tolerancePolicy != null && toleranceScope != null &&
                        !isStrictMargin &&
                        factor.variables.reals.isNotEmpty() &&
                        !toleranceScope.isExact(factor.variables.reals[0])
                    val rowAbs = if (readsRowSlack) {
                        val rowCount = (factor.linearForm?.rows?.size ?: 1).coerceAtLeast(1)
                        var minExp = toleranceRowScale?.exponent(factorIdx, 0) ?: 0
                        for (pos in 1 until rowCount) {
                            minExp = minOf(minExp, toleranceRowScale?.exponent(factorIdx, pos) ?: 0)
                        }
                        absoluteRowSlack(policyAbs, minExp)
                    } else {
                        BigFraction.ZERO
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
                is Product -> {
                    val colA = termToCol(factor.aRef, boolOffset, intOffset, realOffset)
                        ?: return SpatialBnbGraphResult.Unsupported
                    val colB = termToCol(factor.bRef, boolOffset, intOffset, realOffset)
                        ?: return SpatialBnbGraphResult.Unsupported
                    val colR = termToCol(factor.resultRef, boolOffset, intOffset, realOffset)
                        ?: return SpatialBnbGraphResult.Unsupported
                    if (colA == colB) {
                        ops.add(SpatialOpNode(nextOpId++, NonlinearOperator.Square, intArrayOf(colA), colR))
                    } else {
                        ops.add(SpatialOpNode(nextOpId++, NonlinearOperator.Product, intArrayOf(colA, colB), colR))
                    }
                }
                is Power -> {
                    val baseCol = when (val b = factor.base) {
                        is Power.Coordinate.Integer -> intOffset + b.id.index
                        is Power.Coordinate.Real -> realOffset + b.id.index
                    }
                    val resCol = when (val r = factor.result) {
                        is Power.Coordinate.Integer -> intOffset + r.id.index
                        is Power.Coordinate.Real -> realOffset + r.id.index
                    }
                    val op = if (factor.exponent == 2) NonlinearOperator.Square
                    else NonlinearOperator.IntPower(factor.exponent)
                    ops.add(SpatialOpNode(nextOpId++, op, intArrayOf(baseCol), resCol))
                }
                is RealFunction -> {
                    val argCols = IntArray(factor.arguments.size) { realOffset + factor.arguments[it] }
                    ops.add(
                        SpatialOpNode(
                            nextOpId++,
                            factor.toNonlinearOperator(),
                            argCols,
                            realOffset + factor.result,
                        ),
                    )
                }
                is Abs -> {
                    val coords = factor.storage as? com.eignex.klause.factor.arithmetic.AbsStorage.Coordinates
                    if (coords != null) {
                        val xCol = if (coords.isReal) realOffset + coords.operand else intOffset + coords.operand
                        val yCol = if (coords.isReal) realOffset + coords.result else intOffset + coords.result
                        ops.add(SpatialOpNode(nextOpId++, NonlinearOperator.Abs, intArrayOf(xCol), yCol))
                    } else if (factor.variables.reals.isNotEmpty()) {
                        return SpatialBnbGraphResult.Unsupported
                    }
                }
                is ArrayMinMax -> {
                    if (factor.isReal) {
                        val argCols = IntArray(factor.xs.size) { realOffset + factor.xs[it] }
                        val resCol = realOffset + factor.result
                        val op = if (factor.max) NonlinearOperator.Maximum(argCols.size)
                        else NonlinearOperator.Minimum(argCols.size)
                        ops.add(SpatialOpNode(nextOpId++, op, argCols, resCol))
                    } else {
                        // Integer ArrayMinMax stays enforced by CP PropagationSession; add valid LP inequalities.
                        val resCol = intOffset + factor.result
                        for (v in factor.xs) {
                            val vCol = intOffset + v
                            if (factor.max) {
                                linearRows.add(
                                    SpatialLinearRow(
                                        intArrayOf(resCol, vCol),
                                        doubleArrayOf(1.0, -1.0),
                                        listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                                        lower = 0.0,
                                        exactLower = BigFraction.ZERO,
                                    ),
                                )
                            } else {
                                linearRows.add(
                                    SpatialLinearRow(
                                        intArrayOf(resCol, vCol),
                                        doubleArrayOf(1.0, -1.0),
                                        listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                                        upper = 0.0,
                                        exactUpper = BigFraction.ZERO,
                                    ),
                                )
                            }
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

        // Attach nonlinear analytic operators from PreparedLinearSource / LinearSourceView.
        if (quadraticSource != null) {
            val view = quadraticSource.view
            for (expDef in view.exponentialCoordinates) {
                ops.add(
                    SpatialOpNode(
                        nextOpId++,
                        NonlinearOperator.Exp,
                        intArrayOf(realOffset + expDef.argument),
                        realOffset + expDef.result,
                    ),
                )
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
                ops.add(
                    SpatialOpNode(
                        nextOpId++,
                        op,
                        intArrayOf(realOffset + circDef.argument),
                        realOffset + circDef.result,
                    ),
                )
            }
            for (angDef in view.atan2Coordinates) {
                val negOrd = if (angDef.negativeZeroOrdinate == null) {
                    false
                } else {
                    val id = angDef.negativeZeroOrdinate
                    if (problem.realLower[id] > 0.5) true else if (problem.realUpper[id] < 0.5) false else null
                }
                val negAbs = if (angDef.negativeZeroAbscissa == null) {
                    false
                } else {
                    val id = angDef.negativeZeroAbscissa
                    if (problem.realLower[id] > 0.5) true else if (problem.realUpper[id] < 0.5) false else null
                }
                ops.add(
                    SpatialOpNode(
                        nextOpId++,
                        NonlinearOperator.Atan2(negativeZeroOrdinate = negOrd, negativeZeroAbscissa = negAbs),
                        intArrayOf(realOffset + angDef.ordinate, realOffset + angDef.abscissa),
                        realOffset + angDef.result,
                    ),
                )
            }
            for (elemDef in view.elementaryCoordinates) {
                ops.add(
                    SpatialOpNode(
                        nextOpId++,
                        elemDef.function.toNonlinearOperator(),
                        intArrayOf(realOffset + elemDef.argument),
                        realOffset + elemDef.result,
                    ),
                )
            }
            // Add direct Logistic / EuclideanNorm operators when present on the quadratic source
            // so FBBT and S-curve estimators tighten them directly without waiting for auxiliary chains.
            val expectedByResult = quadraticSource.functionReals.toMap()
            for (fn in quadraticSource.quadratic?.functions.orEmpty()) {
                when (fn) {
                    is com.eignex.klause.ir.SourceLogisticFunction -> {
                        if (fn.input !in view.columns.indices || fn.result !in view.columns.indices) continue
                        val inCol = termToCol(view.columns[fn.input], boolOffset, intOffset, realOffset) ?: continue
                        val resTerm = view.columns[fn.result]
                        val expReal = if (Term.isReal(resTerm)) expectedByResult[Term.realVar(resTerm)] else null
                        val outCol = expReal?.let { realOffset + it }
                            ?: if (fn.expected in view.columns.indices) {
                                termToCol(view.columns[fn.expected], boolOffset, intOffset, realOffset)
                            } else null
                        if (outCol != null) {
                            ops.add(SpatialOpNode(nextOpId++, NonlinearOperator.Logistic, intArrayOf(inCol), outCol))
                        }
                    }
                    is com.eignex.klause.ir.SourceEuclideanNorm -> {
                        if (fn.result !in view.columns.indices ||
                            fn.inputs.any { it !in view.columns.indices }) continue
                        val inCols = fn.inputs.mapNotNull {
                            termToCol(view.columns[it], boolOffset, intOffset, realOffset)
                        }
                        val resTerm = view.columns[fn.result]
                        val expReal = if (Term.isReal(resTerm)) expectedByResult[Term.realVar(resTerm)] else null
                        val outCol = expReal?.let { realOffset + it }
                            ?: if (fn.expected in view.columns.indices) {
                                termToCol(view.columns[fn.expected], boolOffset, intOffset, realOffset)
                            } else null
                        if (inCols.size == fn.inputs.size && inCols.isNotEmpty() && outCol != null) {
                            ops.add(
                                SpatialOpNode(
                                    nextOpId++,
                                    NonlinearOperator.EuclideanNorm(inCols.size),
                                    inCols.toIntArray(),
                                    outCol,
                                ),
                            )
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
            for (k in factor.boolLits.indices) {
                val lit = factor.boolLits[k]
                val c = readCoeff(idx) ?: return false
                cols[idx] = boolOffset + Lit.variable(lit)
                if (Lit.isPositive(lit)) {
                    exactCoeffs.add(c)
                    dblCoeffs[idx] = c.toDouble()
                } else {
                    // c * (1 - b) = c - c*b -> move c to RHS (subtract c from lower & upper)
                    exactCoeffs.add(c.negated())
                    dblCoeffs[idx] = -c.toDouble()
                    rhsShiftExact += c
                }
                if (!dblCoeffs[idx].isFinite()) return false
                idx++
            }
            for (k in factor.vars.indices) {
                val c = readCoeff(idx) ?: return false
                cols[idx] = intOffset + factor.vars[k]
                exactCoeffs.add(c)
                dblCoeffs[idx] = c.toDouble()
                if (!dblCoeffs[idx].isFinite()) return false
                idx++
            }
            for (k in factor.realVars.indices) {
                val c = readCoeff(idx) ?: return false
                cols[idx] = realOffset + factor.realVars[k]
                exactCoeffs.add(c)
                dblCoeffs[idx] = c.toDouble()
                if (!dblCoeffs[idx].isFinite()) return false
                idx++
            }
            return true
        }

        var loExact: BigFraction? = null
        var hiExact: BigFraction? = null
        var loStrict = false
        var hiStrict = false
        var excludedPoint: BigFraction? = null

        when (val storage = factor.storage) {
            is LinearStorage.Int64 -> {
                if (!fillTerms { BigFraction.ofLong(storage.coefficients.at(it)) }) return false
                when (val acc = storage.accepted) {
                    is LinearRowSet.Interval -> {
                        loExact = acc.lower?.let { BigFraction.ofLong(it) - rhsShiftExact }
                        hiExact = acc.upper?.let { BigFraction.ofLong(it) - rhsShiftExact }
                        loStrict = acc.lowerStrict
                        hiStrict = acc.upperStrict
                    }
                    is LinearRowSet.Excluded -> {
                        excludedPoint = BigFraction.ofLong(acc.point) - rhsShiftExact
                    }
                }
            }
            is LinearStorage.Wide -> {
                if (!fillTerms { BigFraction.of(storage.coefficients.at(it), BIG_ONE) }) return false
                when (val acc = storage.accepted) {
                    is LinearRowSet.Interval -> {
                        loExact = acc.lower?.let { BigFraction.of(it, BIG_ONE) - rhsShiftExact }
                        hiExact = acc.upper?.let { BigFraction.of(it, BIG_ONE) - rhsShiftExact }
                        loStrict = acc.lowerStrict
                        hiStrict = acc.upperStrict
                    }
                    is LinearRowSet.Excluded -> {
                        excludedPoint = BigFraction.of(acc.point, BIG_ONE) - rhsShiftExact
                    }
                }
            }
            is LinearStorage.Float64 -> {
                val discCount = factor.boolLits.size + factor.vars.size
                if (!fillTerms { k ->
                        val d = if (k < discCount) storage.discreteCoefficients.at(k)
                        else storage.realCoefficients.at(k - discCount)
                        BigFraction.ofDouble(d)
                    }
                ) return false
                when (val acc = storage.accepted) {
                    is LinearRowSet.Interval -> {
                        loExact = acc.lower?.let { (BigFraction.ofDouble(it) ?: return false) - rhsShiftExact }
                        hiExact = acc.upper?.let { (BigFraction.ofDouble(it) ?: return false) - rhsShiftExact }
                        loStrict = acc.lowerStrict
                        hiStrict = acc.upperStrict
                    }
                    is LinearRowSet.Excluded -> {
                        excludedPoint = (BigFraction.ofDouble(acc.point) ?: return false) - rhsShiftExact
                    }
                }
            }
        }

        val effectiveAbsTol = if (readsSlack && !rhsShiftExact.isZero && !rowRelTol.isZero) {
            val shiftMag = if (rhsShiftExact.signum() < 0) rhsShiftExact.negated() else rhsShiftExact
            rowAbsTol + rowRelTol * shiftMag
        } else {
            rowAbsTol
        }
        val integerActivity = factor.realVars.isEmpty() && exactCoeffs.all { it.den == BIG_ONE }
        fun complementMargin(bound: BigFraction, complementIsStrict: Boolean): BigFraction =
            if (complementIsStrict && integerActivity && bound.den == BIG_ONE) BigFraction.ONE else BigFraction.ZERO

        fun makeRow(
            lo: BigFraction?,
            hi: BigFraction?,
            lStrict: Boolean,
            uStrict: Boolean,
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

        if (excludedPoint != null) {
            // `a^T x != p` -> disjunction via auxiliary Boolean selector (left: < p, right: > p).
            val margin = complementMargin(excludedPoint, complementIsStrict = true)
            val leftRow = makeRow(null, excludedPoint - margin, lStrict = false, uStrict = margin.isZero)
            val rightRow = makeRow(excludedPoint + margin, null, lStrict = margin.isZero, uStrict = false)
            when (factor.reification) {
                Linear.Reification.NONE -> {
                    val sel = addAuxBool()
                    guardedRows.add(SpatialGuardedRow(sel, activeWhenTrue = true, leftRow))
                    guardedRows.add(SpatialGuardedRow(sel, activeWhenTrue = false, rightRow))
                }
                Linear.Reification.IMPLIED -> {
                    val actCol = boolOffset + Lit.variable(factor.activatorLit)
                    val actPos = Lit.isPositive(factor.activatorLit)
                    val sel = addAuxBool()
                    // When act is active: either sel=1 (leftRow) or sel=0 (rightRow).
                    // Encode two guarded rows? Only enforce when act holds -> introduce two indicators aL, aR:
                    // aL + aR >= act (if actPos) else aL + aR >= 1 - act.
                    val aL = sel
                    val aR = addAuxBool()
                    val cAct = if (actPos) -1.0 else 1.0
                    val rhs = if (actPos) 0.0 else 1.0
                    linearRows.add(
                        SpatialLinearRow(
                            intArrayOf(aL, aR, actCol),
                            doubleArrayOf(1.0, 1.0, cAct),
                            listOf(
                                BigFraction.ONE,
                                BigFraction.ONE,
                                if (actPos) BigFraction.MINUS_ONE else BigFraction.ONE,
                            ),
                            lower = rhs,
                            exactLower = if (actPos) BigFraction.ZERO else BigFraction.ONE,
                        ),
                    )
                    guardedRows.add(SpatialGuardedRow(aL, activeWhenTrue = true, leftRow))
                    guardedRows.add(SpatialGuardedRow(aR, activeWhenTrue = true, rightRow))
                }
                Linear.Reification.EQUIVALENT -> {
                    val actCol = boolOffset + Lit.variable(factor.activatorLit)
                    val actPos = Lit.isPositive(factor.activatorLit)
                    val eqRow = makeRow(excludedPoint, excludedPoint, lStrict = false, uStrict = false)
                    guardedRows.add(SpatialGuardedRow(actCol, activeWhenTrue = !actPos, eqRow))
                    val aL = addAuxBool()
                    val aR = addAuxBool()
                    val cAct = if (actPos) -1.0 else 1.0
                    val rhs = if (actPos) 0.0 else 1.0
                    linearRows.add(
                        SpatialLinearRow(
                            intArrayOf(aL, aR, actCol),
                            doubleArrayOf(1.0, 1.0, cAct),
                            listOf(
                                BigFraction.ONE,
                                BigFraction.ONE,
                                if (actPos) BigFraction.MINUS_ONE else BigFraction.ONE,
                            ),
                            lower = rhs,
                            exactLower = if (actPos) BigFraction.ZERO else BigFraction.ONE,
                        ),
                    )
                    guardedRows.add(SpatialGuardedRow(aL, activeWhenTrue = true, leftRow))
                    guardedRows.add(SpatialGuardedRow(aR, activeWhenTrue = true, rightRow))
                }
            }
            return true
        }

        val row = makeRow(loExact, hiExact, loStrict, hiStrict, withSlack = readsSlack)
        when (factor.reification) {
            Linear.Reification.NONE -> linearRows.add(row)
            Linear.Reification.IMPLIED -> {
                val actCol = boolOffset + Lit.variable(factor.activatorLit)
                guardedRows.add(SpatialGuardedRow(actCol, Lit.isPositive(factor.activatorLit), row))
            }
            Linear.Reification.EQUIVALENT -> {
                val actCol = boolOffset + Lit.variable(factor.activatorLit)
                val actPos = Lit.isPositive(factor.activatorLit)
                guardedRows.add(SpatialGuardedRow(actCol, actPos, row))
                // Opposite direction when activator is false.
                if (loExact != null && hiExact == null) {
                    val loMargin = complementMargin(loExact, complementIsStrict = !loStrict)
                    val neg = makeRow(
                        null,
                        loExact - loMargin,
                        lStrict = false,
                        uStrict = !loStrict && loMargin.isZero,
                    )
                    guardedRows.add(SpatialGuardedRow(actCol, !actPos, neg))
                } else if (hiExact != null && loExact == null) {
                    val hiMargin = complementMargin(hiExact, complementIsStrict = !hiStrict)
                    val neg = makeRow(
                        hiExact + hiMargin,
                        null,
                        lStrict = !hiStrict && hiMargin.isZero,
                        uStrict = false,
                    )
                    guardedRows.add(SpatialGuardedRow(actCol, !actPos, neg))
                } else if (loExact != null && hiExact != null) {
                    // !(lo <= a^T x <= hi) <=> a^T x < lo OR a^T x > hi
                    val loMargin = complementMargin(loExact, complementIsStrict = !loStrict)
                    val hiMargin = complementMargin(hiExact, complementIsStrict = !hiStrict)
                    val aL = addAuxBool()
                    val aR = addAuxBool()
                    val cAct = if (actPos) 1.0 else -1.0
                    val rhs = if (actPos) 1.0 else 0.0
                    linearRows.add(
                        SpatialLinearRow(
                            intArrayOf(aL, aR, actCol),
                            doubleArrayOf(1.0, 1.0, cAct),
                            listOf(
                                BigFraction.ONE,
                                BigFraction.ONE,
                                if (actPos) BigFraction.ONE else BigFraction.MINUS_ONE,
                            ),
                            lower = rhs,
                            exactLower = if (actPos) BigFraction.ONE else BigFraction.ZERO,
                        ),
                    )
                    guardedRows.add(
                        SpatialGuardedRow(
                            aL,
                            true,
                            makeRow(
                                null,
                                loExact - loMargin,
                                lStrict = false,
                                uStrict = !loStrict && loMargin.isZero,
                            ),
                        ),
                    )
                    guardedRows.add(
                        SpatialGuardedRow(
                            aR,
                            true,
                            makeRow(
                                hiExact + hiMargin,
                                null,
                                lStrict = !hiStrict && hiMargin.isZero,
                                uStrict = false,
                            ),
                        ),
                    )
                }
            }
        }
        return true
    }

    private fun termToCol(ref: Int, boolOffset: Int, intOffset: Int, realOffset: Int): Int? = when {
        Term.isBool(ref) && Lit.isPositive(Term.lit(ref)) -> boolOffset + Lit.variable(Term.lit(ref))
        Term.isInt(ref) -> intOffset + Term.intVar(ref)
        Term.isReal(ref) -> realOffset + Term.realVar(ref)
        else -> null
    }
}

internal fun runNumericalSpatialBnb(
    build: SpatialBnbGraphBuild,
    bakedFinite: BakedProblem,
    backtrack: BacktrackParams,
    sink: SolveStatsSink,
    config: SpatialBnbConfig,
    witnessChecker: SpatialWitnessChecker,
    checkUnboundedRay: ((DoubleArray, DoubleArray, ExecutionControl) -> Any?)?,
    extraPrimalProposals: ((DoubleArray, ExecutionControl) -> List<DoubleArray>)?,
    stop: ExecutionControl,
): BnbTerminal? {
    val session = PropagationSession(bakedFinite, stop)
    if (session.isUnsatAtRoot) {
        session.releaseRetainedState()
        return BnbTerminal.Infeasible
    }
    if (session.seed(backtrack.assumptions) is PropagationResult.Unsat) {
        session.releaseRetainedState()
        return BnbTerminal.Infeasible
    }
    val rootCpLevel = session.decisionLevel
    val adapter = SpatialBnbAdapter.open(
        graph = build.graph,
        config = config,
        witnessChecker = witnessChecker,
        solveContext = LpSolveContext(numericalDeductions = true),
        sink = sink,
        session = session,
        rootCpLevel = rootCpLevel,
        checkUnboundedRay = checkUnboundedRay,
        extraPrimalProposals = extraPrimalProposals,
        stop = stop,
    ) ?: run {
        session.releaseRetainedState()
        return null
    }
    return adapter.use {
        val bnbConfig = BnbConfig(
            boundPruningTolerance = 1e-7,
            integralityTolerance = config.integralityTolerance,
        )
        val engine = BnbEngine(it, bnbConfig)
        val nodeBudget = backtrack.nodeBudget
        if (nodeBudget == null) {
            engine.run(stop)
        } else {
            val remaining = (nodeBudget.limit - nodeBudget.spent).coerceAtLeast(0L)
            if (remaining <= 0L) {
                BnbTerminal.Stopped(
                    com.eignex.klause.solver.result.TerminationReason.BudgetExhausted,
                    null, null, null, Double.NEGATIVE_INFINITY, null,
                )
            } else {
                val nodesBefore = engine.stats.nodesProcessed
                val terminal = engine.runSlice(stop, Long.MAX_VALUE, remaining)
                val delta = (engine.stats.nodesProcessed - nodesBefore).coerceAtLeast(0L)
                repeat(delta.coerceAtMost(Int.MAX_VALUE.toLong()).toInt()) { nodeBudget.spend() }
                terminal ?: BnbTerminal.Stopped(
                    com.eignex.klause.solver.result.TerminationReason.BudgetExhausted,
                    engine.incumbentObjective.takeIf { v -> v.isFinite() },
                    engine.exactIncumbentObjective,
                    engine.incumbentWitness,
                    engine.globalDualBound,
                    engine.globalExactDualBound,
                )
            }
        }
    }
}

internal enum class NumericalSpatialOutcome {
    WITNESS,
    EXHAUSTED,
    UNDECIDED,
}

/**
 * Satisfies or refutes a conditioned [PolynomialRealFormula] under positive feasibility tolerance
 * by decomposing each Boolean region and disequality side into a [SpatialExpressionGraph] solved
 * by the shared [BnbEngine] + [SpatialBnbAdapter].
 */
@Suppress("LongParameterList", "ReturnCount")
internal fun solveNumericalPolynomialRegions(
    formula: PolynomialRealFormula,
    numericCount: Int,
    bools: Map<Int, Boolean>,
    boxes: List<RealBox>,
    arithmetic: PolynomialArithmetic,
    feasibilityTol: Double,
    sink: SolveStatsSink,
    stop: ExecutionControl,
    remainingNodes: () -> Long,
    spendNodes: (Long) -> Unit,
    accept: (DoubleArray) -> Boolean,
): NumericalSpatialOutcome {
    val conditioned = PolynomialBooleanCondition.apply(formula, bools, arithmetic::step)
    val normalized = PolynomialFormula.normalize(conditioned, arithmetic, sharePredicates = false)
    val regions = normalized.booleanRegions(arithmetic, arithmeticPruning = false)
    var undecided = false
    while (regions.hasNext()) {
        if (stop() || remainingNodes() <= 0L) return NumericalSpatialOutcome.UNDECIDED
        val region = regions.next() ?: continue
        val atoms = region.atoms.map { (id, positive) ->
            arithmetic.step()
            normalized.atoms[id].let { if (positive) it else it.complemented() }
        }
        for (side in disequalitySides(atoms, arithmetic)) {
            if (stop() || remainingNodes() <= 0L) return NumericalSpatialOutcome.UNDECIDED
            val graph = when (val built = buildPolynomialRegionGraph(side, numericCount, boxes, arithmetic)) {
                is RegionGraphBuild.Ready -> built.graph
                RegionGraphBuild.Infeasible -> continue
                RegionGraphBuild.Unsupported -> {
                    undecided = true
                    continue
                }
            }
            val config = SpatialBnbConfig(
                numericalMode = true,
                feasibilityTolerance = feasibilityTol,
                operatorResidualAbsTol = feasibilityTol,
                satisfactionOnly = true,
            )
            val checker = SpatialWitnessChecker { point, _, _ ->
                if (accept(point.copyOf(numericCount))) {
                    SpatialWitnessOutcome.Accepted(0.0, null, Unit)
                } else {
                    SpatialWitnessOutcome.Rejected
                }
            }
            val adapter = SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = checker,
                solveContext = LpSolveContext(numericalDeductions = true),
                sink = sink,
                stop = stop,
            )
            if (adapter == null) {
                undecided = true
                continue
            }
            val terminal = adapter.use {
                val budget = remainingNodes()
                if (budget <= 0L) return NumericalSpatialOutcome.UNDECIDED
                val engine = BnbEngine(it, BnbConfig(boundPruningTolerance = 1e-7))
                val before = engine.stats.nodesProcessed
                val res = engine.runSlice(stop, Long.MAX_VALUE, budget)
                val delta = (engine.stats.nodesProcessed - before).coerceAtLeast(1L)
                spendNodes(delta)
                res
            }
            when (terminal) {
                is BnbTerminal.Optimal -> return NumericalSpatialOutcome.WITNESS
                BnbTerminal.Infeasible -> Unit
                else -> undecided = true
            }
        }
    }
    return if (undecided || stop()) NumericalSpatialOutcome.UNDECIDED else NumericalSpatialOutcome.EXHAUSTED
}

private sealed interface RegionGraphBuild {
    data class Ready(val graph: SpatialExpressionGraph) : RegionGraphBuild
    data object Infeasible : RegionGraphBuild
    data object Unsupported : RegionGraphBuild
}

private fun buildPolynomialRegionGraph(
    atoms: List<PolynomialAtom>,
    numericCount: Int,
    boxes: List<RealBox>,
    arithmetic: PolynomialArithmetic,
): RegionGraphBuild {
    arithmetic.matrixCells(1, numericCount.toLong())
    val columns = ArrayList<SpatialColumnSpec>(numericCount + 8)
    for (i in 0 until numericCount) {
        val b = boxes[i]
        if (b.isEmpty) return RegionGraphBuild.Infeasible
        columns.add(SpatialColumnSpec("x$i", BnbColumnKind.REAL, b.lower, b.upper))
    }
    val ops = ArrayList<SpatialOpNode>()
    val lifts = PolynomialEnvelopeColumns(numericCount, arithmetic) { left, right, _ ->
        val resCol = columns.size
        columns.add(
            SpatialColumnSpec("_p$resCol", BnbColumnKind.REAL, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val op = if (left == right) {
            SpatialOpNode(ops.size, NonlinearOperator.Square, intArrayOf(left), resCol)
        } else {
            SpatialOpNode(ops.size, NonlinearOperator.Product, intArrayOf(left, right), resCol)
        }
        ops.add(op)
        resCol
    }
    val rows = ArrayList<SpatialLinearRow>(atoms.size)
    for (atom in atoms) {
        arithmetic.step()
        val cols = IntArray(atom.polynomial.terms.size)
        val coeffs = DoubleArray(cols.size)
        var rhs = 0.0
        var used = 0
        for ((monomial, coefficient) in atom.polynomial.terms) {
            arithmetic.step()
            val v = coefficient.toDouble()
            if (!v.isFinite() || (v == 0.0 && !coefficient.isZero)) return RegionGraphBuild.Unsupported
            if (monomial == Monomial.ONE) {
                rhs = -v
            } else {
                cols[used] = lifts.column(monomial)
                coeffs[used++] = v
            }
        }
        val lo = when (atom.relation) {
            PolynomialRelation.GE, PolynomialRelation.GT, PolynomialRelation.EQ -> rhs
            PolynomialRelation.LE, PolynomialRelation.LT -> Double.NEGATIVE_INFINITY
            PolynomialRelation.NE -> return RegionGraphBuild.Unsupported
        }
        val hi = when (atom.relation) {
            PolynomialRelation.LE, PolynomialRelation.LT, PolynomialRelation.EQ -> rhs
            PolynomialRelation.GE, PolynomialRelation.GT -> Double.POSITIVE_INFINITY
            PolynomialRelation.NE -> return RegionGraphBuild.Unsupported
        }
        val strictLo = atom.relation == PolynomialRelation.GT
        val strictHi = atom.relation == PolynomialRelation.LT
        if (used == 0) {
            if ((lo.isFinite() && (0.0 < lo || (strictLo && 0.0 == lo))) ||
                (hi.isFinite() && (0.0 > hi || (strictHi && 0.0 == hi)))
            ) {
                return RegionGraphBuild.Infeasible
            }
            continue
        }
        rows.add(
            SpatialLinearRow(
                columns = cols.copyOf(used),
                coefficients = coeffs.copyOf(used),
                lower = lo,
                upper = hi,
                strictLower = strictLo,
                strictUpper = strictHi,
            ),
        )
    }
    return RegionGraphBuild.Ready(SpatialExpressionGraph(columns, rows, ops, objective = null))
}

private fun disequalitySides(
    atoms: List<PolynomialAtom>,
    arithmetic: PolynomialArithmetic,
): Sequence<List<PolynomialAtom>> = sequence {
    val disequalities = atoms.indices.filter { atoms[it].relation == PolynomialRelation.NE }
    val sides = BooleanArray(disequalities.size)
    val current = atoms.toMutableList()
    for (index in disequalities) {
        arithmetic.step()
        current[index] = atoms[index].copy(relation = PolynomialRelation.LT)
    }
    while (true) {
        arithmetic.step()
        yield(current)
        var cursor = sides.lastIndex
        while (cursor >= 0 && sides[cursor]) {
            arithmetic.step()
            sides[cursor] = false
            val index = disequalities[cursor--]
            current[index] = atoms[index].copy(relation = PolynomialRelation.LT)
        }
        if (cursor < 0) break
        sides[cursor] = true
        val index = disequalities[cursor]
        current[index] = atoms[index].copy(relation = PolynomialRelation.GT)
    }
}
