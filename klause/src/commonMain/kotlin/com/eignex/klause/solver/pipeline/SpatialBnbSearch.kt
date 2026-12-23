package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.toNonlinearOperator
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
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
import com.eignex.klause.bnb.bnbBoundPruningTolerance
import com.eignex.klause.bnb.toOutwardLowerDouble
import com.eignex.klause.bnb.toOutwardUpperDouble
import com.eignex.klause.evidence.SourceValue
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
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.absoluteRowSlack
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.simplexToleranceFor
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.capturedSourceSlack
import com.eignex.klause.solver.validation.marginRow
import com.eignex.klause.solver.validation.readsRealSlack
import com.eignex.klause.solver.validation.statesStrictMargin
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.solver.validation.strictRowMargin
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.theory.qfnia.checkNonlinearSource
import com.eignex.klause.theory.qfnra.QfNraAssignment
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
        val tolerancePolicy = problem.semantics.effective.feasibilityTolerance?.takeUnless { it.isExact }
        val toleranceScope = if (tolerancePolicy != null && quadraticSource == null) {
            RealToleranceScope.of(problem)
        } else {
            null
        }
        val toleranceRowScale = if (tolerancePolicy != null && quadraticSource == null) {
            problem.toleranceRowScale(stop) ?: return SpatialBnbGraphResult.Unsupported
        } else {
            null
        }
        val quadraticRowScale = if (tolerancePolicy != null && quadraticSource != null) {
            quadraticSource.view.source.toleranceRowScale(stop) ?: return SpatialBnbGraphResult.Unsupported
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
                    val quadraticRowIdx = quadraticSource?.view?.sourceRowIndex(factorIdx) ?: -1
                    val readsRowSlack = if (quadraticSource != null) {
                        tolerancePolicy != null && !isStrictMargin && quadraticRowIdx >= 0
                    } else {
                        tolerancePolicy != null && toleranceScope != null &&
                            !isStrictMargin &&
                            factor.variables.reals.isNotEmpty() &&
                            !toleranceScope.isExact(factor.variables.reals[0])
                    }
                    val rowAbs = if (!readsRowSlack) {
                        BigFraction.ZERO
                    } else if (quadraticSource != null) {
                        val scale = requireNotNull(quadraticRowScale)
                        if (quadraticRowIdx < quadraticSource.view.source.rowValues.size) {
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
                        ops += SpatialOpNode(nextOpId++, NonlinearOperator.Product,
                            intArrayOf(member, realOffset + other), realOffset + factor.result)
                        continue
                    }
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
                        if (k < discCount) storage.discreteCoefficients.exactAt(k)
                        else storage.realCoefficients.exactAt(k - discCount)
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
        val integerActivity = factor.realVars.isEmpty() && exactCoeffs.all { it.isInteger }
        fun complementMargin(bound: BigFraction, complementIsStrict: Boolean): BigFraction =
            if (complementIsStrict && integerActivity && bound.isInteger) BigFraction.ONE else BigFraction.ZERO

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

            // An active guard forces one of two indicators: aL + aR >= act, or >= 1 - act for a negative guard.
            fun guardSides(actCol: Int, actPos: Boolean) {
                val aL = addAuxBool()
                val aR = addAuxBool()
                linearRows.add(
                    SpatialLinearRow(
                        intArrayOf(aL, aR, actCol),
                        doubleArrayOf(1.0, 1.0, if (actPos) -1.0 else 1.0),
                        listOf(
                            BigFraction.ONE,
                            BigFraction.ONE,
                            if (actPos) BigFraction.MINUS_ONE else BigFraction.ONE,
                        ),
                        lower = if (actPos) 0.0 else 1.0,
                        exactLower = if (actPos) BigFraction.ZERO else BigFraction.ONE,
                    ),
                )
                guardedRows.add(SpatialGuardedRow(aL, activeWhenTrue = true, leftRow))
                guardedRows.add(SpatialGuardedRow(aR, activeWhenTrue = true, rightRow))
            }
            when (factor.reification) {
                Linear.Reification.NONE -> {
                    val sel = addAuxBool()
                    guardedRows.add(SpatialGuardedRow(sel, activeWhenTrue = true, leftRow))
                    guardedRows.add(SpatialGuardedRow(sel, activeWhenTrue = false, rightRow))
                }
                Linear.Reification.IMPLIED ->
                    guardSides(boolOffset + Lit.variable(factor.activatorLit), Lit.isPositive(factor.activatorLit))
                Linear.Reification.EQUIVALENT -> {
                    val actCol = boolOffset + Lit.variable(factor.activatorLit)
                    val actPos = Lit.isPositive(factor.activatorLit)
                    val eqRow = makeRow(excludedPoint, excludedPoint, lStrict = false, uStrict = false)
                    guardedRows.add(SpatialGuardedRow(actCol, activeWhenTrue = !actPos, eqRow))
                    guardSides(actCol, actPos)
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

@Suppress("LongParameterList", "ReturnCount")
internal fun runNumericalSpatialBnb(
    build: SpatialBnbGraphBuild,
    bakedFinite: BakedProblem?,
    backtrack: BacktrackParams,
    sink: SolveStatsSink,
    config: SpatialBnbConfig,
    witnessChecker: SpatialWitnessChecker,
    checkUnboundedRay: ((DoubleArray, DoubleArray, ExecutionControl) -> Any?)?,
    extraPrimalProposals: ((DoubleArray, ExecutionControl) -> List<DoubleArray>)?,
    stop: ExecutionControl,
    maxNodes: Long = Long.MAX_VALUE,
): BnbTerminal? {
    val nodeBudget = backtrack.nodeBudget
    val remaining = minOf(maxNodes, nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE)
    if (remaining <= 0L) {
        return BnbTerminal.Stopped(
            TerminationReason.BudgetExhausted,
            null, null, null, Double.NEGATIVE_INFINITY, null,
        )
    }
    val session = if (bakedFinite != null) {
        val s = PropagationSession(bakedFinite, stop)
        if (s.isUnsatAtRoot || s.seed(backtrack.assumptions) is PropagationResult.Unsat) {
            s.releaseRetainedState()
            return BnbTerminal.Infeasible
        }
        s
    } else {
        null
    }
    val rootCpLevel = session?.decisionLevel ?: 0
    val simplexTolerance = simplexToleranceFor(config.feasibilityTolerance)
    val adapter = SpatialBnbAdapter.open(
        graph = build.graph,
        config = config,
        witnessChecker = witnessChecker,
        solveContext = LpSolveContext.finite(true, simplexTolerance),
        sink = sink,
        session = session,
        rootCpLevel = rootCpLevel,
        checkUnboundedRay = checkUnboundedRay,
        extraPrimalProposals = extraPrimalProposals,
        stop = stop,
    ) ?: run {
        session?.releaseRetainedState()
        return null
    }
    return adapter.use {
        val bnbConfig = BnbConfig(
            boundPruningTolerance = bnbBoundPruningTolerance(simplexTolerance),
            integralityTolerance = config.integralityTolerance,
        )
        val engine = BnbEngine(it, bnbConfig)
        if (nodeBudget == null && maxNodes == Long.MAX_VALUE) {
            engine.run(stop)
        } else {
            var charged = engine.stats.nodesProcessed
            fun charge() {
                if (nodeBudget != null) {
                    nodeBudget.allowance.spendWork(engine.stats.nodesProcessed - charged)
                    charged = engine.stats.nodesProcessed
                }
            }
            // Charged at every node, since other workers draw from the same budget.
            val terminal = engine.runSlice(stop, Long.MAX_VALUE, remaining) {
                charge()
                nodeBudget?.exhausted() == true
            }
            charge()
            terminal ?: BnbTerminal.Stopped(
                TerminationReason.BudgetExhausted,
                engine.incumbentObjective.takeIf { v -> v.isFinite() },
                engine.exactIncumbentObjective,
                engine.incumbentWitness,
                engine.globalDualBound,
                engine.globalExactDualBound,
            )
        }
    }
}

internal fun executeNumericalNonlinearInteger(
    projection: FactorPolynomialProjection,
    params: NonlinearIntegerTheoryParams,
): PolynomialTheoryExecution {
    val search = searchNumericalNonlinearInteger(projection, params, goal = null)
    val witness = search.incumbent
    val result = when {
        witness != null -> OpenTheoryResult.Sat(OpenTheoryAssignment.Sampled(witness), search.stats)
        search.complete -> OpenTheoryResult.Unsat(search.stats)
        else -> OpenTheoryResult.Unknown(search.reason, search.stats)
    }
    return PolynomialTheoryExecution(
        result,
        PolynomialTheoryStats(workSpent = search.scope.work),
        search.scope.resource,
        nativeWorkScope = "numerical-nonlinear-integer",
    )
}

/** Minimize or maximize [objective] over the same boxes; an optimum carries the bound that closed its gap. */
internal fun optimizeNumericalNonlinearInteger(
    projection: FactorPolynomialProjection,
    params: NonlinearIntegerTheoryParams,
    objective: LinearObjective,
    maximize: Boolean,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
): OpenTheoryExecution {
    val semantics = projection.original.semantics
    val publication = SourcePublicationObserver(onAccepted)
    val goal = NumericalIntegerGoal(objective, maximize, semantics.effective.optimalityTolerance, publication)
    return publication.execute {
        val search = searchNumericalNonlinearInteger(projection, params, goal)
        val point = search.incumbent?.let { OpenTheoryAssignment.Sampled(it.withSourceSemantics(semantics)) }
        val value = goal.exactValue
        val result = when {
            search.unbounded && point != null && value != null ->
                OpenTheoryOptimum.Unbounded(point, value, search.stats, semantics = semantics)
            search.complete && point == null -> OpenTheoryOptimum.Infeasible(search.stats, semantics = semantics)
            search.complete && point != null && value != null -> OpenTheoryOptimum.Optimal(
                point, value, search.stats, semantics = semantics,
                gapBound = search.dualBound.takeIf { it < goal.value }?.let { BigFraction.ofDouble(it) },
            )
            else -> OpenTheoryOptimum.Bounded(point, value, search.reason, search.stats, semantics = semantics)
        }
        OpenTheoryExecution.Optimize(result).also { it.retainPublication(publication.latest) }
    }
}

/** Objective of one box search in minimization sense, with the best checked source point it has accepted. */
private class NumericalIntegerGoal(
    val objective: LinearObjective,
    val maximize: Boolean,
    tolerance: OptimalityTolerance?,
    private val publication: SourcePublicationObserver,
) {
    val absoluteGap = tolerance?.absolute?.let { BigFraction.of(it.numerator, it.denominator).toDouble() } ?: 0.0
    val relativeGap = tolerance?.relative?.let { BigFraction.of(it.numerator, it.denominator).toDouble() } ?: 0.0
    var exactValue: BigFraction? = null
        private set
    var value = Double.POSITIVE_INFINITY
        private set

    fun accept(sample: Sample): SpatialWitnessOutcome {
        val original = objective.evaluateExact(sample)
        val minimized = if (maximize) original.negated() else original
        val upper = minimized.toOutwardUpperDouble()
        val standing = exactValue
        if (!upper.isFinite()) return SpatialWitnessOutcome.Rejected
        if (standing != null && minimized >= standing) return SpatialWitnessOutcome.Refuted
        exactValue = minimized
        value = upper
        publication.accepted(sample, SourceValue.Rational(original))
        return SpatialWitnessOutcome.Accepted(upper, minimized, sample)
    }
}

private fun Verification<*, *>.failure(): SpatialWitnessOutcome? = when (this) {
    is Verification.Accepted -> null
    is Verification.Rejected -> SpatialWitnessOutcome.Refuted
    is Verification.Indeterminate -> SpatialWitnessOutcome.Rejected
}

private class NumericalIntegerSearch(
    val incumbent: Sample?,
    // Whether every box was closed under relaxations that cover the accepted source points.
    val complete: Boolean,
    val dualBound: Double,
    val reason: TerminationReason,
    val stats: SolveStats,
    val scope: QuadraticNativeScope,
    // Whether a checked ray improves the objective forever from an accepted source point.
    val unbounded: Boolean = false,
)

@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
private fun searchNumericalNonlinearInteger(
    projection: FactorPolynomialProjection,
    params: NonlinearIntegerTheoryParams,
    goal: NumericalIntegerGoal?,
): NumericalIntegerSearch {
    val polynomial = params.polynomial
    val backtrack = polynomial.strategy.backtrack.withAssumptions(polynomial.strategy.assumptions)
    val budget = params.nodeBudget ?: backtrack.nodeBudget ?: polynomial.strategy.localSearch.nodeBudget
    val maxNodes = minOf(
        params.maximumCandidates,
        backtrack.maxDecisions,
        backtrack.maxInstructions ?: Long.MAX_VALUE,
    )
    val scope = QuadraticNativeScope(polynomial, concurrent = false)
    val stop = scope.numerical or backtrack.cancellation
    fun unsearched(reason: TerminationReason) = NumericalIntegerSearch(
        null, false, Double.NEGATIVE_INFINITY, reason, SolveStats.EMPTY, scope,
    )
    if (stop() || maxNodes <= 0L || budget?.exhausted() == true) {
        return unsearched(if (stop()) scope.reason() else TerminationReason.BudgetExhausted)
    }
    val source = projection.original
    val owner = projection.finiteOwnership ?: ComponentPlan(
        projection.model, Array(projection.model.numIntVars) { IntVariableOwner.THEORY },
        Array(projection.model.numFactors) { FactorOwner.THEORY }, ProblemPipeline.UNSUPPORTED_OPEN,
        factorProjections = projection.projections,
    )
    val cp = owner.cpProjection(projection.model, emptyMap(), stop)
    if (cp == null || stop() || budget?.exhausted() == true) {
        return unsearched(if (stop()) scope.reason() else TerminationReason.BudgetExhausted)
    }
    val hasOpenRestrictions = with(backtrack.assumptions.deductions) {
        intMinKeys.any { cp.cpId(it) < 0 } || intMaxKeys.any { cp.cpId(it) < 0 } ||
            intHoleVarIds.any { cp.cpId(it) < 0 } || intSetKeys.any { cp.cpId(it) < 0 }
    }
    if (hasOpenRestrictions) return unsearched(TerminationReason.Unsupported)
    val refutesNumerically = projection.refutesSource && !source.readsRealSlack()
    val sink = SolveStatsSink("numerical-nonlinear-integer", LpRoute.STANDALONE).apply { start() }
    val built = SpatialBnbGraphBuilder.build(
        problem = source,
        objective = goal?.objective,
        maximize = goal?.maximize == true,
        assumptions = backtrack.assumptions,
        quadraticSource = null,
        stop = stop,
    )
    var incumbent: Sample? = null
    val terminal = when (built) {
        SpatialBnbGraphResult.Infeasible -> BnbTerminal.Infeasible
        SpatialBnbGraphResult.Unsupported -> null
        is SpatialBnbGraphResult.Ready -> {
            val build = built.build
            val tol = requireNotNull(source.semantics.effective.feasibilityTolerance)
            val absTol = BigFraction.of(tol.absolute.numerator, tol.absolute.denominator).toDouble()
            val relTol = BigFraction.of(tol.relative.numerator, tol.relative.denominator).toDouble()
            val realScope = RealToleranceScope.of(source)
            val cpAssumptions = backtrack.assumptions.forFiniteNonlinearPeer(cp)
            val cpCheck = if (cp.problem.numFactors > 0) FinitePointCheck(cp.problem) else null
            val identityCp = projection.finiteOwnership != null && cp.problem.numIntVars == source.numIntVars &&
                (0 until source.numIntVars).all { cp.sourceId(it) == it }
            val bakedFinite = if (identityCp) cp.problem.bake(stop) else null
            val discreteFormula = (projection.discreteWitnessFormula ?: projection.formula.formula)
                .takeUnless { it is PolynomialRealFormula.Constant && it.value }

            // Why the source refuses the point, or null when it is feasible.
            fun refusal(sample: Sample, checkStop: ExecutionControl): SpatialWitnessOutcome? {
                if (cpCheck != null) {
                    val cpInts = LongArray(cp.problem.numIntVars) { sample.intValue(cp.sourceId(it)) }
                    val cpSample = Sample(
                        BooleanArray(cp.problem.numBoolVars) { sample.boolValue(it) },
                        cpInts,
                        DoubleArray(0),
                    )
                    cpCheck.check(Candidate(cpSample, Unit), checkStop, cpAssumptions).failure()?.let { return it }
                }
                if (discreteFormula != null) {
                    val arith = PolynomialArithmetic(
                        scope.polynomial or checkStop,
                        PolynomialLimits(polynomial.maximumDenseCoefficients, polynomial.maximumMatrixCells),
                    )
                    val alg = AlgebraicArithmetic(arith)
                    val intCount = projection.formula.integerCoordinates.size
                    val vals = List(projection.formula.numericCount) { col ->
                        if (col < intCount) alg.rational(BigFraction.ofLong(sample.intValue(col)))
                        else alg.rational(
                            BigFraction.ofDouble(sample.approximateRealValue(col - intCount))
                                ?: return SpatialWitnessOutcome.Rejected,
                        )
                    }
                    val bools = BooleanArray(source.numBoolVars) { sample.boolValue(it) }
                    val holds = checkNonlinearSource(discreteFormula, QfNraAssignment(bools, vals), arith)
                    if (checkStop()) return SpatialWitnessOutcome.Rejected
                    if (!holds) return SpatialWitnessOutcome.Refuted
                }
                return realScope.verify(source, sample, tol, checkStop, integerRows = true).failure()
            }
            fun checkSource(sample: Sample, checkStop: ExecutionControl): SpatialWitnessOutcome {
                refusal(sample, checkStop)?.let { return it }
                val outcome = goal?.accept(sample) ?: SpatialWitnessOutcome.Accepted(0.0, null, sample)
                if (outcome is SpatialWitnessOutcome.Accepted) incumbent = sample
                return outcome
            }
            fun guarded(check: () -> SpatialWitnessOutcome): SpatialWitnessOutcome = try {
                check()
            } catch (_: PolynomialInterrupted) {
                SpatialWitnessOutcome.Rejected
            } catch (failure: PolynomialResourceLimit) {
                scope.decline(failure.resource)
                SpatialWitnessOutcome.Rejected
            }
            val checker = SpatialWitnessChecker { point, _, checkStop ->
                val sample = build.toSample(point)
                if (sample == null) SpatialWitnessOutcome.Rejected else guarded { checkSource(sample, checkStop) }
            }
            val rays = goal?.let {
                NumericalSourceRays(source, if (it.maximize) it.objective.negated() else it.objective, tol) { id ->
                    backtrack.assumptions.intValueOrNull(id) != null
                }
            }?.takeIf { it.mayDescend }
            // The relaxation's own ray need not follow a product, so one is sought from the node's rounded point.
            val rayChecker = rays?.let { directions ->
                { primal: DoubleArray, _: DoubleArray, checkStop: ExecutionControl ->
                    val anchor = build.roundedPoint(primal, checkStop)?.let(build::toSample)
                    if (anchor == null || !directions.admits(anchor)) null else {
                        val outcome = guarded {
                            refusal(anchor, checkStop) ?: if (directions.descendFrom(anchor, checkStop)) {
                                checkSource(anchor, checkStop)
                                SpatialWitnessOutcome.Accepted(0.0, null, anchor)
                            } else SpatialWitnessOutcome.Rejected
                        }
                        (outcome as? SpatialWitnessOutcome.Accepted)?.witness
                    }
                }
            }
            runNumericalSpatialBnb(
                build = build,
                bakedFinite = bakedFinite,
                backtrack = backtrack.copy(nodeBudget = budget, cancellation = stop),
                sink = sink,
                config = SpatialBnbConfig(
                    numericalMode = true,
                    feasibilityTolerance = absTol,
                    operatorResidualAbsTol = absTol,
                    operatorResidualRelTol = relTol,
                    absoluteGap = goal?.absoluteGap ?: 0.0,
                    relativeGap = goal?.relativeGap ?: 0.0,
                    satisfactionOnly = goal == null,
                    discreteSource = source.numRealVars == 0,
                ),
                witnessChecker = checker,
                checkUnboundedRay = rayChecker,
                extraPrimalProposals = null,
                stop = stop,
                maxNodes = maxNodes,
            )
        }
    }
    sink.stop()
    val closed = when (terminal) {
        is BnbTerminal.Optimal, BnbTerminal.Infeasible, is BnbTerminal.ExhaustedByCutoff -> true
        else -> false
    }
    val dualBound = when (terminal) {
        is BnbTerminal.Optimal -> terminal.dualBound
        is BnbTerminal.ExhaustedByCutoff -> terminal.dualBound
        else -> Double.NEGATIVE_INFINITY
    }
    val reason = when {
        polynomial.timeout() || stop.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
        polynomial.cancellation() || backtrack.cancellation() -> TerminationReason.Cancelled
        scope.resource != null -> TerminationReason.RepresentationDeclined
        scope.stopped -> scope.reason()
        stop() -> TerminationReason.Cancelled
        budget?.exhausted() == true -> TerminationReason.BudgetExhausted
        terminal is BnbTerminal.Stopped -> terminal.reason
        else -> TerminationReason.RepresentationDeclined
    }
    return NumericalIntegerSearch(
        incumbent, closed && refutesNumerically && !stop(), dualBound, reason, sink.snapshot(), scope,
        unbounded = terminal is BnbTerminal.Unbounded && !stop(),
    )
}
