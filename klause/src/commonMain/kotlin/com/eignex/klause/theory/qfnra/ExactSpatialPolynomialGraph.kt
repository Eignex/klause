package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.BnbNode
import com.eignex.klause.bnb.BnbNodeLpResult
import com.eignex.klause.bnb.BnbPropagationOutcome
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.SpatialBnbAdapter
import com.eignex.klause.bnb.SpatialBnbConfig
import com.eignex.klause.bnb.SpatialColumnSpec
import com.eignex.klause.bnb.SpatialExpressionGraph
import com.eignex.klause.bnb.SpatialLinearRow
import com.eignex.klause.bnb.SpatialOpNode
import com.eignex.klause.bnb.SpatialWitnessChecker
import com.eignex.klause.bnb.SpatialWitnessOutcome
import com.eignex.klause.bnb.toOutwardLowerDouble
import com.eignex.klause.bnb.toOutwardUpperDouble
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.util.numbers.BigFraction

internal sealed interface ExactPolynomialGraphBuild {
    data class Ready(val graph: SpatialExpressionGraph) : ExactPolynomialGraphBuild
    data object Infeasible : ExactPolynomialGraphBuild
    data object Unsupported : ExactPolynomialGraphBuild
}

internal class PolynomialEnvelopeColumns(
    variables: Int,
    private val arithmetic: PolynomialArithmetic,
    private val addProduct: (Int, Int, Monomial) -> Int,
) {
    private val monomials = HashMap<Monomial, Int>()
    private val products = HashMap<Pair<Int, Int>, Int>()

    init {
        for (variable in 0 until variables) {
            arithmetic.step()
            monomials[Monomial.of(mapOf(variable to 1))] = variable
        }
    }

    fun column(monomial: Monomial): Int {
        monomials[monomial]?.let { return it }
        val factors = ArrayList<Int>()
        for (variable in monomial.variables) {
            repeat(monomial.exponent(variable)) {
                arithmetic.step()
                factors += variable
            }
        }
        var current = factors[0]
        var represented = Monomial.of(mapOf(factors[0] to 1))
        for (index in 1 until factors.size) {
            arithmetic.step()
            val next = factors[index]
            represented = represented.times(Monomial.of(mapOf(next to 1)))
            val pair = minOf(current, next) to maxOf(current, next)
            current = products.getOrPut(pair) { addProduct(pair.first, pair.second, represented) }
            if (represented !in monomials) monomials[represented] = current
        }
        return current
    }
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
internal fun buildExactPolynomialGraph(
    atoms: List<PolynomialAtom>,
    variables: Int,
    arithmetic: PolynomialArithmetic,
    extraOps: List<SpatialOpNode> = emptyList(),
    integerColumns: Set<Int> = emptySet(),
    requireProducts: Boolean = true,
): ExactPolynomialGraphBuild = try {
    buildExactPolynomialGraphChecked(atoms, variables, arithmetic, extraOps, integerColumns, requireProducts)
} catch (_: PolynomialResourceLimit) {
    ExactPolynomialGraphBuild.Unsupported
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
private fun buildExactPolynomialGraphChecked(
    atoms: List<PolynomialAtom>,
    variables: Int,
    arithmetic: PolynomialArithmetic,
    extraOps: List<SpatialOpNode>,
    integerColumns: Set<Int>,
    requireProducts: Boolean,
): ExactPolynomialGraphBuild {
    if (variables <= 0) {
        for (atom in atoms) {
            arithmetic.step()
            if (atom.relation == PolynomialRelation.NE) continue
            var constant = BigFraction.ZERO
            var hasVar = false
            for ((monomial, coefficient) in atom.polynomial.terms) {
                arithmetic.step()
                if (monomial == Monomial.ONE) constant = coefficient else hasVar = true
            }
            if (hasVar) return ExactPolynomialGraphBuild.Unsupported
            val violated = when (atom.relation) {
                PolynomialRelation.EQ -> !constant.isZero
                PolynomialRelation.GE -> constant.signum() < 0
                PolynomialRelation.GT -> constant.signum() <= 0
                PolynomialRelation.LE -> constant.signum() > 0
                PolynomialRelation.LT -> constant.signum() >= 0
                PolynomialRelation.NE -> false
            }
            if (violated) return ExactPolynomialGraphBuild.Infeasible
        }
        return ExactPolynomialGraphBuild.Unsupported
    }
    arithmetic.matrixCells(1, variables.toLong())
    val loExact = arrayOfNulls<BigFraction>(variables)
    val hiExact = arrayOfNulls<BigFraction>(variables)
    val strictLo = BooleanArray(variables)
    val strictHi = BooleanArray(variables)
    val ops = ArrayList<SpatialOpNode>()
    var columnCount = variables
    val lifts = PolynomialEnvelopeColumns(variables, arithmetic) { left, right, _ ->
        val resCol = columnCount++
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
        if (atom.relation == PolynomialRelation.NE) continue
        val cols = IntArray(atom.polynomial.terms.size)
        val coeffs = ArrayList<BigFraction>(atom.polynomial.terms.size)
        var rhs = BigFraction.ZERO
        var used = 0
        for ((monomial, coefficient) in atom.polynomial.terms) {
            arithmetic.step()
            if (!coefficient.fitsExactSpatialLp()) return ExactPolynomialGraphBuild.Unsupported
            if (monomial == Monomial.ONE) {
                rhs = coefficient.negated()
            } else {
                cols[used++] = lifts.column(monomial)
                coeffs.add(coefficient)
            }
        }
        if (!rhs.fitsExactSpatialLp()) return ExactPolynomialGraphBuild.Unsupported
        val rLo = when (atom.relation) {
            PolynomialRelation.GE, PolynomialRelation.GT, PolynomialRelation.EQ -> rhs
            else -> null
        }
        val rHi = when (atom.relation) {
            PolynomialRelation.LE, PolynomialRelation.LT, PolynomialRelation.EQ -> rhs
            else -> null
        }
        val rStrictLo = atom.relation == PolynomialRelation.GT
        val rStrictHi = atom.relation == PolynomialRelation.LT
        if (used == 0) {
            if ((rLo != null && (BigFraction.ZERO < rLo || (rStrictLo && BigFraction.ZERO == rLo))) ||
                (rHi != null && (BigFraction.ZERO > rHi || (rStrictHi && BigFraction.ZERO == rHi)))
            ) {
                return ExactPolynomialGraphBuild.Infeasible
            }
            continue
        }
        if (used == 1 && cols[0] < variables) {
            val c = cols[0]
            val a = coeffs[0]
            val inv = a.reciprocal()
            val bLo = if (a.signum() > 0) rLo?.times(inv) else rHi?.times(inv)
            val bHi = if (a.signum() > 0) rHi?.times(inv) else rLo?.times(inv)
            val bSLo = if (a.signum() > 0) rStrictLo else rStrictHi
            val bSHi = if (a.signum() > 0) rStrictHi else rStrictLo
            if (bLo != null && !bLo.fitsExactSpatialLp()) return ExactPolynomialGraphBuild.Unsupported
            if (bHi != null && !bHi.fitsExactSpatialLp()) return ExactPolynomialGraphBuild.Unsupported
            if (bLo != null) {
                val cur = loExact[c]
                if (cur == null || bLo > cur) {
                    loExact[c] = bLo
                    strictLo[c] = bSLo
                } else if (bLo == cur && bSLo) {
                    strictLo[c] = true
                }
            }
            if (bHi != null) {
                val cur = hiExact[c]
                if (cur == null || bHi < cur) {
                    hiExact[c] = bHi
                    strictHi[c] = bSHi
                } else if (bHi == cur && bSHi) {
                    strictHi[c] = true
                }
            }
            val lo = loExact[c]
            val hi = hiExact[c]
            if (lo != null && hi != null && (lo > hi || (lo == hi && (strictLo[c] || strictHi[c])))) {
                return ExactPolynomialGraphBuild.Infeasible
            }
            continue
        }
        rows.add(
            SpatialLinearRow(
                columns = cols.copyOf(used),
                coefficients = DoubleArray(used) { coeffs[it].toDouble() },
                exactCoefficients = coeffs,
                lower = rLo?.toOutwardLowerDouble() ?: Double.NEGATIVE_INFINITY,
                upper = rHi?.toOutwardUpperDouble() ?: Double.POSITIVE_INFINITY,
                exactLower = rLo,
                exactUpper = rHi,
                strictLower = rStrictLo,
                strictUpper = rStrictHi,
            ),
        )
    }
    if (requireProducts && ops.isEmpty() && extraOps.isEmpty()) {
        return ExactPolynomialGraphBuild.Unsupported
    }
    arithmetic.matrixCells(rows.size.toLong() + ops.size.toLong() + 1L, columnCount.toLong())
    val columns = ArrayList<SpatialColumnSpec>(columnCount)
    for (c in 0 until variables) {
        val kind = if (c in integerColumns) BnbColumnKind.INTEGER else BnbColumnKind.REAL
        val lo = loExact[c]
        val hi = hiExact[c]
        columns.add(
            SpatialColumnSpec(
                name = "x$c",
                kind = kind,
                lower = lo?.toOutwardLowerDouble() ?: Double.NEGATIVE_INFINITY,
                upper = hi?.toOutwardUpperDouble() ?: Double.POSITIVE_INFINITY,
                exactLower = lo,
                exactUpper = hi,
                strictLower = strictLo[c],
                strictUpper = strictHi[c],
            ),
        )
    }
    for (c in variables until columnCount) {
        columns.add(SpatialColumnSpec("_p$c", BnbColumnKind.REAL, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY))
    }
    for (extra in extraOps) {
        ops.add(SpatialOpNode(ops.size, extra.operator, extra.arguments, extra.result))
    }
    return ExactPolynomialGraphBuild.Ready(SpatialExpressionGraph(columns, rows, ops, objective = null))
}

// A search that only refutes or bounds the region, so it accepts no point.
private fun openRefuter(
    graph: SpatialExpressionGraph,
    work: QfNraWork,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
): SpatialBnbAdapter? =
    SpatialBnbAdapter.open(
        graph = graph,
        config = SpatialBnbConfig(numericalMode = false, satisfactionOnly = true, tuning = bnbTuning),
        witnessChecker = SpatialWitnessChecker { _, _, _ -> SpatialWitnessOutcome.Rejected },
        solveContext = LpSolveContext.Production,
        exactArithmetic = TranscendentalArithmetic(work),
        stop = work,
    )

internal fun checkExactPolynomialRegionInfeasible(
    atoms: List<PolynomialAtom>,
    variables: Int,
    arithmetic: PolynomialArithmetic,
    work: QfNraWork,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
): Boolean {
    val graph = when (val built = buildExactPolynomialGraph(atoms, variables, arithmetic)) {
        ExactPolynomialGraphBuild.Infeasible -> return true
        ExactPolynomialGraphBuild.Unsupported -> return false
        is ExactPolynomialGraphBuild.Ready -> built.graph
    }
    val adapter = openRefuter(graph, work, bnbTuning) ?: return false
    return adapter.use {
        val root = exactRootNode()
        when (it.syncToNode(root, work)) {
            is BnbPropagationOutcome.Infeasible -> true
            is BnbPropagationOutcome.Indeterminate, BnbPropagationOutcome.Paused -> false
            is BnbPropagationOutcome.Consistent -> {
                val res = it.solveNodeLp(root, null, work)
                work.envelopeQueries += it.lpQueries
                res is BnbNodeLpResult.Infeasible && res.exactCertified
            }
        }
    }
}

@Suppress("ReturnCount", "LongParameterList")
internal fun queryExactPolynomialBounds(
    atoms: List<PolynomialAtom>,
    variables: Int,
    queryVars: Set<Int>,
    arithmetic: PolynomialArithmetic,
    work: QfNraWork,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
): PolynomialLpBounds {
    val graph = when (val built = buildExactPolynomialGraph(atoms, variables, arithmetic)) {
        ExactPolynomialGraphBuild.Infeasible -> {
            work.envelopeRefutations++
            return PolynomialLpBounds(infeasible = true)
        }
        ExactPolynomialGraphBuild.Unsupported -> return PolynomialLpBounds()
        is ExactPolynomialGraphBuild.Ready -> built.graph
    }
    val adapter = openRefuter(graph, work, bnbTuning) ?: run {
        if (work()) arithmetic.checkpoint()
        return PolynomialLpBounds()
    }
    return adapter.use {
        val root = exactRootNode()
        when (it.syncToNode(root, work)) {
            is BnbPropagationOutcome.Infeasible -> {
                work.envelopeRefutations++
                return@use PolynomialLpBounds(infeasible = true)
            }
            BnbPropagationOutcome.Paused -> {
                arithmetic.checkpoint()
                return@use PolynomialLpBounds()
            }
            is BnbPropagationOutcome.Indeterminate -> {
                if (work()) arithmetic.checkpoint()
                return@use PolynomialLpBounds()
            }
            is BnbPropagationOutcome.Consistent -> Unit
        }
        val lower = HashMap<Int, BigFraction>()
        val upper = HashMap<Int, BigFraction>()
        var queriesBefore = it.lpQueries
        for (variable in queryVars) {
            require(variable in 0 until variables)
            for (isUpper in listOf(false, true)) {
                val (inf, bound) = it.probeExactBound(variable, isUpper, work)
                work.envelopeQueries += it.lpQueries - queriesBefore
                queriesBefore = it.lpQueries
                arithmetic.step()
                if (inf) {
                    work.envelopeRefutations++
                    return@use PolynomialLpBounds(infeasible = true)
                }
                if (bound != null) {
                    if (isUpper) upper[variable] = bound else lower[variable] = bound
                }
            }
        }
        if (work()) arithmetic.checkpoint()
        PolynomialLpBounds(lower, upper)
    }
}

// Resumable exact spatial-LP node tightener (exact FBBT + either one LP feasibility check or root OBBT probes).
// Retains its live SpatialBnbAdapter across cooperative slice pauses so unfinished deductions are never discarded.
@Suppress("LongParameterList")
internal class ExactPolynomialTighteningCursor(
    private val normalized: PolynomialFormula,
    private val condition: PolynomialCondition,
    private val boolCount: Int,
    private val variables: Int,
    private val queryVars: Set<Int>,
    private val integerColumns: Set<Int>,
    private val probeLpBounds: Boolean,
    private val requireProducts: Boolean,
    private val arithmetic: PolynomialArithmetic,
    private val work: QfNraWork,
    private val maxProbeWork: Long? = null,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
) : AutoCloseable {
    private var adapter: SpatialBnbAdapter? = null
    private var closed = false
    private var done = false

    val stats: QfNraStats get() = work.snapshot()

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private var cursor: Iterator<PolynomialLpBounds?>? = sequence<PolynomialLpBounds?> {
        val conditioned = if (condition.isEmpty) {
            normalized
        } else {
            normalized.conjoinCondition(condition, boolCount, variables, arithmetic)
        }
        val atoms = conditioned.forcedAtoms(arithmetic)
        if (atoms == null) {
            work.envelopeRefutations++
            yield(PolynomialLpBounds(infeasible = true))
            return@sequence
        }
        yield(null)
        val graph = when (val built = buildExactPolynomialGraph(
            atoms, variables, arithmetic, integerColumns = integerColumns, requireProducts = requireProducts,
        )) {
            ExactPolynomialGraphBuild.Infeasible -> {
                work.envelopeRefutations++
                yield(PolynomialLpBounds(infeasible = true))
                return@sequence
            }
            ExactPolynomialGraphBuild.Unsupported -> {
                yield(PolynomialLpBounds())
                return@sequence
            }
            is ExactPolynomialGraphBuild.Ready -> built.graph
        }
        if (!requireProducts && graph.linearRows.isEmpty() && graph.ops.isEmpty()) {
            val lower = HashMap<Int, BigFraction>()
            val upper = HashMap<Int, BigFraction>()
            for (variable in queryVars) {
                require(variable in 0 until variables)
                arithmetic.step()
                val col = graph.columns[variable]
                col.exactLower?.let { lower[variable] = it }
                col.exactUpper?.let { upper[variable] = it }
            }
            yield(PolynomialLpBounds(lower, upper))
            return@sequence
        }
        yield(null)
        val opened = openRefuter(graph, work, bnbTuning)
        if (opened == null) {
            if (work()) arithmetic.checkpoint()
            yield(PolynomialLpBounds())
            return@sequence
        }
        adapter = opened
        val root = exactRootNode()
        when (opened.syncToNode(root, work)) {
            is BnbPropagationOutcome.Infeasible -> {
                work.envelopeRefutations++
                yield(PolynomialLpBounds(infeasible = true))
                return@sequence
            }
            BnbPropagationOutcome.Paused -> {
                arithmetic.checkpoint()
                yield(PolynomialLpBounds())
                return@sequence
            }
            is BnbPropagationOutcome.Indeterminate -> {
                if (work()) arithmetic.checkpoint()
                yield(PolynomialLpBounds())
                return@sequence
            }
            is BnbPropagationOutcome.Consistent -> Unit
        }
        val lower = HashMap<Int, BigFraction>()
        val upper = HashMap<Int, BigFraction>()
        for (variable in queryVars) {
            require(variable in 0 until variables)
            arithmetic.step()
            val box = opened.currentExactBox(variable)
            box.lower?.let { lo -> lower[variable] = lo }
            box.upper?.let { hi -> upper[variable] = hi }
        }
        yield(null)
        var queriesBefore = opened.lpQueries
        if (!probeLpBounds) {
            val res = opened.solveNodeLp(root, null, work)
            work.envelopeQueries += opened.lpQueries - queriesBefore
            if (res is BnbNodeLpResult.Infeasible && res.exactCertified) {
                work.envelopeRefutations++
                yield(PolynomialLpBounds(infeasible = true))
                return@sequence
            }
            if (work()) arithmetic.checkpoint()
            yield(PolynomialLpBounds(lower, upper))
            return@sequence
        }
        val probeStart = work.spentWork
        for (variable in queryVars) {
            require(variable in 0 until variables)
            for (isUpper in listOf(false, true)) {
                if (maxProbeWork != null && work.spentWork - probeStart >= maxProbeWork) {
                    yield(PolynomialLpBounds(lower, upper))
                    return@sequence
                }
                val (inf, bound) = opened.probeExactBound(variable, isUpper, work)
                work.envelopeQueries += opened.lpQueries - queriesBefore
                queriesBefore = opened.lpQueries
                arithmetic.step()
                if (inf) {
                    work.envelopeRefutations++
                    yield(PolynomialLpBounds(infeasible = true))
                    return@sequence
                }
                if (bound != null) {
                    if (isUpper) {
                        if (upper[variable]?.let { prev -> bound < prev } != false) upper[variable] = bound
                    } else {
                        if (lower[variable]?.let { prev -> bound > prev } != false) lower[variable] = bound
                    }
                }
                yield(null)
            }
        }
        if (work()) arithmetic.checkpoint()
        yield(PolynomialLpBounds(lower, upper))
    }.iterator()

    @Suppress("ThrowsCount")
    fun next(): PolynomialLpBounds? {
        check(!closed) { "polynomial tightening cursor is closed" }
        if (done) return PolynomialLpBounds()
        val iter = cursor ?: return PolynomialLpBounds()
        val step = try {
            iter.next()
        } catch (_: TranscendentalInterrupted) {
            close()
            throw PolynomialInterrupted()
        } catch (stop: PolynomialInterrupted) {
            close()
            throw stop
        } catch (_: PolynomialResourceLimit) {
            PolynomialLpBounds()
        } catch (_: TranscendentalResourceLimit) {
            PolynomialLpBounds()
        }
        if (step != null) {
            done = true
            close()
        }
        return step
    }

    override fun close() {
        if (closed) return
        closed = true
        adapter?.close()
        adapter = null
        cursor = null
    }
}

private fun exactRootNode(): BnbNode = BnbNode(
    id = 0L,
    parent = null,
    depth = 0,
    boundChanges = emptyList(),
    localRows = emptyList(),
    dualBound = Double.NEGATIVE_INFINITY,
    exactDualBound = null,
    warmBasis = null,
    branchColumn = -1,
    branchUpper = false,
    branchFraction = Double.NaN,
    parentLpObjective = Double.NEGATIVE_INFINITY,
    estimate = Double.NEGATIVE_INFINITY,
)

private fun BigFraction.fitsExactSpatialLp(): Boolean = maxBitLength() <= MAX_EXACT_SPATIAL_LP_BITS
