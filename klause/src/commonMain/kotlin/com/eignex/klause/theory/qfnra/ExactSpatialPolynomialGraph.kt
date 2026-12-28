package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.ArithmeticResourceLimit
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.PolynomialTerm
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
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
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

internal sealed interface PureIntegerAtomTightening {
    data object Unchanged : PureIntegerAtomTightening
    data object Tautology : PureIntegerAtomTightening
    data object Infeasible : PureIntegerAtomTightening
    class Tightened(val atom: PolynomialAtom) : PureIntegerAtomTightening
}

// Tightens a signed pure-integer polynomial atom over Z by clearing denominators, dividing out
// coefficient content, and turning strict inequalities into exact non-strict ones.
// Every tightened inequality is strictly stronger over R and equivalent over Z.
@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
internal fun tightenPureIntegerAtom(
    atom: PolynomialAtom,
    integerColumns: Set<Int>,
    arithmetic: PolynomialArithmetic,
    maxBits: Int = MAX_EXACT_SPATIAL_LP_BITS,
): PureIntegerAtomTightening {
    if (integerColumns.isEmpty() || atom.relation == PolynomialRelation.NE) {
        return PureIntegerAtomTightening.Unchanged
    }
    val polyVars = atom.polynomial.variables
    for (v in polyVars) {
        arithmetic.step()
        if (v !in integerColumns) return PureIntegerAtomTightening.Unchanged
    }
    val terms = atom.polynomial.terms
    var lcm = BIG_ONE
    for (term in terms) {
        arithmetic.step()
        val den = term.coefficient.den
        if (den != BIG_ONE) {
            val g = lcm.gcd(den)
            lcm = (lcm / g) * den
            if (lcm.magnitudeBitLength() > maxBits) return PureIntegerAtomTightening.Unchanged
        }
    }
    var constant = BIG_ZERO
    val nonConst = ArrayList<Pair<Monomial, BigInt>>(terms.size)
    for (term in terms) {
        arithmetic.step()
        val scale = if (lcm == term.coefficient.den) BIG_ONE else lcm / term.coefficient.den
        val coeff = term.coefficient.num * scale
        if (coeff.magnitudeBitLength() > maxBits) return PureIntegerAtomTightening.Unchanged
        if (term.monomial == Monomial.ONE) {
            constant = coeff
        } else if (!coeff.isZero()) {
            nonConst.add(term.monomial to coeff)
        }
    }
    if (nonConst.isEmpty()) {
        val holds = when (atom.relation) {
            PolynomialRelation.EQ -> constant.isZero()
            PolynomialRelation.GE -> constant.signum() >= 0
            PolynomialRelation.GT -> constant.signum() > 0
            PolynomialRelation.LE -> constant.signum() <= 0
            PolynomialRelation.LT -> constant.signum() < 0
            PolynomialRelation.NE -> true
        }
        return if (holds) PureIntegerAtomTightening.Tautology else PureIntegerAtomTightening.Infeasible
    }
    var content = BIG_ZERO
    for ((_, coeff) in nonConst) {
        arithmetic.step()
        content = content.gcd(coeff.abs())
    }
    if (atom.relation == PolynomialRelation.EQ) {
        if (content > BIG_ONE && !constant.remainderOf(content).isZero()) {
            return PureIntegerAtomTightening.Infeasible
        }
        if (lcm == BIG_ONE && content == BIG_ONE) return PureIntegerAtomTightening.Unchanged
        val reducedConst = if (content > BIG_ONE) constant / content else constant
        val reducedTerms = ArrayList<PolynomialTerm>(nonConst.size + 1)
        if (!reducedConst.isZero()) {
            reducedTerms.add(PolynomialTerm(Monomial.ONE, BigFraction.of(reducedConst, BIG_ONE)))
        }
        for ((monomial, coeff) in nonConst) {
            arithmetic.step()
            val c = if (content > BIG_ONE) coeff / content else coeff
            reducedTerms.add(PolynomialTerm(monomial, BigFraction.of(c, BIG_ONE)))
        }
        return PureIntegerAtomTightening.Tightened(PolynomialAtom(Polynomial.of(reducedTerms), PolynomialRelation.EQ))
    }
    // `constant + content * Q rel 0`: round the constant term inward over Z so `rel` becomes non-strict.
    val nextRel: PolynomialRelation
    val tightenedConst: BigInt
    when (atom.relation) {
        PolynomialRelation.GE -> {
            nextRel = PolynomialRelation.GE
            tightenedConst = BigFraction.of(constant, content).floorInteger()
        }
        PolynomialRelation.GT -> {
            nextRel = PolynomialRelation.GE
            tightenedConst = BigFraction.of(constant - BIG_ONE, content).floorInteger()
        }
        PolynomialRelation.LE -> {
            nextRel = PolynomialRelation.LE
            tightenedConst = BigFraction.of(constant, content).ceilInteger()
        }
        PolynomialRelation.LT -> {
            nextRel = PolynomialRelation.LE
            tightenedConst = BigFraction.of(constant + BIG_ONE, content).ceilInteger()
        }
        PolynomialRelation.EQ, PolynomialRelation.NE -> return PureIntegerAtomTightening.Unchanged
    }
    if (lcm == BIG_ONE && content == BIG_ONE && nextRel == atom.relation && tightenedConst == constant) {
        return PureIntegerAtomTightening.Unchanged
    }
    val reducedTerms = ArrayList<PolynomialTerm>(nonConst.size + 1)
    if (!tightenedConst.isZero()) {
        reducedTerms.add(PolynomialTerm(Monomial.ONE, BigFraction.of(tightenedConst, BIG_ONE)))
    }
    for ((monomial, coeff) in nonConst) {
        arithmetic.step()
        val c = if (content > BIG_ONE) coeff / content else coeff
        reducedTerms.add(PolynomialTerm(monomial, BigFraction.of(c, BIG_ONE)))
    }
    return PureIntegerAtomTightening.Tightened(PolynomialAtom(Polynomial.of(reducedTerms), nextRel))
}

internal sealed interface ExactPolynomialGraphBuild {
    data class Ready(
        val graph: SpatialExpressionGraph,
        val provenance: ExactPolynomialGraphProvenance? = null,
    ) : ExactPolynomialGraphBuild
    class Infeasible(val coreAtoms: IntArray? = null) : ExactPolynomialGraphBuild
    data object Unsupported : ExactPolynomialGraphBuild
}

internal class ExactPolynomialGraphProvenance(
    val variables: Int,
    val loAtom: IntArray,
    val hiAtom: IntArray,
    val rowAtoms: IntArray,
    val graphAtomIndices: IntArray,
    val opVars: Array<IntArray>,
) {
    fun baseLpRowToAtom(graph: SpatialExpressionGraph): IntArray {
        val mapping = IntArrayList(graph.linearRows.size)
        for (i in graph.linearRows.indices) {
            val row = graph.linearRows[i]
            val atom = rowAtoms[i]
            val hasLo = row.exactLower != null || row.lower.isFinite()
            val hasHi = row.exactUpper != null || row.upper.isFinite()
            if (hasLo && hasHi && row.exactLower != null && row.exactLower == row.exactUpper) {
                mapping.add(atom)
            } else {
                if (hasLo) mapping.add(atom)
                if (hasHi) mapping.add(atom)
            }
        }
        return mapping.toIntArray()
    }

    fun realVarsForColumn(column: Int): IntArray = when {
        column in 0 until variables -> intArrayOf(column)
        column >= variables && column - variables < opVars.size -> opVars[column - variables]
        else -> EMPTY_INT_ARRAY
    }

    companion object {
        private val EMPTY_INT_ARRAY = IntArray(0)
    }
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
    integerColumns: Set<Int> = emptySet(),
    requireProducts: Boolean = true,
): ExactPolynomialGraphBuild = try {
    buildExactPolynomialGraphChecked(atoms, variables, arithmetic, integerColumns, requireProducts)
} catch (_: PolynomialResourceLimit) {
    ExactPolynomialGraphBuild.Unsupported
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
private fun buildExactPolynomialGraphChecked(
    atoms: List<PolynomialAtom>,
    variables: Int,
    arithmetic: PolynomialArithmetic,
    integerColumns: Set<Int>,
    requireProducts: Boolean,
): ExactPolynomialGraphBuild {
    if (variables <= 0) {
        for (atomIdx in atoms.indices) {
            val atom = atoms[atomIdx]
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
            if (violated) return ExactPolynomialGraphBuild.Infeasible(intArrayOf(atomIdx))
        }
        return ExactPolynomialGraphBuild.Unsupported
    }
    arithmetic.matrixCells(1, variables.toLong())
    val loExact = arrayOfNulls<BigFraction>(variables)
    val hiExact = arrayOfNulls<BigFraction>(variables)
    val strictLo = BooleanArray(variables)
    val strictHi = BooleanArray(variables)
    val loAtom = IntArray(variables) { -1 }
    val hiAtom = IntArray(variables) { -1 }
    val ops = ArrayList<SpatialOpNode>()
    val opVars = ArrayList<IntArray>()
    val liftedInteger = ArrayList<Boolean>()
    fun isIntegerColumn(col: Int): Boolean =
        if (col < variables) col in integerColumns else liftedInteger[col - variables]
    var columnCount = variables
    val lifts = PolynomialEnvelopeColumns(variables, arithmetic) { left, right, monomial ->
        val resCol = columnCount++
        val op = if (left == right) {
            SpatialOpNode(ops.size, NonlinearOperator.Square, intArrayOf(left), resCol)
        } else {
            SpatialOpNode(ops.size, NonlinearOperator.Product, intArrayOf(left, right), resCol)
        }
        ops.add(op)
        val vars = IntArray(monomial.variableCount) { monomial.variableAt(it) }
        opVars.add(vars)
        liftedInteger.add(isIntegerColumn(left) && isIntegerColumn(right))
        resCol
    }
    val rows = ArrayList<SpatialLinearRow>(atoms.size)
    val rowAtoms = IntArrayList(atoms.size)
    val graphAtomIndices = IntArrayList(atoms.size)
    for (atomIdx in atoms.indices) {
        val rawAtom = atoms[atomIdx]
        arithmetic.step()
        if (rawAtom.relation == PolynomialRelation.NE) continue
        val atom = when (val tightened = tightenPureIntegerAtom(rawAtom, integerColumns, arithmetic)) {
            PureIntegerAtomTightening.Infeasible -> return ExactPolynomialGraphBuild.Infeasible(intArrayOf(atomIdx))
            PureIntegerAtomTightening.Tautology -> continue
            PureIntegerAtomTightening.Unchanged -> rawAtom
            is PureIntegerAtomTightening.Tightened -> tightened.atom
        }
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
                return ExactPolynomialGraphBuild.Infeasible(intArrayOf(atomIdx))
            }
            continue
        }
        graphAtomIndices.add(atomIdx)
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
                    loAtom[c] = atomIdx
                } else if (bLo == cur && bSLo && !strictLo[c]) {
                    strictLo[c] = true
                    loAtom[c] = atomIdx
                }
            }
            if (bHi != null) {
                val cur = hiExact[c]
                if (cur == null || bHi < cur) {
                    hiExact[c] = bHi
                    strictHi[c] = bSHi
                    hiAtom[c] = atomIdx
                } else if (bHi == cur && bSHi && !strictHi[c]) {
                    strictHi[c] = true
                    hiAtom[c] = atomIdx
                }
            }
            val lo = loExact[c]
            val hi = hiExact[c]
            if (lo != null && hi != null && (lo > hi || (lo == hi && (strictLo[c] || strictHi[c])))) {
                val core = if (loAtom[c] == hiAtom[c]) intArrayOf(loAtom[c]) else intArrayOf(loAtom[c], hiAtom[c])
                return ExactPolynomialGraphBuild.Infeasible(core)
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
        rowAtoms.add(atomIdx)
    }
    if (requireProducts && ops.isEmpty()) {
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
        val kind = if (liftedInteger[c - variables]) BnbColumnKind.INTEGER else BnbColumnKind.REAL
        columns.add(SpatialColumnSpec("_p$c", kind, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY))
    }
    val graph = SpatialExpressionGraph(columns, rows, ops, objective = null)
    val provenance = ExactPolynomialGraphProvenance(
        variables = variables,
        loAtom = loAtom,
        hiAtom = hiAtom,
        rowAtoms = rowAtoms.toIntArray(),
        graphAtomIndices = graphAtomIndices.toIntArray(),
        opVars = opVars.toTypedArray(),
    )
    return ExactPolynomialGraphBuild.Ready(graph, provenance)
}

// A search that only refutes or bounds the region, so it accepts no point.
private fun openRefuter(
    graph: SpatialExpressionGraph,
    work: QfNraWork,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): SpatialBnbAdapter? =
    SpatialBnbAdapter.open(
        graph = graph,
        config = SpatialBnbConfig(
            numericalMode = false,
            satisfactionOnly = true,
            tuning = bnbTuning,
            lpEngineTuning = lpEngineTuning,
        ),
        witnessChecker = SpatialWitnessChecker { _, _, _ -> SpatialWitnessOutcome.Rejected },
        solveContext = LpSolveContext.Production.copy(tuning = lpEngineTuning),
        exactArithmetic = TranscendentalArithmetic(work),
        stop = work,
    )

// Returns a sound subset of input atom indices proving infeasibility, or null when not refuted.
@Suppress("LongParameterList")
internal fun checkExactPolynomialRegionInfeasibleCore(
    atoms: List<PolynomialAtom>,
    variables: Int,
    arithmetic: PolynomialArithmetic,
    work: QfNraWork,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    integerColumns: Set<Int> = emptySet(),
    requireProducts: Boolean = true,
): IntArray? {
    val ready = when (val built = buildExactPolynomialGraph(
        atoms, variables, arithmetic, integerColumns = integerColumns, requireProducts = requireProducts,
    )) {
        is ExactPolynomialGraphBuild.Infeasible -> return built.coreAtoms ?: IntArray(atoms.size) { it }
        ExactPolynomialGraphBuild.Unsupported -> return null
        is ExactPolynomialGraphBuild.Ready -> built
    }
    val graph = ready.graph
    val provenance = ready.provenance
    val adapter = openRefuter(graph, work, bnbTuning, lpEngineTuning) ?: return null
    return adapter.use {
        val root = exactRootNode()
        when (val synced = it.syncToNode(root, work)) {
            is BnbPropagationOutcome.Infeasible -> {
                val conflictCol = it.lastConflictColumn
                if (conflictCol != null && provenance != null) {
                    connectedComponentAtoms(
                        atoms,
                        provenance.graphAtomIndices,
                        provenance.realVarsForColumn(conflictCol),
                        variables,
                        arithmetic,
                    )
                } else {
                    provenance?.graphAtomIndices ?: IntArray(atoms.size) { idx -> idx }
                }
            }
            is BnbPropagationOutcome.Indeterminate, BnbPropagationOutcome.Paused -> null
            is BnbPropagationOutcome.Consistent -> {
                val res = it.solveNodeLp(root, null, work)
                work.envelopeQueries += it.lpQueries
                if (res is BnbNodeLpResult.Infeasible && res.exactCertified) {
                    extractLpInfeasibleCore(
                        atoms = atoms,
                        graph = graph,
                        provenance = provenance,
                        certified = res.evidence as? CertifiedLpResult,
                        fbbtChanges = synced.boundChanges,
                        variables = variables,
                        arithmetic = arithmetic,
                    )
                } else {
                    null
                }
            }
        }
    }
}

@Suppress("LongParameterList", "CyclomaticComplexMethod", "NestedBlockDepth")
private fun extractLpInfeasibleCore(
    atoms: List<PolynomialAtom>,
    graph: SpatialExpressionGraph,
    provenance: ExactPolynomialGraphProvenance?,
    certified: CertifiedLpResult?,
    fbbtChanges: List<com.eignex.klause.bnb.BnbBoundChange>,
    variables: Int,
    arithmetic: PolynomialArithmetic,
): IntArray {
    if (provenance == null) return IntArray(atoms.size) { it }
    val support = certified?.conflictSupport ?: return provenance.graphAtomIndices
    val fbbtCols = BooleanArray(graph.numColumns)
    for (change in fbbtChanges) {
        if (change.column in fbbtCols.indices) fbbtCols[change.column] = true
    }
    val baseRowAtoms = provenance.baseLpRowToAtom(graph)
    val directAtoms = IntArrayList()
    val seenDirect = BooleanArray(atoms.size)
    val seedRealVars = IntArrayList()
    var exactDirectOnly = true

    for ((rowIdx, _) in support.rows) {
        arithmetic.step()
        if (rowIdx in baseRowAtoms.indices) {
            val atomIdx = baseRowAtoms[rowIdx]
            if (!seenDirect[atomIdx]) {
                seenDirect[atomIdx] = true
                directAtoms.add(atomIdx)
            }
            for (v in atoms[atomIdx].polynomial.variables) seedRealVars.add(v)
        } else {
            exactDirectOnly = false
        }
    }
    for (cited in support.sides) {
        arithmetic.step()
        val col = cited.column
        when {
            col in 0 until variables && !fbbtCols[col] -> {
                val atomIdx = if (cited.upper) provenance.hiAtom[col] else provenance.loAtom[col]
                if (atomIdx >= 0) {
                    if (!seenDirect[atomIdx]) {
                        seenDirect[atomIdx] = true
                        directAtoms.add(atomIdx)
                    }
                    seedRealVars.add(col)
                } else {
                    exactDirectOnly = false
                }
            }
            col >= graph.numColumns -> {
                // Slack columns sit after graph columns, 1-to-1 with LP rows.
                val slackRow = col - graph.numColumns
                if (slackRow in baseRowAtoms.indices) {
                    val atomIdx = baseRowAtoms[slackRow]
                    if (!seenDirect[atomIdx]) {
                        seenDirect[atomIdx] = true
                        directAtoms.add(atomIdx)
                    }
                    for (v in atoms[atomIdx].polynomial.variables) seedRealVars.add(v)
                } else {
                    exactDirectOnly = false
                }
            }
            else -> {
                exactDirectOnly = false
                for (v in provenance.realVarsForColumn(col)) seedRealVars.add(v)
            }
        }
    }
    if (exactDirectOnly && directAtoms.size > 0) return directAtoms.toIntArray()
    if (seedRealVars.size == 0) return provenance.graphAtomIndices
    return connectedComponentAtoms(
        atoms,
        provenance.graphAtomIndices,
        seedRealVars.toIntArray(),
        variables,
        arithmetic,
    )
}

internal fun connectedComponentAtoms(
    atoms: List<PolynomialAtom>,
    candidateIndices: IntArray,
    seedVars: IntArray,
    variables: Int,
    arithmetic: PolynomialArithmetic,
): IntArray {
    if (seedVars.isEmpty() || variables <= 0) return candidateIndices
    val varToAtoms = Array(variables) { IntArrayList() }
    for (pos in candidateIndices.indices) {
        arithmetic.step()
        val atomIdx = candidateIndices[pos]
        for (v in atoms[atomIdx].polynomial.variables) {
            arithmetic.step()
            if (v in 0 until variables) varToAtoms[v].add(atomIdx)
        }
    }
    val visitedVar = BooleanArray(variables)
    val visitedAtom = BooleanArray(atoms.size)
    val queue = IntArrayDeque()
    for (v in seedVars) {
        if (v in 0 until variables && !visitedVar[v]) {
            visitedVar[v] = true
            queue.addLast(v)
        }
    }
    val result = IntArrayList()
    while (queue.isNotEmpty()) {
        arithmetic.step()
        val v = queue.removeFirst()
        val adj = varToAtoms[v]
        for (i in 0 until adj.size) {
            arithmetic.step()
            val atomIdx = adj[i]
            if (visitedAtom[atomIdx]) continue
            visitedAtom[atomIdx] = true
            result.add(atomIdx)
            for (u in atoms[atomIdx].polynomial.variables) {
                arithmetic.step()
                if (u in 0 until variables && !visitedVar[u]) {
                    visitedVar[u] = true
                    queue.addLast(u)
                }
            }
        }
    }
    return if (result.size > 0) result.toIntArray() else candidateIndices
}

@Suppress("ReturnCount", "LongParameterList")
internal fun queryExactPolynomialBounds(
    atoms: List<PolynomialAtom>,
    variables: Int,
    queryVars: Set<Int>,
    arithmetic: PolynomialArithmetic,
    work: QfNraWork,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): PolynomialLpBounds {
    val ready = when (val built = buildExactPolynomialGraph(atoms, variables, arithmetic)) {
        is ExactPolynomialGraphBuild.Infeasible -> {
            work.envelopeRefutations++
            return PolynomialLpBounds(infeasible = true, coreAtomIndices = built.coreAtoms)
        }
        ExactPolynomialGraphBuild.Unsupported -> return PolynomialLpBounds()
        is ExactPolynomialGraphBuild.Ready -> built
    }
    val graph = ready.graph
    val provenance = ready.provenance
    val adapter = openRefuter(graph, work, bnbTuning, lpEngineTuning) ?: run {
        if (work()) arithmetic.checkpoint()
        return PolynomialLpBounds()
    }
    return adapter.use {
        val root = exactRootNode()
        when (it.syncToNode(root, work)) {
            is BnbPropagationOutcome.Infeasible -> {
                work.envelopeRefutations++
                val conflictCol = it.lastConflictColumn
                val core = if (conflictCol != null && provenance != null) {
                    connectedComponentAtoms(
                        atoms,
                        provenance.graphAtomIndices,
                        provenance.realVarsForColumn(conflictCol),
                        variables,
                        arithmetic,
                    )
                } else {
                    provenance?.graphAtomIndices
                }
                return@use PolynomialLpBounds(infeasible = true, coreAtomIndices = core)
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
                    return@use PolynomialLpBounds(infeasible = true, coreAtomIndices = provenance?.graphAtomIndices)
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
    private val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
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
            is ExactPolynomialGraphBuild.Infeasible -> {
                work.envelopeRefutations++
                yield(PolynomialLpBounds(infeasible = true, coreAtomIndices = built.coreAtoms))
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
        val opened = openRefuter(graph, work, bnbTuning, lpEngineTuning)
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
        } catch (_: ArithmeticResourceLimit) {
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
