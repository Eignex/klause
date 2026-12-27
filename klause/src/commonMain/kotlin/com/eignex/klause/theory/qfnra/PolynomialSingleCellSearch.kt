package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.PolynomialTerm
import com.eignex.klause.arithmetic.polynomial.RationalPolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.ceilInteger
import com.eignex.klause.arithmetic.polynomial.exactInteger
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.SparseCoefficients
import com.eignex.klause.util.awaitResult
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum

internal class PolynomialSingleCellSearch(
    val point: Map<Int, AlgebraicReal>?,
    val conflictCoreAtoms: IntArray? = null,
)

// Conflict-driven single-cell CAD / model-constructing search for polynomial conjunctions over the reals.
// Constructs a sample point one coordinate at a time; when a level has no feasible value over the current
// partial point, extracts a minimal covering conflict, projects only the participating polynomials with
// exact subresultants and point-localized reducta (preserving nullification and multiple-root delineability),
// generalizes the sample point to a single cylindrical algebraic cell (Brown & Kosta, JSC 2015,
// https://doi.org/10.1016/j.jsc.2014.09.024; Jovanovic & de Moura, IJCAR 2012,
// https://doi.org/10.1007/978-3-642-31365-3_27), learns the cell exclusion, and backjumps directly to the
// highest variable participating in the learned cell.
@Suppress("LongParameterList")
internal fun prepareSingleCellCadSearch(
    formula: PolynomialFormula,
    region: PolynomialBooleanRegion,
    realCount: Int,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
    work: QfNraWork,
    fixed: Map<Int, BigFraction>,
    subresultantCache: ProjectionSubresultantCache? = null,
    integerCoordinates: Set<Int> = emptySet(),
): Iterator<PolynomialSingleCellSearch?> = sequence {
    val solver = SingleCellCadSolver.create(
        formula = formula,
        region = region,
        realCount = realCount,
        arithmetic = arithmetic,
        algebraic = algebraic,
        work = work,
        fixed = fixed,
        subresultantCache = subresultantCache,
        integerCoordinates = integerCoordinates,
    )
    if (solver is SingleCellInit.Decided) {
        yield(solver.result)
        return@sequence
    }
    val engine = (solver as SingleCellInit.Ready).solver
    yield(with(engine) { runSearch() })
}.iterator()

private sealed interface SingleCellInit {
    class Decided(val result: PolynomialSingleCellSearch) : SingleCellInit
    class Ready(val solver: SingleCellCadSolver) : SingleCellInit
}

private class ActiveAtom(
    val atomId: Int,
    val polynomial: Polynomial,
    val relation: PolynomialRelation,
    val level: Int,
    val isEquation: Boolean,
) {
    fun holds(sign: Int): Boolean = PolynomialAtom(polynomial, relation).holds(sign)
}

private data class RootExpr(val polynomial: Polynomial, val rootIndex: Int)

private sealed interface LevelCell {
    class Section(val root: RootExpr) : LevelCell
    class Sector(val lower: RootExpr?, val upper: RootExpr?) : LevelCell
}

private class LearnedCell(
    val topLevel: Int,
    val topCell: LevelCell,
    val guardLevels: IntArray,
    val guardCells: Array<LevelCell>,
    val coreAtoms: IntArray,
)

private class SpecializedPoly(
    val original: Polynomial,
    val effectiveDegree: Int,
    val effectiveReductum: Polynomial,
    val effectiveLeadingCoeff: Polynomial?,
    val vanishingCoeffs: List<Polynomial>,
    val constantSign: Int,
    var roots: List<AlgebraicReal>? = null,
    var sectorSigns: IntArray? = null,
)

private class InfeasibleInterval(
    val lower: AlgebraicReal?,
    val lowerClosed: Boolean,
    val lowerPoly: Polynomial?,
    val lowerRootIdx: Int,
    val upper: AlgebraicReal?,
    val upperClosed: Boolean,
    val upperPoly: Polynomial?,
    val upperRootIdx: Int,
    val sourceAtom: ActiveAtom?,
    val sourceCell: LearnedCell?,
) {
    val isFullLine: Boolean get() = lower == null && upper == null
}

private sealed interface RootRejector {
    class Atom(val atom: ActiveAtom) : RootRejector
    class Cell(val cell: LearnedCell) : RootRejector
    class IntegerGap(val floor: BigInt) : RootRejector
}

// Fast array-backed Map<Int, AlgebraicReal> for AlgebraicArithmetic point evaluations without boxing lookups.
private class VariableAssignmentMap(realCount: Int) : AbstractMap<Int, AlgebraicReal>() {
    private val slots = arrayOfNulls<AlgebraicReal>(realCount)
    private var count = 0

    override val size: Int get() = count

    override fun get(key: Int): AlgebraicReal? = if (key in slots.indices) slots[key] else null

    override fun containsKey(key: Int): Boolean = key in slots.indices && slots[key] != null

    fun set(variable: Int, value: AlgebraicReal) {
        if (slots[variable] == null) count++
        slots[variable] = value
    }

    fun clear(variable: Int) {
        if (slots[variable] != null) {
            slots[variable] = null
            count--
        }
    }

    override val entries: Set<Map.Entry<Int, AlgebraicReal>>
        get() {
            val result = LinkedHashSet<Map.Entry<Int, AlgebraicReal>>(count)
            for (i in slots.indices) {
                val v = slots[i] ?: continue
                result.add(SimpleEntry(i, v))
            }
            return result
        }

    private class SimpleEntry(override val key: Int, override val value: AlgebraicReal) :
        Map.Entry<Int, AlgebraicReal>
}

@Suppress("TooManyFunctions", "LargeClass")
private class SingleCellCadSolver(
    private val realCount: Int,
    private val activeOrder: IntArray,
    private val varToLevel: IntArray,
    private val levelAtoms: Array<List<ActiveAtom>>,
    private val fixed: Map<Int, BigFraction>,
    private val fixedAtomIdsByLevel: Array<IntArray>,
    private val arithmetic: PolynomialArithmetic,
    private val algebraic: AlgebraicArithmetic,
    private val work: QfNraWork,
    private val subresultantCache: ProjectionSubresultantCache?,
    private val integerVars: BooleanArray?,
) {
    private val depth = activeOrder.size
    private val univariate = RationalPolynomialArithmetic(arithmetic)
    private val assignment = arrayOfNulls<AlgebraicReal>(depth)
    private val coordinates = VariableAssignmentMap(realCount)
    private val learnedCells = Array(depth) { ArrayList<LearnedCell>() }
    private val levelSpecCache = Array(depth) { HashMap<Polynomial, SpecializedPoly>() }
    private val trialZero = algebraic.rational(BigFraction.ZERO)
    private val trialOne = algebraic.rational(BigFraction.ONE)
    private val trialMinusOne = algebraic.rational(BigFraction.MINUS_ONE)
    private var lastYieldWork = work.spentWork
    private var integerGapExclusions = 0

    private fun isIntegerVar(variable: Int): Boolean = integerVars != null && integerVars[variable]
    private val allowIntegerGap: Boolean get() = integerGapExclusions < QFNRA_INTEGER_GAP_CONFLICTS_PER_REGION

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    suspend fun SequenceScope<PolynomialSingleCellSearch?>.runSearch(): PolynomialSingleCellSearch {
        var level = 0
        while (level < depth) {
            if (work.spentWork - lastYieldWork >= QFNRA_CELL_SEARCH_YIELD_WORK) {
                yield(null)
                lastYieldWork = work.spentWork
            }
            arithmetic.step()
            val variable = activeOrder[level]
            val fixedValue = fixed[variable]
            if (fixedValue != null) {
                if (isIntegerVar(variable) && !fixedValue.isInteger) {
                    val coreSet = IntArrayList()
                    for (id in fixedAtomIdsByLevel[level]) coreSet.add(id)
                    lastRootCore = deduplicateSorted(coreSet)
                    return PolynomialSingleCellSearch(null, lastRootCore)
                }
                val fixedReal = algebraic.rational(fixedValue)
                val activeLearned = activeLearnedCellsAt(level)
                val rejector = findRejectorAtPoint(level, fixedReal, levelAtoms[level], activeLearned)
                if (rejector == null) {
                    assign(level, fixedReal)
                    level++
                    continue
                }
                val nextLevel = explainFixedConflict(level, variable, fixedValue, rejector)
                if (nextLevel < 0) return PolynomialSingleCellSearch(null, lastRootCore)
                level = nextLevel
                continue
            }
            val atoms = levelAtoms[level]
            val constantFail = findConstantFailure(level, atoms)
            if (constantFail != null) {
                val nextLevel = explainSingleAtomConflict(level, constantFail)
                if (nextLevel < 0) return PolynomialSingleCellSearch(null, lastRootCore)
                level = nextLevel
                continue
            }
            val activeLearned = activeLearnedCellsAt(level)
            val eq = selectSimplestEquation(level, atoms)
            if (eq != null) {
                work.equationalRootLevels?.let { count ->
                    work.equationalRootLevels = count + minOf(1L, Long.MAX_VALUE - count)
                }
                val eqSpec = specializePoly(level, eq.polynomial)
                val eqRoots = ensureRoots(level, eqSpec)
                if (eqRoots.isEmpty()) {
                    val nextLevel = explainSingleAtomConflict(level, eq)
                    if (nextLevel < 0) return PolynomialSingleCellSearch(null, lastRootCore)
                    level = nextLevel
                    continue
                }
                val integerVar = isIntegerVar(variable)
                val enforceInteger = integerVar && allowIntegerGap
                val orderedRoots = orderCandidateRoots(eqRoots, preferIntegers = integerVar)
                val rejectors = arrayOfNulls<RootRejector>(eqRoots.size)
                var chosen: AlgebraicReal? = null
                for (rootIdx in orderedRoots) {
                    arithmetic.step()
                    val candidate = eqRoots[rootIdx]
                    val rej = if (enforceInteger && algebraic.exactInteger(candidate) == null) {
                        RootRejector.IntegerGap(algebraic.ceilInteger(candidate) - BIG_ONE)
                    } else {
                        findRejectorAtPoint(level, candidate, atoms, activeLearned, skipAtom = eq)
                    }
                    if (rej == null) {
                        chosen = candidate
                        break
                    }
                    rejectors[rootIdx] = rej
                }
                if (chosen != null) {
                    assign(level, chosen)
                    level++
                    continue
                }
                val nextLevel = explainEquationalConflict(level, eq, eqSpec, eqRoots, rejectors)
                if (nextLevel < 0) return PolynomialSingleCellSearch(null, lastRootCore)
                level = nextLevel
                continue
            }
            val trial = tryQuickRationalSamples(level, atoms, activeLearned)
            if (trial != null) {
                assign(level, trial)
                level++
                continue
            }
            val intervals = collectInfeasibleIntervals(level, atoms, activeLearned)
            val fullLine = selectSimplestFullLine(intervals)
            if (fullLine != null) {
                val nextLevel = explainFullLineInterval(level, fullLine)
                if (nextLevel < 0) return PolynomialSingleCellSearch(null, lastRootCore)
                level = nextLevel
                continue
            }
            val enforceInteger = isIntegerVar(variable) && allowIntegerGap
            val sample = findFeasibleSampleFromIntervals(intervals, requireInteger = enforceInteger)
            if (sample != null) {
                assign(level, sample)
                level++
                continue
            }
            val coverSource = if (enforceInteger) augmentWithIntegerGapIntervals(variable, intervals) else intervals
            val cover = computeMinimalCover(coverSource)
            if (cover.any { it.sourceAtom == null && it.sourceCell == null }) integerGapExclusions++
            val nextLevel = explainCoverConflict(level, cover)
            if (nextLevel < 0) return PolynomialSingleCellSearch(null, lastRootCore)
            level = nextLevel
        }
        return PolynomialSingleCellSearch(buildWitness())
    }

    private var lastRootCore: IntArray = EMPTY_INT_ARRAY

    private fun assign(level: Int, value: AlgebraicReal) {
        assignment[level] = value
        coordinates.set(activeOrder[level], value)
        if (work.liftedCells < Long.MAX_VALUE) work.liftedCells++
    }

    private fun backjumpTo(targetLevel: Int, fromLevel: Int) {
        for (j in targetLevel until fromLevel) {
            arithmetic.step()
            assignment[j] = null
            coordinates.clear(activeOrder[j])
        }
        for (j in targetLevel + 1..minOf(fromLevel, depth - 1)) {
            arithmetic.step()
            levelSpecCache[j].clear()
        }
    }

    private fun buildWitness(): Map<Int, AlgebraicReal> {
        val result = HashMap<Int, AlgebraicReal>(realCount)
        for (v in 0 until realCount) {
            arithmetic.step()
            val lvl = varToLevel[v]
            result[v] = if (lvl >= 0) checkNotNull(assignment[lvl]) else {
                algebraic.rational(fixed[v] ?: BigFraction.ZERO)
            }
        }
        return result
    }

    private fun activeLearnedCellsAt(level: Int): List<LearnedCell> {
        val cells = learnedCells[level]
        if (cells.isEmpty()) return emptyList()
        val active = ArrayList<LearnedCell>()
        for (i in cells.indices) {
            arithmetic.step()
            val cell = cells[i]
            if (isGuardSatisfied(cell)) active.add(cell)
        }
        return active
    }

    private fun isGuardSatisfied(cell: LearnedCell): Boolean {
        val levels = cell.guardLevels
        val guards = cell.guardCells
        for (i in levels.indices) {
            arithmetic.step()
            val lvl = levels[i]
            val value = checkNotNull(assignment[lvl])
            if (!pointInLevelCell(lvl, value, guards[i])) return false
        }
        return true
    }

    private fun pointInLevelCell(level: Int, value: AlgebraicReal, cell: LevelCell): Boolean = when (cell) {
        is LevelCell.Section -> {
            val poly = cell.root.polynomial
            val prev = assignment[level]
            val variable = activeOrder[level]
            coordinates.set(variable, value)
            val sign = try {
                algebraic.signAt(poly, coordinates)
            } finally {
                if (prev != null) coordinates.set(variable, prev) else coordinates.clear(variable)
            }
            if (sign != 0) {
                false
            } else if (poly.degree(variable) == 1) {
                true
            } else {
                val roots = rootsSync(level, poly)
                val target = roots[cell.root.rootIndex - 1]
                algebraic.compare(value, target) == 0
            }
        }
        is LevelCell.Sector -> {
            val lower = cell.lower
            if (lower != null) {
                val roots = rootsSync(level, lower.polynomial)
                if (algebraic.compare(value, roots[lower.rootIndex - 1]) <= 0) return false
            }
            val upper = cell.upper
            if (upper != null) {
                val roots = rootsSync(level, upper.polynomial)
                if (algebraic.compare(value, roots[upper.rootIndex - 1]) >= 0) return false
            }
            true
        }
    }

    private fun findRejectorAtPoint(
        level: Int,
        candidate: AlgebraicReal,
        atoms: List<ActiveAtom>,
        activeLearned: List<LearnedCell>,
        skipAtom: ActiveAtom? = null,
    ): RootRejector? {
        val variable = activeOrder[level]
        coordinates.set(variable, candidate)
        try {
            var bestAtom: ActiveAtom? = null
            for (i in atoms.indices) {
                arithmetic.step()
                val atom = atoms[i]
                if (atom === skipAtom) continue
                val sign = algebraic.signAt(atom.polynomial, coordinates)
                if (!atom.holds(sign)) {
                    if (bestAtom == null || isSimplerAtom(atom, bestAtom)) bestAtom = atom
                }
            }
            if (bestAtom != null) return RootRejector.Atom(bestAtom)
        } finally {
            coordinates.clear(variable)
        }
        var bestCell: LearnedCell? = null
        for (i in activeLearned.indices) {
            arithmetic.step()
            val cell = activeLearned[i]
            if (pointInLevelCell(level, candidate, cell.topCell)) {
                if (bestCell == null || cell.coreAtoms.size < bestCell.coreAtoms.size) bestCell = cell
            }
        }
        return bestCell?.let { RootRejector.Cell(it) }
    }

    private fun tryQuickRationalSamples(
        level: Int,
        atoms: List<ActiveAtom>,
        activeLearned: List<LearnedCell>,
    ): AlgebraicReal? {
        val trials = arrayOf(trialZero, trialOne, trialMinusOne)
        for (trial in trials) {
            arithmetic.step()
            if (findRejectorAtPoint(level, trial, atoms, activeLearned) == null) return trial
        }
        return null
    }

    private fun findConstantFailure(level: Int, atoms: List<ActiveAtom>): ActiveAtom? {
        var best: ActiveAtom? = null
        for (i in atoms.indices) {
            arithmetic.step()
            val atom = atoms[i]
            val spec = specializePoly(level, atom.polynomial)
            if (spec.effectiveDegree <= 0 && !atom.holds(spec.constantSign)) {
                if (best == null || isSimplerAtom(atom, best)) best = atom
            }
        }
        return best
    }

    private fun selectSimplestEquation(level: Int, atoms: List<ActiveAtom>): ActiveAtom? {
        var best: ActiveAtom? = null
        var bestDeg = Int.MAX_VALUE
        for (i in atoms.indices) {
            arithmetic.step()
            val atom = atoms[i]
            if (!atom.isEquation) continue
            val spec = specializePoly(level, atom.polynomial)
            if (spec.effectiveDegree <= 0) continue
            if (best == null || spec.effectiveDegree < bestDeg ||
                (spec.effectiveDegree == bestDeg && isSimplerAtom(atom, best))
            ) {
                best = atom
                bestDeg = spec.effectiveDegree
            }
        }
        return best
    }

    private fun isSimplerAtom(candidate: ActiveAtom, current: ActiveAtom): Boolean {
        val v = activeOrder[candidate.level]
        val d1 = candidate.polynomial.degree(v)
        val d2 = current.polynomial.degree(v)
        if (d1 != d2) return d1 < d2
        return candidate.polynomial.termCount < current.polynomial.termCount
    }

    private fun isSimplerPoly(candidate: Polynomial, current: Polynomial, variable: Int): Boolean {
        val d1 = candidate.degree(variable)
        val d2 = current.degree(variable)
        if (d1 != d2) return d1 < d2
        return candidate.termCount < current.termCount
    }

    private fun orderCandidateRoots(roots: List<AlgebraicReal>, preferIntegers: Boolean = false): IntArray {
        val order = IntArray(roots.size) { it }
        if (roots.size <= 1) return order
        val isInt = if (preferIntegers) BooleanArray(roots.size) { algebraic.exactInteger(roots[it]) != null } else null
        val boxed = Array(roots.size) { it }
        boxed.sortWith { a, b ->
            arithmetic.step()
            if (isInt != null && isInt[a] != isInt[b]) return@sortWith if (isInt[a]) -1 else 1
            val ra = roots[a]
            val rb = roots[b]
            val ratA = if (ra.rational != null) 0 else 1
            val ratB = if (rb.rational != null) 0 else 1
            if (ratA != ratB) return@sortWith ratA.compareTo(ratB)
            val degA = ra.definingPolynomial.degree
            val degB = rb.definingPolynomial.degree
            if (degA != degB) return@sortWith degA.compareTo(degB)
            a.compareTo(b)
        }
        for (i in boxed.indices) order[i] = boxed[i]
        return order
    }

    private fun specializePoly(level: Int, polynomial: Polynomial): SpecializedPoly {
        levelSpecCache[level][polynomial]?.let { return it }
        val variable = activeOrder[level]
        val coefficients = arithmetic.coefficients(polynomial, variable)
        val vanishing = ArrayList<Polynomial>()
        var effectiveDegree = -1
        var leadingCoeff: Polynomial? = null
        var constantSign = 0
        if (coefficients is SparseCoefficients<*>) {
            for (idx in coefficients.storedCount - 1 downTo 0) {
                arithmetic.step()
                val deg = coefficients.degreeAt(idx)
                val coeff = coefficients[deg]
                val s = algebraic.signAt(coeff, coordinates)
                if (s != 0) {
                    effectiveDegree = deg
                    leadingCoeff = coeff
                    if (deg == 0) constantSign = s
                    break
                }
                vanishing.add(coeff)
            }
        } else {
            for (deg in coefficients.lastIndex downTo 0) {
                arithmetic.step()
                val coeff = coefficients[deg]
                if (coeff.isZero) continue
                val s = algebraic.signAt(coeff, coordinates)
                if (s != 0) {
                    effectiveDegree = deg
                    leadingCoeff = coeff
                    if (deg == 0) constantSign = s
                    break
                }
                vanishing.add(coeff)
            }
        }
        val origDeg = polynomial.degree(variable)
        val reductum = when {
            effectiveDegree < 0 -> Polynomial.ZERO
            effectiveDegree == origDeg -> polynomial
            else -> {
                val kept = ArrayList<PolynomialTerm>()
                for (term in polynomial.terms) {
                    arithmetic.step()
                    if (term.monomial.exponent(variable) <= effectiveDegree) kept.add(term)
                }
                Polynomial.of(kept)
            }
        }
        val spec = SpecializedPoly(
            original = polynomial,
            effectiveDegree = effectiveDegree,
            effectiveReductum = reductum,
            effectiveLeadingCoeff = leadingCoeff,
            vanishingCoeffs = vanishing,
            constantSign = constantSign,
        )
        levelSpecCache[level][polynomial] = spec
        return spec
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.ensureRoots(
        level: Int,
        spec: SpecializedPoly,
    ): List<AlgebraicReal> {
        spec.roots?.let { return it }
        val computed = computeRoots(level, spec)
        spec.roots = computed
        return computed
    }

    private fun rootsSync(level: Int, polynomial: Polynomial): List<AlgebraicReal> {
        val spec = specializePoly(level, polynomial)
        spec.roots?.let { return it }
        val variable = activeOrder[level]
        val roots = if (spec.effectiveDegree <= 0) {
            emptyList()
        } else {
            val specialized = algebraic.specialize(spec.effectiveReductum, variable, coordinates)
            if (specialized.isZero || specialized.degree == 0) emptyList()
            else snapRationalRoots(algebraic.roots(specialized))
        }
        spec.roots = roots
        return roots
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.computeRoots(
        level: Int,
        spec: SpecializedPoly,
    ): List<AlgebraicReal> {
        if (spec.effectiveDegree <= 0) return emptyList()
        val variable = activeOrder[level]
        val specialized = algebraic.specialize(spec.effectiveReductum, variable, coordinates)
        if (specialized.isZero || specialized.degree == 0) return emptyList()
        if (specialized.degree == 1) {
            val coeffs = specialized.coefficients(algebraic)
            val c0 = coeffs[0].rational
            val c1 = coeffs[1].rational
            if (c0 != null && c1 != null) {
                return listOf(algebraic.rational(c0.negated() * c1.reciprocal()))
            }
        }
        return snapRationalRoots(awaitResult(algebraic.prepareRoots(specialized)))
    }

    private fun snapRationalRoots(roots: List<AlgebraicReal>): List<AlgebraicReal> {
        if (roots.isEmpty()) return roots
        var snapped: ArrayList<AlgebraicReal>? = null
        for (i in roots.indices) {
            arithmetic.step()
            val root = roots[i]
            val simplified = snapRationalRoot(root)
            if (simplified !== root) {
                if (snapped == null) {
                    snapped = ArrayList(roots.size)
                    for (j in 0 until i) snapped.add(roots[j])
                }
            }
            snapped?.add(simplified)
        }
        return snapped ?: roots
    }

    private fun snapRationalRoot(root: AlgebraicReal): AlgebraicReal {
        if (root.rational != null) return root
        val poly = root.definingPolynomial
        if (poly.sparse) return root
        val mid = (root.lowerBound + root.upperBound) * BigFraction.ofLong(2).reciprocal()
        if (univariate.evaluate(poly, mid).isZero) return algebraic.rational(mid)
        val loInt = root.lowerBound.floor() + BigFraction.ONE
        val hiInt = root.upperBound.ceil() - BigFraction.ONE
        if (loInt <= hiInt && hiInt - loInt <= SNAP_INTEGER_SPAN) {
            var candidate = loInt
            while (candidate <= hiInt) {
                arithmetic.step()
                if (univariate.evaluate(poly, candidate).isZero) return algebraic.rational(candidate)
                candidate += BigFraction.ONE
            }
        }
        return root
    }

    private fun ensureSectorSigns(level: Int, spec: SpecializedPoly, roots: List<AlgebraicReal>): IntArray {
        spec.sectorSigns?.let { return it }
        val variable = activeOrder[level]
        val signs = IntArray(roots.size + 1)
        for (i in 0..roots.size) {
            arithmetic.step()
            val sample = algebraic.rational(
                algebraic.sampleBetween(roots.getOrNull(i - 1), roots.getOrNull(i)),
            )
            coordinates.set(variable, sample)
            signs[i] = try {
                algebraic.signAt(spec.effectiveReductum, coordinates)
            } finally {
                coordinates.clear(variable)
            }
        }
        spec.sectorSigns = signs
        return signs
    }

    @Suppress("LongMethod", "NestedBlockDepth")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.collectInfeasibleIntervals(
        level: Int,
        atoms: List<ActiveAtom>,
        activeLearned: List<LearnedCell>,
    ): List<InfeasibleInterval> {
        val intervals = ArrayList<InfeasibleInterval>()
        for (i in atoms.indices) {
            arithmetic.step()
            val atom = atoms[i]
            val spec = specializePoly(level, atom.polynomial)
            if (spec.effectiveDegree <= 0) {
                if (!atom.holds(spec.constantSign)) {
                    intervals.add(
                        InfeasibleInterval(null, false, null, 0, null, false, null, 0, atom, null),
                    )
                }
                continue
            }
            val roots = ensureRoots(level, spec)
            val sectorSigns = ensureSectorSigns(level, spec, roots)
            addAtomInfeasibleIntervals(atom, spec.effectiveReductum, roots, sectorSigns, intervals)
        }
        for (i in activeLearned.indices) {
            arithmetic.step()
            val cell = activeLearned[i]
            when (val top = cell.topCell) {
                is LevelCell.Section -> {
                    val roots = ensureRoots(level, specializePoly(level, top.root.polynomial))
                    val r = roots[top.root.rootIndex - 1]
                    intervals.add(
                        InfeasibleInterval(
                            lower = r,
                            lowerClosed = true,
                            lowerPoly = top.root.polynomial,
                            lowerRootIdx = top.root.rootIndex,
                            upper = r,
                            upperClosed = true,
                            upperPoly = top.root.polynomial,
                            upperRootIdx = top.root.rootIndex,
                            sourceAtom = null,
                            sourceCell = cell,
                        ),
                    )
                }
                is LevelCell.Sector -> {
                    val lowVal = top.lower?.let {
                        val roots = ensureRoots(level, specializePoly(level, it.polynomial))
                        roots[it.rootIndex - 1]
                    }
                    val highVal = top.upper?.let {
                        val roots = ensureRoots(level, specializePoly(level, it.polynomial))
                        roots[it.rootIndex - 1]
                    }
                    intervals.add(
                        InfeasibleInterval(
                            lower = lowVal,
                            lowerClosed = false,
                            lowerPoly = top.lower?.polynomial,
                            lowerRootIdx = top.lower?.rootIndex ?: 0,
                            upper = highVal,
                            upperClosed = false,
                            upperPoly = top.upper?.polynomial,
                            upperRootIdx = top.upper?.rootIndex ?: 0,
                            sourceAtom = null,
                            sourceCell = cell,
                        ),
                    )
                }
            }
        }
        return intervals
    }

    @Suppress("LongMethod")
    private fun addAtomInfeasibleIntervals(
        atom: ActiveAtom,
        reductum: Polynomial,
        roots: List<AlgebraicReal>,
        sectorSigns: IntArray,
        out: MutableList<InfeasibleInterval>,
    ) {
        val rootFails = !atom.holds(0)
        // Walk alternating sectors (even slots 0, 2, ..., 2*k) and root sections (odd slots 1, 3, ..., 2*k-1).
        val totalSlots = 2 * roots.size + 1
        var slot = 0
        while (slot < totalSlots) {
            arithmetic.step()
            val fails = if (slot and 1 == 0) !atom.holds(sectorSigns[slot / 2]) else rootFails
            if (!fails) {
                slot++
                continue
            }
            val startSlot = slot
            while (slot + 1 < totalSlots) {
                val nextSlot = slot + 1
                val nextFails = if (nextSlot and 1 == 0) !atom.holds(sectorSigns[nextSlot / 2]) else rootFails
                if (!nextFails) break
                slot = nextSlot
            }
            val endSlot = slot
            val lower: AlgebraicReal?
            val lowerClosed: Boolean
            val lowerIdx: Int
            if (startSlot == 0) {
                lower = null
                lowerClosed = false
                lowerIdx = 0
            } else if (startSlot and 1 == 1) {
                val idx = startSlot / 2
                lower = roots[idx]
                lowerClosed = true
                lowerIdx = idx + 1
            } else {
                val idx = startSlot / 2 - 1
                lower = roots[idx]
                lowerClosed = false
                lowerIdx = idx + 1
            }
            val upper: AlgebraicReal?
            val upperClosed: Boolean
            val upperIdx: Int
            if (endSlot == totalSlots - 1) {
                upper = null
                upperClosed = false
                upperIdx = 0
            } else if (endSlot and 1 == 1) {
                val idx = endSlot / 2
                upper = roots[idx]
                upperClosed = true
                upperIdx = idx + 1
            } else {
                val idx = endSlot / 2
                upper = roots[idx]
                upperClosed = false
                upperIdx = idx + 1
            }
            out.add(
                InfeasibleInterval(
                    lower = lower,
                    lowerClosed = lowerClosed,
                    lowerPoly = if (lower != null) reductum else null,
                    lowerRootIdx = lowerIdx,
                    upper = upper,
                    upperClosed = upperClosed,
                    upperPoly = if (upper != null) reductum else null,
                    upperRootIdx = upperIdx,
                    sourceAtom = atom,
                    sourceCell = null,
                ),
            )
            slot++
        }
    }

    private fun selectSimplestFullLine(intervals: List<InfeasibleInterval>): InfeasibleInterval? {
        var best: InfeasibleInterval? = null
        for (i in intervals.indices) {
            arithmetic.step()
            val iv = intervals[i]
            if (!iv.isFullLine) continue
            if (best == null || isSimplerInterval(iv, best)) best = iv
        }
        return best
    }

    private fun isSimplerInterval(candidate: InfeasibleInterval, current: InfeasibleInterval): Boolean {
        val cRank = when {
            candidate.sourceAtom != null -> 0
            candidate.sourceCell != null -> 1
            else -> 2
        }
        val curRank = when {
            current.sourceAtom != null -> 0
            current.sourceCell != null -> 1
            else -> 2
        }
        if (cRank != curRank) return cRank < curRank
        if (candidate.sourceAtom != null && current.sourceAtom != null) {
            return isSimplerAtom(candidate.sourceAtom, current.sourceAtom)
        }
        if (candidate.sourceCell != null && current.sourceCell != null) {
            return candidate.sourceCell.coreAtoms.size < current.sourceCell.coreAtoms.size
        }
        return false
    }

    private fun compareLowerEndpoints(a: InfeasibleInterval, b: InfeasibleInterval): Int {
        val la = a.lower
        val lb = b.lower
        if (la == null && lb == null) return 0
        if (la == null) return -1
        if (lb == null) return 1
        val cmp = algebraic.compare(la, lb)
        if (cmp != 0) return cmp
        if (a.lowerClosed != b.lowerClosed) return if (a.lowerClosed) -1 else 1
        return 0
    }

    private fun compareUpperEndpoints(a: InfeasibleInterval, b: InfeasibleInterval): Int {
        val ua = a.upper
        val ub = b.upper
        if (ua == null && ub == null) return 0
        if (ua == null) return 1
        if (ub == null) return -1
        val cmp = algebraic.compare(ua, ub)
        if (cmp != 0) return cmp
        if (a.upperClosed != b.upperClosed) return if (a.upperClosed) 1 else -1
        return 0
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun findFeasibleSampleFromIntervals(
        intervals: List<InfeasibleInterval>,
        requireInteger: Boolean = false,
    ): AlgebraicReal? {
        if (intervals.isEmpty()) return trialZero
        val sorted = intervals.sortedWith { a, b ->
            arithmetic.step()
            compareLowerEndpoints(a, b)
        }
        val first = sorted[0]
        if (first.lower != null) {
            return sampleInUnboundedOpenInterval(null, first.lower, algebraic)
        }
        var frontierVal: AlgebraicReal? = first.upper
        var frontierClosed = first.upperClosed
        if (frontierVal == null) return null
        // Prefer open-sector integers, then closed integer endpoints/points, then fractional open sectors, then
        // isolated non-integer points so real relaxations avoid spurious fractional coordinates in integer B&B.
        var bestIntSector: AlgebraicReal? = null
        var bestIntPoint: AlgebraicReal? = null
        var bestFracSector: AlgebraicReal? = null
        var bestOtherPoint: AlgebraicReal? = null
        for (i in 1 until sorted.size) {
            arithmetic.step()
            val iv = sorted[i]
            val curVal = frontierVal ?: return null
            val ivLow = iv.lower
            if (ivLow != null) {
                val cmp = algebraic.compare(ivLow, curVal)
                if (cmp > 0) {
                    val intSample = sampleIntegerInOpenInterval(curVal, ivLow, algebraic)
                    if (intSample != null) {
                        if (intSample.rational?.isZero == true) return intSample
                        if (bestIntSector == null) bestIntSector = intSample
                    } else if (bestIntSector == null) {
                        if (bestIntPoint == null && !frontierClosed) {
                            bestIntPoint = exactIntegerReal(curVal)
                        }
                        if (bestIntPoint == null && !iv.lowerClosed) {
                            bestIntPoint = exactIntegerReal(ivLow)
                        }
                        if (!requireInteger && bestIntPoint == null && bestFracSector == null) {
                            bestFracSector = algebraic.rational(algebraic.sampleBetween(curVal, ivLow))
                        }
                    }
                } else if (cmp == 0 && !frontierClosed && !iv.lowerClosed && bestIntSector == null) {
                    val intPoint = if (bestIntPoint == null) exactIntegerReal(curVal) else null
                    if (intPoint != null) {
                        bestIntPoint = intPoint
                    } else if (!requireInteger &&
                        (bestOtherPoint == null || (bestOtherPoint.rational == null && curVal.rational != null))
                    ) {
                        bestOtherPoint = curVal
                    }
                }
            }
            if (iv.upper == null) {
                frontierVal = null
                break
            }
            val cmpUp = algebraic.compare(iv.upper, curVal)
            if (cmpUp > 0) {
                frontierVal = iv.upper
                frontierClosed = iv.upperClosed
            } else if (cmpUp == 0 && iv.upperClosed) {
                frontierClosed = true
            }
        }
        if (frontierVal != null) {
            val sample = sampleInUnboundedOpenInterval(frontierVal, null, algebraic)
            if (sample.rational?.isZero == true) return sample
            if (bestIntSector == null) bestIntSector = sample
        }
        return if (requireInteger) bestIntSector ?: bestIntPoint
        else bestIntSector ?: bestIntPoint ?: bestFracSector ?: bestOtherPoint
    }

    // Bridge every bounded real-feasible gap that contains no integer with the open integer-gap interval (k, k + 1).
    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private fun augmentWithIntegerGapIntervals(
        variable: Int,
        intervals: List<InfeasibleInterval>,
    ): List<InfeasibleInterval> {
        if (intervals.isEmpty()) return intervals
        val sorted = intervals.sortedWith { a, b ->
            arithmetic.step()
            compareLowerEndpoints(a, b)
        }
        var frontierVal = sorted[0].upper ?: return intervals
        var frontierClosed = sorted[0].upperClosed
        var augmented: ArrayList<InfeasibleInterval>? = null
        val xPoly = Polynomial.variable(variable)
        for (i in 1 until sorted.size) {
            arithmetic.step()
            val iv = sorted[i]
            val ivLow = iv.lower
            if (ivLow != null) {
                val cmp = algebraic.compare(ivLow, frontierVal)
                if (cmp > 0 || (cmp == 0 && !frontierClosed && !iv.lowerClosed)) {
                    val exactFrontier = algebraic.exactInteger(frontierVal)
                    val floorInt = exactFrontier ?: (algebraic.ceilInteger(frontierVal) - BIG_ONE)
                    val lowerFrac = BigFraction.of(floorInt, BIG_ONE)
                    val upperFrac = BigFraction.of(floorInt + BIG_ONE, BIG_ONE)
                    val gap = InfeasibleInterval(
                        lower = algebraic.rational(lowerFrac),
                        lowerClosed = false,
                        lowerPoly = arithmetic.subtract(xPoly, Polynomial.constant(lowerFrac)),
                        lowerRootIdx = 1,
                        upper = algebraic.rational(upperFrac),
                        upperClosed = false,
                        upperPoly = arithmetic.subtract(xPoly, Polynomial.constant(upperFrac)),
                        upperRootIdx = 1,
                        sourceAtom = null,
                        sourceCell = null,
                    )
                    (augmented ?: ArrayList<InfeasibleInterval>(intervals.size + 4).also {
                        it.addAll(intervals)
                        augmented = it
                    }).add(gap)
                }
            }
            val ivUp = iv.upper ?: break
            val cmpUp = algebraic.compare(ivUp, frontierVal)
            if (cmpUp > 0) {
                frontierVal = ivUp
                frontierClosed = iv.upperClosed
            } else if (cmpUp == 0 && iv.upperClosed) {
                frontierClosed = true
            }
        }
        return augmented ?: intervals
    }

    private fun exactIntegerReal(value: AlgebraicReal): AlgebraicReal? =
        algebraic.exactInteger(value)?.let { algebraic.rational(BigFraction.of(it, BIG_ONE)) }

    @Suppress("CyclomaticComplexMethod")
    private fun computeMinimalCover(intervals: List<InfeasibleInterval>): List<InfeasibleInterval> {
        val cover = ArrayList<InfeasibleInterval>()
        var bestFirst: InfeasibleInterval? = null
        for (i in intervals.indices) {
            arithmetic.step()
            val iv = intervals[i]
            if (iv.lower != null) continue
            if (bestFirst == null || isBetterReach(iv, bestFirst)) bestFirst = iv
        }
        var current = checkNotNull(bestFirst)
        cover.add(current)
        while (current.upper != null) {
            arithmetic.step()
            val frontierVal = current.upper
            val frontierClosed = current.upperClosed
            var bestNext: InfeasibleInterval? = null
            for (i in intervals.indices) {
                arithmetic.step()
                val iv = intervals[i]
                val eligible = if (iv.lower == null) {
                    true
                } else {
                    val cmp = algebraic.compare(iv.lower, frontierVal)
                    cmp < 0 || (cmp == 0 && (frontierClosed || iv.lowerClosed))
                }
                if (!eligible) continue
                val extends = if (iv.upper == null) {
                    true
                } else {
                    val cmpUp = algebraic.compare(iv.upper, frontierVal)
                    cmpUp > 0 || (cmpUp == 0 && !frontierClosed && iv.upperClosed)
                }
                if (!extends) continue
                if (bestNext == null || isBetterReach(iv, bestNext)) bestNext = iv
            }
            current = checkNotNull(bestNext)
            cover.add(current)
        }
        return cover
    }

    private fun isBetterReach(candidate: InfeasibleInterval, current: InfeasibleInterval): Boolean {
        val cmp = compareUpperEndpoints(candidate, current)
        if (cmp != 0) return cmp > 0
        return isSimplerInterval(candidate, current)
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.explainFixedConflict(
        level: Int,
        variable: Int,
        fixedValue: BigFraction,
        rejector: RootRejector,
    ): Int {
        val coreSet = IntArrayList()
        for (id in fixedAtomIdsByLevel[level]) coreSet.add(id)
        if (level == 0) {
            when (rejector) {
                is RootRejector.Atom -> coreSet.add(rejector.atom.atomId)
                is RootRejector.Cell -> for (id in rejector.cell.coreAtoms) coreSet.add(id)
                is RootRejector.IntegerGap -> Unit
            }
            lastRootCore = deduplicateSorted(coreSet)
            return -1
        }
        val projPolys = Array(level) { LinkedHashSet<Polynomial>() }
        val eqPoly = arithmetic.subtract(Polynomial.variable(variable), Polynomial.constant(fixedValue))
        when (rejector) {
            is RootRejector.Atom -> {
                coreSet.add(rejector.atom.atomId)
                val spec = specializePoly(level, rejector.atom.polynomial)
                if (spec.effectiveDegree <= 0) {
                    addCoeffsForDegZeroOrNull(spec, projPolys, level)
                } else {
                    addSectionPairProjection(level, eqPoly, spec, projPolys)
                }
            }
            is RootRejector.Cell -> {
                addLearnedCellToCoreAndGuards(rejector.cell, projPolys, coreSet, level)
                projectEqAgainstLearnedTop(level, eqPoly, rejector.cell.topCell, projPolys)
            }
            is RootRejector.IntegerGap -> Unit
        }
        return generalizeAndBackjump(level, projPolys, deduplicateSorted(coreSet))
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.explainSingleAtomConflict(
        level: Int,
        atom: ActiveAtom,
    ): Int {
        if (level == 0) {
            lastRootCore = intArrayOf(atom.atomId)
            return -1
        }
        val projPolys = Array(level) { LinkedHashSet<Polynomial>() }
        val spec = specializePoly(level, atom.polynomial)
        if (spec.effectiveDegree <= 0) {
            addCoeffsForDegZeroOrNull(spec, projPolys, level)
        } else {
            addIndividualDelineability(level, spec, projPolys)
        }
        return generalizeAndBackjump(level, projPolys, intArrayOf(atom.atomId))
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.explainFullLineInterval(
        level: Int,
        interval: InfeasibleInterval,
    ): Int {
        val atom = interval.sourceAtom
        if (atom != null) return explainSingleAtomConflict(level, atom)
        val cell = checkNotNull(interval.sourceCell)
        if (level == 0) {
            lastRootCore = cell.coreAtoms
            return -1
        }
        val projPolys = Array(level) { LinkedHashSet<Polynomial>() }
        val coreSet = IntArrayList()
        addLearnedCellToCoreAndGuards(cell, projPolys, coreSet, level)
        return generalizeAndBackjump(level, projPolys, deduplicateSorted(coreSet))
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.explainEquationalConflict(
        level: Int,
        eq: ActiveAtom,
        eqSpec: SpecializedPoly,
        @Suppress("UNUSED_PARAMETER") eqRoots: List<AlgebraicReal>,
        rejectors: Array<RootRejector?>,
    ): Int {
        val coreSet = IntArrayList()
        coreSet.add(eq.atomId)
        if (level == 0) {
            for (i in rejectors.indices) {
                arithmetic.step()
                when (val rej = checkNotNull(rejectors[i])) {
                    is RootRejector.Atom -> coreSet.add(rej.atom.atomId)
                    is RootRejector.Cell -> for (id in rej.cell.coreAtoms) coreSet.add(id)
                    is RootRejector.IntegerGap -> Unit
                }
            }
            lastRootCore = deduplicateSorted(coreSet)
            return -1
        }
        val projPolys = Array(level) { LinkedHashSet<Polynomial>() }
        addIndividualDelineability(level, eqSpec, projPolys)
        val seenAtoms = HashSet<ActiveAtom>()
        val seenCells = HashSet<LearnedCell>()
        val seenGaps = HashSet<BigInt>()
        val variable = activeOrder[level]
        for (i in rejectors.indices) {
            arithmetic.step()
            when (val rej = checkNotNull(rejectors[i])) {
                is RootRejector.Atom -> {
                    if (!seenAtoms.add(rej.atom)) continue
                    coreSet.add(rej.atom.atomId)
                    val spec = specializePoly(level, rej.atom.polynomial)
                    if (spec.effectiveDegree <= 0) {
                        addCoeffsForDegZeroOrNull(spec, projPolys, level)
                    } else if (spec.effectiveReductum != eqSpec.effectiveReductum) {
                        addSectionPairProjection(level, eqSpec.effectiveReductum, spec, projPolys)
                    } else {
                        for (c in spec.vanishingCoeffs) addProjectionPoly(c, projPolys, level)
                        spec.effectiveLeadingCoeff?.let { addProjectionPoly(it, projPolys, level) }
                    }
                }
                is RootRejector.Cell -> {
                    if (!seenCells.add(rej.cell)) continue
                    addLearnedCellToCoreAndGuards(rej.cell, projPolys, coreSet, level)
                    projectEqAgainstLearnedTop(level, eqSpec.effectiveReductum, rej.cell.topCell, projPolys)
                }
                is RootRejector.IntegerGap -> {
                    if (!seenGaps.add(rej.floor)) continue
                    val atFloor = arithmetic.substitute(
                        eqSpec.effectiveReductum, variable, Polynomial.constant(BigFraction.of(rej.floor, BIG_ONE)),
                    )
                    addProjectionPoly(atFloor, projPolys, level)
                    val atCeil = arithmetic.substitute(
                        eqSpec.effectiveReductum, variable,
                        Polynomial.constant(BigFraction.of(rej.floor + BIG_ONE, BIG_ONE)),
                    )
                    addProjectionPoly(atCeil, projPolys, level)
                }
            }
        }
        if (seenGaps.isNotEmpty()) integerGapExclusions++
        return generalizeAndBackjump(level, projPolys, deduplicateSorted(coreSet))
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.projectEqAgainstLearnedTop(
        level: Int,
        eqPoly: Polynomial,
        topCell: LevelCell,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ) {
        when (topCell) {
            is LevelCell.Section -> {
                if (topCell.root.polynomial != eqPoly) {
                    addPairSubresultantsUpToNonzero(level, eqPoly, topCell.root.polynomial, projPolys)
                }
            }
            is LevelCell.Sector -> {
                topCell.lower?.let {
                    if (it.polynomial != eqPoly) {
                        addPairSubresultantsUpToNonzero(level, eqPoly, it.polynomial, projPolys)
                    }
                }
                topCell.upper?.let {
                    if (it.polynomial != eqPoly) {
                        addPairSubresultantsUpToNonzero(level, eqPoly, it.polynomial, projPolys)
                    }
                }
            }
        }
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.explainCoverConflict(
        level: Int,
        cover: List<InfeasibleInterval>,
    ): Int {
        val coreSet = IntArrayList()
        if (level == 0) {
            for (i in cover.indices) {
                arithmetic.step()
                val iv = cover[i]
                val atom = iv.sourceAtom
                val cell = iv.sourceCell
                if (atom != null) coreSet.add(atom.atomId)
                else if (cell != null) for (id in cell.coreAtoms) coreSet.add(id)
            }
            lastRootCore = deduplicateSorted(coreSet)
            return -1
        }
        val projPolys = Array(level) { LinkedHashSet<Polynomial>() }
        val delineated = HashSet<Polynomial>()
        for (i in cover.indices) {
            arithmetic.step()
            val iv = cover[i]
            val atom = iv.sourceAtom
            val cell = iv.sourceCell
            if (atom != null) {
                coreSet.add(atom.atomId)
                val spec = specializePoly(level, atom.polynomial)
                if (spec.effectiveDegree <= 0) {
                    addCoeffsForDegZeroOrNull(spec, projPolys, level)
                } else if (delineated.add(spec.effectiveReductum)) {
                    addIndividualDelineability(level, spec, projPolys)
                } else {
                    for (c in spec.vanishingCoeffs) addProjectionPoly(c, projPolys, level)
                    spec.effectiveLeadingCoeff?.let { addProjectionPoly(it, projPolys, level) }
                }
            } else if (cell != null) {
                addLearnedCellToCoreAndGuards(cell, projPolys, coreSet, level)
            }
        }
        // Adjacent intervals in the cover must keep their endpoint order (overlap or meet) on the projected cell.
        for (i in 0 until cover.size - 1) {
            arithmetic.step()
            val leftPoly = checkNotNull(cover[i].upperPoly)
            val rightPoly = checkNotNull(cover[i + 1].lowerPoly)
            if (leftPoly != rightPoly) {
                addPairSubresultantsUpToNonzero(level, leftPoly, rightPoly, projPolys)
            }
        }
        return generalizeAndBackjump(level, projPolys, deduplicateSorted(coreSet))
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.generalizeAndBackjump(
        conflictLevel: Int,
        projPolys: Array<LinkedHashSet<Polynomial>>,
        coreAtoms: IntArray,
    ): Int {
        var topCandidate = conflictLevel - 1
        while (topCandidate >= 0 && projPolys[topCandidate].isEmpty()) {
            arithmetic.step()
            topCandidate--
        }
        if (topCandidate < 0) {
            lastRootCore = coreAtoms
            return -1
        }
        val constructedCells = arrayOfNulls<LevelCell>(topCandidate + 1)
        // Clear coordinates above level j while generalizing downward so signAt/specialize at j reads only a[0..j-1].
        for (j in topCandidate downTo 0) {
            if (work.spentWork - lastYieldWork >= QFNRA_CELL_SEARCH_YIELD_WORK) {
                yield(null)
                lastYieldWork = work.spentWork
            }
            arithmetic.step()
            if (projPolys[j].isEmpty()) continue
            val savedAbove = ArrayList<Pair<Int, AlgebraicReal>>()
            for (k in j until conflictLevel) {
                val v = assignment[k] ?: continue
                savedAbove.add(k to v)
                coordinates.clear(activeOrder[k])
            }
            val cell = try {
                constructSingleCellAtLevel(j, projPolys[j], checkNotNull(assignment[j]), projPolys)
            } finally {
                for ((k, v) in savedAbove) coordinates.set(activeOrder[k], v)
            }
            constructedCells[j] = cell
        }
        var effectiveTop = topCandidate
        while (effectiveTop >= 0 && constructedCells[effectiveTop] == null) {
            arithmetic.step()
            effectiveTop--
        }
        if (effectiveTop < 0) {
            lastRootCore = coreAtoms
            return -1
        }
        val guardLevelsList = IntArrayList()
        val guardCellsList = ArrayList<LevelCell>()
        for (j in 0 until effectiveTop) {
            arithmetic.step()
            val c = constructedCells[j] ?: continue
            guardLevelsList.add(j)
            guardCellsList.add(c)
        }
        val learned = LearnedCell(
            topLevel = effectiveTop,
            topCell = checkNotNull(constructedCells[effectiveTop]),
            guardLevels = guardLevelsList.toIntArray(),
            guardCells = guardCellsList.toTypedArray(),
            coreAtoms = coreAtoms,
        )
        learnedCells[effectiveTop].add(learned)
        backjumpTo(effectiveTop, conflictLevel)
        return effectiveTop
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.constructSingleCellAtLevel(
        level: Int,
        polys: LinkedHashSet<Polynomial>,
        sample: AlgebraicReal,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ): LevelCell? {
        val variable = activeOrder[level]
        val active = ArrayList<SpecializedPoly>()
        var sectionSpec: SpecializedPoly? = null
        for (poly in polys) {
            arithmetic.step()
            val spec = specializePoly(level, poly)
            if (spec.effectiveDegree <= 0) {
                addCoeffsForDegZeroOrNull(spec, projPolys, level)
                continue
            }
            active.add(spec)
            coordinates.set(variable, sample)
            val sign = try {
                algebraic.signAt(spec.effectiveReductum, coordinates)
            } finally {
                coordinates.clear(variable)
            }
            if (sign == 0) {
                if (sectionSpec == null ||
                    isSimplerPoly(spec.effectiveReductum, sectionSpec.effectiveReductum, variable)
                ) {
                    sectionSpec = spec
                }
            }
        }
        if (active.isEmpty()) return null
        if (sectionSpec != null) {
            val sectionRoots = ensureRoots(level, sectionSpec)
            var rootIndex = -1
            for (i in sectionRoots.indices) {
                arithmetic.step()
                if (algebraic.compare(sectionRoots[i], sample) == 0) {
                    rootIndex = i + 1
                    break
                }
            }
            check(rootIndex > 0) { "section polynomial vanished at sample without matching an isolated root" }
            addIndividualDelineability(level, sectionSpec, projPolys)
            for (i in active.indices) {
                arithmetic.step()
                val other = active[i]
                if (other.effectiveReductum == sectionSpec.effectiveReductum) {
                    if (other !== sectionSpec) {
                        for (c in other.vanishingCoeffs) addProjectionPoly(c, projPolys, level)
                        other.effectiveLeadingCoeff?.let { addProjectionPoly(it, projPolys, level) }
                    }
                    continue
                }
                addSectionPairProjection(level, sectionSpec.effectiveReductum, other, projPolys)
            }
            return LevelCell.Section(RootExpr(sectionSpec.effectiveReductum, rootIndex))
        }
        // Sector case: no active polynomial vanishes at sample.
        var bestLowerVal: AlgebraicReal? = null
        var bestLowerExpr: RootExpr? = null
        var bestUpperVal: AlgebraicReal? = null
        var bestUpperExpr: RootExpr? = null
        val hasBelow = BooleanArray(active.size)
        val hasAbove = BooleanArray(active.size)
        for (i in active.indices) {
            arithmetic.step()
            val spec = active[i]
            val roots = ensureRoots(level, spec)
            addIndividualDelineability(level, spec, projPolys)
            for (rIdx in roots.indices) {
                arithmetic.step()
                val r = roots[rIdx]
                val cmp = algebraic.compare(r, sample)
                if (cmp < 0) {
                    hasBelow[i] = true
                    val prev = bestLowerVal
                    if (prev == null) {
                        bestLowerVal = r
                        bestLowerExpr = RootExpr(spec.effectiveReductum, rIdx + 1)
                    } else {
                        val c = algebraic.compare(r, prev)
                        if (c > 0 || (c == 0 && isSimplerPoly(
                                spec.effectiveReductum, checkNotNull(bestLowerExpr).polynomial, variable,
                            ))
                        ) {
                            bestLowerVal = r
                            bestLowerExpr = RootExpr(spec.effectiveReductum, rIdx + 1)
                        }
                    }
                } else {
                    hasAbove[i] = true
                    val prev = bestUpperVal
                    if (prev == null) {
                        bestUpperVal = r
                        bestUpperExpr = RootExpr(spec.effectiveReductum, rIdx + 1)
                    } else {
                        val c = algebraic.compare(r, prev)
                        if (c < 0 || (c == 0 && isSimplerPoly(
                                spec.effectiveReductum, checkNotNull(bestUpperExpr).polynomial, variable,
                            ))
                        ) {
                            bestUpperVal = r
                            bestUpperExpr = RootExpr(spec.effectiveReductum, rIdx + 1)
                        }
                    }
                }
            }
        }
        if (bestLowerExpr == null && bestUpperExpr == null) return null
        if (bestLowerExpr != null && bestUpperExpr != null && bestLowerExpr.polynomial != bestUpperExpr.polynomial) {
            addPairSubresultantsUpToNonzero(level, bestLowerExpr.polynomial, bestUpperExpr.polynomial, projPolys)
        }
        for (i in active.indices) {
            arithmetic.step()
            val poly = active[i].effectiveReductum
            if (hasBelow[i] && bestLowerExpr != null && poly != bestLowerExpr.polynomial) {
                addPairSubresultantsUpToNonzero(level, poly, bestLowerExpr.polynomial, projPolys)
            }
            if (hasAbove[i] && bestUpperExpr != null && poly != bestUpperExpr.polynomial) {
                addPairSubresultantsUpToNonzero(level, poly, bestUpperExpr.polynomial, projPolys)
            }
        }
        return LevelCell.Sector(bestLowerExpr, bestUpperExpr)
    }

    private fun addCoeffsForDegZeroOrNull(
        spec: SpecializedPoly,
        projPolys: Array<LinkedHashSet<Polynomial>>,
        maxLevel: Int,
    ) {
        if (maxLevel == 0) return
        for (c in spec.vanishingCoeffs) addProjectionPoly(c, projPolys, maxLevel)
        spec.effectiveLeadingCoeff?.let { addProjectionPoly(it, projPolys, maxLevel) }
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.addIndividualDelineability(
        level: Int,
        spec: SpecializedPoly,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ) {
        if (level == 0) return
        for (c in spec.vanishingCoeffs) addProjectionPoly(c, projPolys, level)
        spec.effectiveLeadingCoeff?.let { addProjectionPoly(it, projPolys, level) }
        if (spec.effectiveDegree <= 1) return
        val variable = activeOrder[level]
        val poly = spec.effectiveReductum
        addSelfSubresultantsUpToNonzero(level, poly, variable, projPolys)
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.addSectionPairProjection(
        level: Int,
        sectionPoly: Polynomial,
        other: SpecializedPoly,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ) {
        if (level == 0) return
        for (c in other.vanishingCoeffs) addProjectionPoly(c, projPolys, level)
        other.effectiveLeadingCoeff?.let { addProjectionPoly(it, projPolys, level) }
        val variable = activeOrder[level]
        val otherPoly = other.effectiveReductum
        val res = computePairResultant(sectionPoly, otherPoly, variable)
        if (algebraic.signAt(res, coordinates) != 0) {
            addProjectionPoly(res, projPolys, level)
        } else {
            if (other.effectiveDegree > 1) {
                addSelfSubresultantsUpToNonzero(level, otherPoly, variable, projPolys)
            }
            addPairSubresultantsUpToNonzero(level, sectionPoly, otherPoly, projPolys)
        }
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.addSelfSubresultantsUpToNonzero(
        level: Int,
        poly: Polynomial,
        variable: Int,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ) {
        if (level == 0) return
        val deg = poly.degree(variable)
        if (deg <= 1) return
        val cached = subresultantCache?.getDiscriminant(poly, variable)
        if (cached != null) {
            addSubresultantPrefix(cached, projPolys, level)
            return
        }
        val res = computeSelfResultant(poly, variable)
        if (algebraic.signAt(res, coordinates) != 0 || deg == 2) {
            addProjectionPoly(res, projPolys, level)
            return
        }
        val deriv = arithmetic.derivative(poly, variable)
        val pscs = awaitResult(arithmetic.preparePrincipalSubresultants(poly, deriv, variable))
        subresultantCache?.putDiscriminant(poly, variable, pscs)
        addSubresultantPrefix(pscs, projPolys, level)
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.addPairSubresultantsUpToNonzero(
        level: Int,
        first: Polynomial,
        second: Polynomial,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ) {
        if (level == 0) return
        val variable = activeOrder[level]
        val cached = subresultantCache?.getPair(first, second, variable)
        if (cached != null) {
            addSubresultantPrefix(cached, projPolys, level)
            return
        }
        val minDeg = minOf(first.degree(variable), second.degree(variable))
        if (minDeg <= 0) return
        val res = computePairResultant(first, second, variable)
        if (algebraic.signAt(res, coordinates) != 0 || minDeg == 1) {
            addProjectionPoly(res, projPolys, level)
            return
        }
        val pscs = awaitResult(arithmetic.preparePrincipalSubresultants(first, second, variable))
        subresultantCache?.putPair(first, second, variable, pscs)
        addSubresultantPrefix(pscs, projPolys, level)
    }

    private fun addSubresultantPrefix(
        pscs: List<Polynomial>,
        projPolys: Array<LinkedHashSet<Polynomial>>,
        maxLevel: Int,
    ) {
        for (i in pscs.indices) {
            arithmetic.step()
            val psc = pscs[i]
            addProjectionPoly(psc, projPolys, maxLevel)
            if (algebraic.signAt(psc, coordinates) != 0) break
        }
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.computeSelfResultant(
        poly: Polynomial,
        variable: Int,
    ): Polynomial {
        subresultantCache?.getSelfResultant(poly, variable)?.let { return it }
        val deriv = arithmetic.derivative(poly, variable)
        val res = awaitResult(arithmetic.prepareResultant(poly, deriv, variable))
        if (poly.degree(variable) == 2) {
            subresultantCache?.putDiscriminant(poly, variable, listOf(res))
        } else {
            subresultantCache?.putSelfResultant(poly, variable, res)
        }
        return res
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.computePairResultant(
        first: Polynomial,
        second: Polynomial,
        variable: Int,
    ): Polynomial {
        univariateLinearRoot(first, variable)?.let { root ->
            return arithmetic.substitute(second, variable, Polynomial.constant(root))
        }
        univariateLinearRoot(second, variable)?.let { root ->
            return arithmetic.substitute(first, variable, Polynomial.constant(root))
        }
        subresultantCache?.getPairResultant(first, second, variable)?.let { return it }
        val res = awaitResult(arithmetic.prepareResultant(first, second, variable))
        val minDeg = minOf(first.degree(variable), second.degree(variable))
        if (minDeg == 1) {
            subresultantCache?.putPair(first, second, variable, listOf(res))
        } else {
            subresultantCache?.putPairResultant(first, second, variable, res)
        }
        return res
    }

    private fun univariateLinearRoot(poly: Polynomial, variable: Int): BigFraction? {
        if (poly.variables.size != 1 || poly.variables[0] != variable || poly.degree(variable) != 1) return null
        var linearCoeff = BigFraction.ZERO
        var constCoeff = BigFraction.ZERO
        for (term in poly.terms) {
            if (term.monomial.exponent(variable) == 1) linearCoeff = term.coefficient
            else constCoeff = term.coefficient
        }
        return if (linearCoeff.isZero) null else constCoeff.negated() * linearCoeff.reciprocal()
    }

    private fun addLearnedCellToCoreAndGuards(
        cell: LearnedCell,
        projPolys: Array<LinkedHashSet<Polynomial>>,
        coreSet: IntArrayList,
        maxLevel: Int,
    ) {
        for (id in cell.coreAtoms) coreSet.add(id)
        for (i in cell.guardLevels.indices) {
            arithmetic.step()
            when (val g = cell.guardCells[i]) {
                is LevelCell.Section -> insertCanonicalPoly(g.root.polynomial, projPolys, maxLevel)
                is LevelCell.Sector -> {
                    g.lower?.let { insertCanonicalPoly(it.polynomial, projPolys, maxLevel) }
                    g.upper?.let { insertCanonicalPoly(it.polynomial, projPolys, maxLevel) }
                }
            }
        }
    }

    @Suppress("ReturnCount")
    private fun addProjectionPoly(
        raw: Polynomial,
        projPolys: Array<LinkedHashSet<Polynomial>>,
        maxLevel: Int,
    ) {
        arithmetic.step()
        if (raw.isZero || raw.variables.isEmpty()) return
        val factor = extractCommonMonomial(raw.terms, arithmetic)
        if (factor != null) {
            // If any monomial variable vanishes at the current point, that variable alone keeps the product zero.
            var lowestZeroVar = -1
            var lowestZeroLevel = Int.MAX_VALUE
            for (v in factor.variables) {
                arithmetic.step()
                val lvl = varToLevel[v]
                val coord = coordinates[v]
                if (coord != null && algebraic.sign(coord) == 0 && lvl < lowestZeroLevel) {
                    lowestZeroVar = v
                    lowestZeroLevel = lvl
                }
            }
            if (lowestZeroVar >= 0) {
                insertCanonicalPoly(Polynomial.variable(lowestZeroVar), projPolys, maxLevel)
                return
            }
            val quotientTerms = ArrayList<PolynomialTerm>(raw.termCount)
            for (term in raw.terms) {
                arithmetic.step()
                quotientTerms.add(PolynomialTerm(checkNotNull(term.monomial.quotient(factor)), term.coefficient))
            }
            val quotient = Polynomial.of(quotientTerms)
            if (!quotient.isZero && quotient.variables.isNotEmpty() &&
                algebraic.signAt(quotient, coordinates) == 0
            ) {
                insertCanonicalPoly(quotient, projPolys, maxLevel)
                return
            }
            for (v in factor.variables) {
                arithmetic.step()
                insertCanonicalPoly(Polynomial.variable(v), projPolys, maxLevel)
            }
            if (!quotient.isZero && quotient.variables.isNotEmpty()) {
                insertCanonicalPoly(quotient, projPolys, maxLevel)
            }
            return
        }
        insertCanonicalPoly(raw, projPolys, maxLevel)
    }

    private fun insertCanonicalPoly(
        raw: Polynomial,
        projPolys: Array<LinkedHashSet<Polynomial>>,
        maxLevel: Int,
    ) {
        var poly = raw
        val vars = poly.variables
        if (vars.isEmpty()) return
        if (vars.size == 1 && poly.wideUnivariateVariable == null) {
            val v = vars[0]
            if (poly.degree(v) >= 2) {
                poly = try {
                    val extracted = algebraic.extractPolynomial(poly, v)
                    val sf = univariate.squareFree(extracted)
                    algebraic.liftPolynomial(sf, v)
                } catch (_: PolynomialResourceLimit) {
                    poly
                }
            }
        }
        if (poly.isZero || poly.variables.isEmpty()) return
        val canonical = arithmetic.scale(poly, poly.terms.last().coefficient.reciprocal())
        var lvl = -1
        for (v in canonical.variables) {
            arithmetic.step()
            val candidate = varToLevel[v]
            if (candidate > lvl) lvl = candidate
        }
        if (lvl in 0 until maxLevel) {
            if (projPolys[lvl].add(canonical)) {
                if (work.projectedPolynomials < Long.MAX_VALUE) work.projectedPolynomials++
            }
        }
    }

    private fun deduplicateSorted(list: IntArrayList): IntArray {
        if (list.size == 0) return EMPTY_INT_ARRAY
        val arr = list.toIntArray()
        arr.sort()
        var unique = 1
        for (i in 1 until arr.size) {
            arithmetic.step()
            if (arr[i] != arr[unique - 1]) arr[unique++] = arr[i]
        }
        return if (unique == arr.size) arr else arr.copyOf(unique)
    }

    companion object {
        private val SNAP_INTEGER_SPAN = BigFraction.ofLong(QFNRA_ROOT_SNAP_INTEGER_SPAN)
        private val EMPTY_INT_ARRAY = IntArray(0)

        @Suppress("LongParameterList", "CyclomaticComplexMethod", "LongMethod")
        fun create(
            formula: PolynomialFormula,
            region: PolynomialBooleanRegion,
            realCount: Int,
            arithmetic: PolynomialArithmetic,
            algebraic: AlgebraicArithmetic,
            work: QfNraWork,
            fixed: Map<Int, BigFraction>,
            subresultantCache: ProjectionSubresultantCache?,
            integerCoordinates: Set<Int> = emptySet(),
        ): SingleCellInit {
            val rawAtoms = ArrayList<Pair<Int, PolynomialAtom>>(region.atoms.size)
            val activeVarFlag = BooleanArray(realCount)
            var activeCount = 0
            for ((atomId, truth) in region.atoms) {
                arithmetic.step()
                val rawAtom = formula.atoms[atomId]
                val signed = if (truth) rawAtom else rawAtom.complemented()
                if (signed.polynomial.variables.isEmpty()) {
                    val sign = signed.polynomial.terms.firstOrNull()?.coefficient?.signum() ?: 0
                    if (!signed.holds(sign)) {
                        return SingleCellInit.Decided(PolynomialSingleCellSearch(null, intArrayOf(atomId)))
                    }
                    continue
                }
                rawAtoms.add(atomId to signed)
                for (v in signed.polynomial.variables) {
                    arithmetic.step()
                    if (!activeVarFlag[v]) {
                        activeVarFlag[v] = true
                        activeCount++
                    }
                }
            }
            if (activeCount == 0) {
                if (work.liftedCells < Long.MAX_VALUE) work.liftedCells++
                val witness = HashMap<Int, AlgebraicReal>(realCount)
                for (v in 0 until realCount) {
                    arithmetic.step()
                    witness[v] = algebraic.rational(fixed[v] ?: BigFraction.ZERO)
                }
                return SingleCellInit.Decided(PolynomialSingleCellSearch(witness))
            }
            val activePolys = ArrayList<Polynomial>(rawAtoms.size)
            for (i in rawAtoms.indices) activePolys.add(rawAtoms[i].second.polynomial)
            val activeOrder = singleCellVariableOrder(
                activePolys, activeVarFlag, activeCount, realCount, fixed, arithmetic,
            )
            val varToLevel = IntArray(realCount) { -1 }
            for (lvl in activeOrder.indices) {
                arithmetic.step()
                varToLevel[activeOrder[lvl]] = lvl
            }
            val levelAtomLists = Array(activeCount) { ArrayList<ActiveAtom>() }
            val fixedAtomBuilders = Array(activeCount) { IntArrayList() }
            for ((atomId, atom) in rawAtoms) {
                arithmetic.step()
                var maxLvl = -1
                for (v in atom.polynomial.variables) {
                    arithmetic.step()
                    val lvl = varToLevel[v]
                    if (lvl > maxLvl) maxLvl = lvl
                }
                val isEq = atom.relation == PolynomialRelation.EQ
                levelAtomLists[maxLvl].add(ActiveAtom(atomId, atom.polynomial, atom.relation, maxLvl, isEq))
                if (atom.polynomial.variables.size == 1 && atom.polynomial.variables[0] in fixed) {
                    fixedAtomBuilders[maxLvl].add(atomId)
                }
            }
            val integerVars = if (integerCoordinates.isEmpty()) null else {
                BooleanArray(realCount) { it in integerCoordinates }
            }
            val solver = SingleCellCadSolver(
                realCount = realCount,
                activeOrder = activeOrder,
                varToLevel = varToLevel,
                levelAtoms = Array(activeCount) { levelAtomLists[it] },
                fixed = fixed,
                fixedAtomIdsByLevel = Array(activeCount) { fixedAtomBuilders[it].toIntArray() },
                arithmetic = arithmetic,
                algebraic = algebraic,
                work = work,
                subresultantCache = subresultantCache,
                integerVars = integerVars,
            )
            return SingleCellInit.Ready(solver)
        }
    }
}

private fun extractCommonMonomial(terms: List<PolynomialTerm>, arithmetic: PolynomialArithmetic): Monomial? {
    if (terms.isEmpty()) return null
    val first = terms.first().monomial
    if (first.variableCount == 0) return null
    val vars = IntArray(first.variableCount) { first.variableAt(it) }
    val powers = IntArray(first.variableCount) { first.degreeAt(it) }
    var remaining = vars.size
    for (index in 1 until terms.size) {
        arithmetic.step()
        val monomial = terms[index].monomial
        for (i in vars.indices) {
            if (powers[i] == 0) continue
            arithmetic.step()
            val exp = monomial.exponent(vars[i])
            if (exp < powers[i]) {
                powers[i] = exp
                if (exp == 0) {
                    remaining--
                    if (remaining == 0) return null
                }
            }
        }
    }
    val map = HashMap<Int, Int>(remaining)
    for (i in vars.indices) {
        if (powers[i] > 0) map[vars[i]] = powers[i]
    }
    return if (map.isEmpty()) null else Monomial.of(map)
}

internal fun sampleIntegerInOpenInterval(
    lower: AlgebraicReal,
    upper: AlgebraicReal,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal? {
    if (algebraic.sign(lower) < 0 && algebraic.sign(upper) > 0) {
        return algebraic.rational(BigFraction.ZERO)
    }
    val loInt = strictLowerInteger(lower, algebraic)
    val hiInt = algebraic.ceilInteger(upper) - BIG_ONE
    return closestIntegerInRange(loInt, hiInt, algebraic)
}

internal fun sampleInUnboundedOpenInterval(
    lower: AlgebraicReal?,
    upper: AlgebraicReal?,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal {
    if (lower == null && upper == null) return algebraic.rational(BigFraction.ZERO)
    if (lower == null) {
        val u = checkNotNull(upper)
        if (algebraic.sign(u) > 0) return algebraic.rational(BigFraction.ZERO)
        return algebraic.rational(BigFraction.of(algebraic.ceilInteger(u) - BIG_ONE, BIG_ONE))
    }
    if (algebraic.sign(lower) < 0) return algebraic.rational(BigFraction.ZERO)
    return algebraic.rational(BigFraction.of(strictLowerInteger(lower, algebraic), BIG_ONE))
}

@Suppress("ReturnCount")
internal fun sampleInFeasibleInterval(
    lower: AlgebraicReal?,
    lowerClosed: Boolean,
    upper: AlgebraicReal?,
    upperClosed: Boolean,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal {
    if (lower == null && upper == null) return algebraic.rational(BigFraction.ZERO)
    if (lower == null) return sampleUpperBoundedInterval(checkNotNull(upper), upperClosed, algebraic)
    if (upper == null) return sampleLowerBoundedInterval(lower, lowerClosed, algebraic)
    val minInt = if (lowerClosed) algebraic.ceilInteger(lower) else strictLowerInteger(lower, algebraic)
    val maxInt = if (upperClosed) weakUpperInteger(upper, algebraic) else algebraic.ceilInteger(upper) - BIG_ONE
    closestIntegerInRange(minInt, maxInt, algebraic)?.let { return it }
    return algebraic.rational(algebraic.sampleBetween(lower, upper))
}

private fun sampleUpperBoundedInterval(
    upper: AlgebraicReal,
    upperClosed: Boolean,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal {
    val s = algebraic.sign(upper)
    if (s > 0 || (s == 0 && upperClosed)) return algebraic.rational(BigFraction.ZERO)
    val chosen = if (upperClosed) weakUpperInteger(upper, algebraic) else algebraic.ceilInteger(upper) - BIG_ONE
    return algebraic.rational(BigFraction.of(chosen, BIG_ONE))
}

private fun sampleLowerBoundedInterval(
    lower: AlgebraicReal,
    lowerClosed: Boolean,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal {
    val s = algebraic.sign(lower)
    if (s < 0 || (s == 0 && lowerClosed)) return algebraic.rational(BigFraction.ZERO)
    val chosen = if (lowerClosed) algebraic.ceilInteger(lower) else strictLowerInteger(lower, algebraic)
    return algebraic.rational(BigFraction.of(chosen, BIG_ONE))
}

private fun strictLowerInteger(value: AlgebraicReal, algebraic: AlgebraicArithmetic): BigInt {
    val c = algebraic.ceilInteger(value)
    return if (algebraic.compare(value, algebraic.rational(BigFraction.of(c, BIG_ONE))) == 0) c + BIG_ONE else c
}

private fun weakUpperInteger(value: AlgebraicReal, algebraic: AlgebraicArithmetic): BigInt {
    val c = algebraic.ceilInteger(value)
    return if (algebraic.compare(value, algebraic.rational(BigFraction.of(c, BIG_ONE))) == 0) c else c - BIG_ONE
}

private fun closestIntegerInRange(
    loInt: BigInt,
    hiInt: BigInt,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal? {
    if (loInt > hiInt) return null
    val chosen = when {
        loInt.signum() <= 0 && hiInt.signum() >= 0 -> BigFraction.ZERO
        loInt.signum() > 0 -> BigFraction.of(loInt, BIG_ONE)
        else -> BigFraction.of(hiInt, BIG_ONE)
    }
    return algebraic.rational(chosen)
}
