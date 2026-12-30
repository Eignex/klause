package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.AlgebraicPolynomial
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
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.lcm
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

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
    data class Section(val root: RootExpr) : LevelCell
    data class Sector(val lower: RootExpr?, val upper: RootExpr?) : LevelCell
}

private class LearnedCell(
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
    val effectiveLeadingSign: Int,
    val vanishingCoeffs: List<Polynomial>,
    val constantSign: Int,
    var specialized: AlgebraicPolynomial? = null,
    var roots: List<AlgebraicReal>? = null,
    var sectorSigns: IntArray? = null,
)

private class Endpoint(val value: AlgebraicReal, val closed: Boolean, val polynomial: Polynomial)

private class InfeasibleInterval(
    from: Endpoint?,
    to: Endpoint?,
    val sourceAtom: ActiveAtom?,
    val sourceCell: LearnedCell?,
) {
    val lower: AlgebraicReal? = from?.value
    val lowerClosed: Boolean = from != null && from.closed
    val lowerPoly: Polynomial? = from?.polynomial
    val upper: AlgebraicReal? = to?.value
    val upperClosed: Boolean = to != null && to.closed
    val upperPoly: Polynomial? = to?.polynomial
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
    private val levelActiveLearned = arrayOfNulls<ArrayList<LearnedCell>>(depth)
    private val levelSpecCache = Array(depth) { HashMap<Polynomial, SpecializedPoly>() }
    private val trialZero = algebraic.rational(BigFraction.ZERO)
    private val trialOne = algebraic.rational(BigFraction.ONE)
    private val trialMinusOne = algebraic.rational(BigFraction.MINUS_ONE)
    private var lastYieldWork = work.spentWork
    private var integerGapExclusions = 0
    private var integerGapProjections = 0L

    private fun isIntegerVar(variable: Int): Boolean = integerVars != null && integerVars[variable]
    private val allowIntegerGap: Boolean
        get() = integerGapExclusions < QFNRA_INTEGER_GAP_CONFLICTS_PER_REGION &&
            integerGapProjections < QFNRA_INTEGER_GAP_PROJECTIONS_PER_REGION

    suspend fun SequenceScope<PolynomialSingleCellSearch?>.runSearch(): PolynomialSingleCellSearch {
        var level = 0
        while (level < depth) {
            if (work.spentWork - lastYieldWork >= QFNRA_CELL_SEARCH_YIELD_WORK) {
                yield(null)
                lastYieldWork = work.spentWork
            }
            arithmetic.step()
            level = advance(level)
            if (level < 0) return PolynomialSingleCellSearch(null, lastRootCore)
        }
        return PolynomialSingleCellSearch(buildWitness())
    }

    // Assigns the coordinate of [level], or learns from its conflict. Answers the level to continue at, which is
    // negative once the region is refuted.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.advance(level: Int): Int {
        val variable = activeOrder[level]
        val fixedValue = fixed[variable]
        if (fixedValue != null) {
            if (isIntegerVar(variable) && !fixedValue.isInteger) {
                val coreSet = IntArrayList()
                for (id in fixedAtomIdsByLevel[level]) coreSet.add(id)
                lastRootCore = deduplicateSorted(coreSet)
                return -1
            }
            val fixedReal = algebraic.rational(fixedValue)
            val activeLearned = activeLearnedCellsAt(level)
            val rejector = findRejectorAtPoint(level, fixedReal, levelAtoms[level], activeLearned)
            if (rejector == null) {
                return assign(level, fixedReal)
            }
            return explainFixedConflict(level, variable, fixedValue, rejector)
        }
        val atoms = levelAtoms[level]
        val constantFail = findConstantFailure(level, atoms)
        if (constantFail != null) {
            return explainSingleAtomConflict(level, constantFail)
        }
        val activeLearned = activeLearnedCellsAt(level)
        val eq = selectSimplestEquation(level, atoms)
        if (eq != null) {
            work.equationalRootLevels?.let { work.equationalRootLevels = countOne(it) }
            val eqSpec = specializePoly(level, eq.polynomial)
            val eqRoots = ensureRoots(level, eqSpec)
            if (eqRoots.isEmpty()) {
                return explainSingleAtomConflict(level, eq)
            }
            val integerVar = isIntegerVar(variable)
            val enforceInteger = integerVar && allowIntegerGap
            val orderedRoots = orderCandidateRoots(eqRoots, preferIntegers = integerVar)
            val rejectors = arrayOfNulls<RootRejector>(eqRoots.size)
            var chosen: AlgebraicReal? = null
            for (rootIdx in orderedRoots) {
                arithmetic.step()
                val candidate = eqRoots[rootIdx]
                val realRej = findRejectorAtPoint(level, candidate, atoms, activeLearned, skipAtom = eq)
                val rej = realRej ?: if (enforceInteger && algebraic.exactInteger(candidate) == null) {
                    RootRejector.IntegerGap(algebraic.ceilInteger(candidate) - BIG_ONE)
                } else {
                    null
                }
                if (rej == null) {
                    chosen = candidate
                    break
                }
                rejectors[rootIdx] = rej
            }
            if (chosen != null) {
                return assign(level, chosen)
            }
            return explainEquationalConflict(level, eq, eqSpec, rejectors)
        }
        val enforceInteger = isIntegerVar(variable) && allowIntegerGap
        when (val linearCheck = tryLinearPreCheck(level, variable, atoms, activeLearned, enforceInteger)) {
            is LinearPreCheck.Assigned -> return assign(level, linearCheck.value)
            is LinearPreCheck.Conflict -> return explainCoverConflict(level, linearCheck.cover)
            LinearPreCheck.None -> Unit
        }
        val collected = collectInfeasibleIntervals(level, atoms, activeLearned)
        if (collected.fullLineAtom != null) {
            return explainSingleAtomConflict(level, collected.fullLineAtom)
        }
        val intervals = collected.intervals
        val fullLine = selectSimplestFullLine(intervals)
        if (fullLine != null) {
            return explainFullLineInterval(level, fullLine)
        }
        val sample = findFeasibleSampleFromIntervals(intervals, requireInteger = enforceInteger)
        if (sample != null) {
            return assign(level, sample)
        }
        val coverSource = if (enforceInteger) augmentWithIntegerGapIntervals(variable, intervals) else intervals
        val cover = computeMinimalCover(coverSource)
        return explainCoverConflict(level, cover)
    }

    private var lastRootCore: IntArray = EMPTY_INT_ARRAY

    private fun assign(level: Int, value: AlgebraicReal): Int {
        assignment[level] = value
        coordinates.set(activeOrder[level], value)
        if (work.liftedCells < Long.MAX_VALUE) work.liftedCells++
        return level + 1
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
            levelActiveLearned[j] = null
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
        levelActiveLearned[level]?.let { return it }
        val cells = learnedCells[level]
        val active = ArrayList<LearnedCell>()
        for (i in cells.indices) {
            arithmetic.step()
            val cell = cells[i]
            if (isGuardSatisfied(cell)) active.add(cell)
        }
        levelActiveLearned[level] = active
        return active
    }

    // Evaluates guards in ascending level order so lower delineability guards reject before dependent root lookups.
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

    private sealed interface LinearPreCheck {
        data object None : LinearPreCheck
        class Assigned(val value: AlgebraicReal) : LinearPreCheck
        class Conflict(val cover: List<InfeasibleInterval>) : LinearPreCheck
    }

    private class LinearBound(
        val value: AlgebraicReal,
        val strict: Boolean,
        val atom: ActiveAtom,
        val reductum: Polynomial,
    )

    // Extracts exact linear bounds at [level] before nonlinear root isolation: detects pure linear conflicts and
    // integer-empty linear strips immediately, and guides trial sampling into the feasible linear window.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.tryLinearPreCheck(
        level: Int,
        variable: Int,
        atoms: List<ActiveAtom>,
        activeLearned: List<LearnedCell>,
        enforceInteger: Boolean,
    ): LinearPreCheck {
        var bestLo: LinearBound? = null
        var bestHi: LinearBound? = null
        var neAtoms: ArrayList<Pair<AlgebraicReal, ActiveAtom>>? = null
        for (i in atoms.indices) {
            arithmetic.step()
            val atom = atoms[i]
            val spec = specializePoly(level, atom.polynomial)
            if (spec.effectiveDegree != 1) continue
            val root = ensureRoots(level, spec).singleOrNull() ?: continue
            if (atom.relation == PolynomialRelation.NE) {
                (neAtoms ?: ArrayList<Pair<AlgebraicReal, ActiveAtom>>().also { neAtoms = it }).add(root to atom)
                continue
            }
            val strict = atom.relation == PolynomialRelation.GT || atom.relation == PolynomialRelation.LT
            val increasing = atom.relation == PolynomialRelation.GE || atom.relation == PolynomialRelation.GT
            val isLower = (spec.effectiveLeadingSign > 0) == increasing
            val candidate = LinearBound(root, strict, atom, spec.effectiveReductum)
            if (isLower) {
                val cur = bestLo
                if (cur == null) {
                    bestLo = candidate
                } else {
                    val cmp = algebraic.compare(root, cur.value)
                    if (cmp > 0 || (cmp == 0 && (
                            (strict && !cur.strict) ||
                                (strict == cur.strict && isSimplerAtom(atom, cur.atom))
                            ))
                    ) {
                        bestLo = candidate
                    }
                }
            } else {
                val cur = bestHi
                if (cur == null) {
                    bestHi = candidate
                } else {
                    val cmp = algebraic.compare(root, cur.value)
                    if (cmp < 0 || (cmp == 0 && (
                            (strict && !cur.strict) ||
                                (strict == cur.strict && isSimplerAtom(atom, cur.atom))
                            ))
                    ) {
                        bestHi = candidate
                    }
                }
            }
        }
        if (bestLo != null && bestHi != null) {
            val cmp = algebraic.compare(bestLo.value, bestHi.value)
            val loIv = InfeasibleInterval(
                null, Endpoint(bestLo.value, bestLo.strict, bestLo.reductum), bestLo.atom, null,
            )
            val hiIv = InfeasibleInterval(
                Endpoint(bestHi.value, bestHi.strict, bestHi.reductum), null, bestHi.atom, null,
            )
            if (cmp > 0 || (cmp == 0 && (bestLo.strict || bestHi.strict))) {
                return LinearPreCheck.Conflict(listOf(loIv, hiIv))
            }
            if (cmp == 0) {
                val squeezed = bestLo.value
                neAtoms?.firstOrNull { algebraic.compare(it.first, squeezed) == 0 }?.let { (_, neAtom) ->
                    val neRed = specializePoly(level, neAtom.polynomial).effectiveReductum
                    val pt = Endpoint(squeezed, closed = true, neRed)
                    return LinearPreCheck.Conflict(listOf(loIv, InfeasibleInterval(pt, pt, neAtom, null), hiIv))
                }
                if (enforceInteger && algebraic.exactInteger(squeezed) == null) {
                    val floorInt = algebraic.ceilInteger(squeezed) - BIG_ONE
                    val xPoly = Polynomial.variable(variable)
                    val gap = InfeasibleInterval(
                        integerEndpoint(xPoly, floorInt), integerEndpoint(xPoly, floorInt + BIG_ONE), null, null,
                    )
                    return LinearPreCheck.Conflict(listOf(loIv, gap, hiIv))
                }
                if (findRejectorAtPoint(level, squeezed, atoms, activeLearned) == null) {
                    return LinearPreCheck.Assigned(squeezed)
                }
                return LinearPreCheck.None
            }
            if (enforceInteger) {
                val intSample = sampleIntegerInBounds(bestLo, bestHi)
                if (intSample == null) {
                    val exactLo = algebraic.exactInteger(bestLo.value)
                    val floorInt = exactLo ?: (algebraic.ceilInteger(bestLo.value) - BIG_ONE)
                    val xPoly = Polynomial.variable(variable)
                    val gap = InfeasibleInterval(
                        integerEndpoint(xPoly, floorInt), integerEndpoint(xPoly, floorInt + BIG_ONE), null, null,
                    )
                    return LinearPreCheck.Conflict(listOf(loIv, gap, hiIv))
                }
            }
        }
        val trial = tryLinearGuidedSamples(level, bestLo, bestHi, atoms, activeLearned, enforceInteger)
        if (trial != null) return LinearPreCheck.Assigned(trial)
        return LinearPreCheck.None
    }

    private fun sampleIntegerInBounds(lo: LinearBound, hi: LinearBound): AlgebraicReal? {
        val minInt = if (lo.strict) strictLowerInteger(lo.value, algebraic) else algebraic.ceilInteger(lo.value)
        val maxInt = if (hi.strict) algebraic.ceilInteger(hi.value) - BIG_ONE else weakUpperInteger(hi.value, algebraic)
        return closestIntegerInRange(minInt, maxInt, algebraic)
    }

    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun tryLinearGuidedSamples(
        level: Int,
        bestLo: LinearBound?,
        bestHi: LinearBound?,
        atoms: List<ActiveAtom>,
        activeLearned: List<LearnedCell>,
        enforceInteger: Boolean,
    ): AlgebraicReal? {
        if (bestLo == null && bestHi == null) {
            return tryQuickRationalSamples(level, atoms, activeLearned)
        }
        val candidates = ArrayList<AlgebraicReal>(4)
        fun withinBounds(v: AlgebraicReal): Boolean {
            if (bestLo != null) {
                val cmp = algebraic.compare(v, bestLo.value)
                if (cmp < 0 || (cmp == 0 && bestLo.strict)) return false
            }
            if (bestHi != null) {
                val cmp = algebraic.compare(v, bestHi.value)
                if (cmp > 0 || (cmp == 0 && bestHi.strict)) return false
            }
            return true
        }
        fun offer(v: AlgebraicReal) {
            if (enforceInteger && algebraic.exactInteger(v) == null) return
            if (!withinBounds(v)) return
            for (existing in candidates) {
                if (algebraic.compare(existing, v) == 0) return
            }
            candidates.add(v)
        }
        val primary = sampleInFeasibleInterval(
            lower = bestLo?.value,
            lowerClosed = bestLo != null && !bestLo.strict,
            upper = bestHi?.value,
            upperClosed = bestHi != null && !bestHi.strict,
            algebraic = algebraic,
        )
        offer(primary)
        offer(trialZero)
        offer(trialOne)
        offer(trialMinusOne)
        if (bestHi != null && candidates.size < 4) {
            val hiInt = if (bestHi.strict) {
                algebraic.ceilInteger(bestHi.value) - BIG_ONE
            } else {
                weakUpperInteger(bestHi.value, algebraic)
            }
            offer(algebraic.rational(BigFraction.ofInteger(hiInt)))
        }
        val primaryRat = primary.rational
        if (primaryRat != null && candidates.size < 4) {
            offer(algebraic.rational(primaryRat + BigFraction.ONE))
            if (candidates.size < 4) offer(algebraic.rational(primaryRat - BigFraction.ONE))
        }
        for (candidate in candidates) {
            arithmetic.step()
            if (findRejectorAtPoint(level, candidate, atoms, activeLearned) == null) return candidate
        }
        return null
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

    private fun isSimplerAtom(candidate: ActiveAtom, current: ActiveAtom): Boolean =
        isSimplerPoly(candidate.polynomial, current.polynomial, activeOrder[candidate.level])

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
        var leadingSign = 0
        var constantSign = 0
        val sparse = coefficients as? SparseCoefficients<*>
        for (idx in (sparse?.storedCount ?: coefficients.size) - 1 downTo 0) {
            arithmetic.step()
            val deg = if (sparse != null) sparse.degreeAt(idx) else idx
            val coeff = coefficients[deg]
            if (sparse == null && coeff.isZero) continue
            val s = algebraic.signAt(coeff, coordinates)
            if (s != 0) {
                effectiveDegree = deg
                leadingCoeff = coeff
                leadingSign = s
                if (deg == 0) constantSign = s
                break
            }
            vanishing.add(coeff)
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
            effectiveLeadingSign = leadingSign,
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

    private fun ensureSpecialized(level: Int, spec: SpecializedPoly): AlgebraicPolynomial {
        spec.specialized?.let { return it }
        val specialized = algebraic.specialize(spec.effectiveReductum, activeOrder[level], coordinates)
        spec.specialized = specialized
        return specialized
    }

    private fun linearRationalRoot(specialized: AlgebraicPolynomial): AlgebraicReal? {
        if (specialized.degree != 1) return null
        val coeffs = specialized.coefficients(algebraic)
        val c0 = coeffs[0].rational ?: return null
        val c1 = coeffs[1].rational ?: return null
        return algebraic.rational(c0.negated() * c1.reciprocal())
    }

    private fun rootsSync(level: Int, polynomial: Polynomial): List<AlgebraicReal> {
        val spec = specializePoly(level, polynomial)
        spec.roots?.let { return it }
        val roots = if (spec.effectiveDegree <= 0) {
            emptyList()
        } else {
            val specialized = ensureSpecialized(level, spec)
            if (specialized.isZero || specialized.degree == 0) emptyList()
            else linearRationalRoot(specialized)?.let(::listOf) ?: snapRationalRoots(algebraic.roots(specialized))
        }
        spec.roots = roots
        return roots
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.computeRoots(
        level: Int,
        spec: SpecializedPoly,
    ): List<AlgebraicReal> {
        if (spec.effectiveDegree <= 0) return emptyList()
        val specialized = ensureSpecialized(level, spec)
        if (specialized.isZero || specialized.degree == 0) return emptyList()
        linearRationalRoot(specialized)?.let { return listOf(it) }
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
        val specialized = ensureSpecialized(level, spec)
        val signs = IntArray(roots.size + 1)
        for (i in 0..roots.size) {
            arithmetic.step()
            val sample = algebraic.rational(
                algebraic.sampleBetween(roots.getOrNull(i - 1), roots.getOrNull(i)),
            )
            signs[i] = algebraic.signAt(specialized, sample)
        }
        spec.sectorSigns = signs
        return signs
    }

    private class CollectedIntervals(
        val intervals: List<InfeasibleInterval>,
        val fullLineAtom: ActiveAtom? = null,
    )

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.collectInfeasibleIntervals(
        level: Int,
        atoms: List<ActiveAtom>,
        activeLearned: List<LearnedCell>,
    ): CollectedIntervals {
        val orderedAtoms = if (atoms.size <= 1) atoms else {
            atoms.sortedWith { a, b ->
                arithmetic.step()
                val da = specializePoly(level, a.polynomial).effectiveDegree
                val db = specializePoly(level, b.polynomial).effectiveDegree
                if (da != db) da.compareTo(db)
                else a.polynomial.termCount.compareTo(b.polynomial.termCount)
            }
        }
        val intervals = ArrayList<InfeasibleInterval>()
        for (i in orderedAtoms.indices) {
            arithmetic.step()
            val atom = orderedAtoms[i]
            val spec = specializePoly(level, atom.polynomial)
            if (spec.effectiveDegree <= 0) {
                if (!atom.holds(spec.constantSign)) {
                    return CollectedIntervals(intervals, fullLineAtom = atom)
                }
                continue
            }
            val roots = ensureRoots(level, spec)
            val sectorSigns = ensureSectorSigns(level, spec, roots)
            if (roots.isEmpty() && !atom.holds(sectorSigns[0])) {
                return CollectedIntervals(intervals, fullLineAtom = atom)
            }
            addAtomInfeasibleIntervals(atom, spec.effectiveReductum, roots, sectorSigns, intervals)
        }
        for (i in activeLearned.indices) {
            arithmetic.step()
            val cell = activeLearned[i]
            intervals.add(when (val top = cell.topCell) {
                is LevelCell.Section -> {
                    val at = endpoint(level, top.root, closed = true)
                    InfeasibleInterval(at, at, null, cell)
                }
                is LevelCell.Sector -> InfeasibleInterval(
                    top.lower?.let { endpoint(level, it, closed = false) },
                    top.upper?.let { endpoint(level, it, closed = false) },
                    null, cell,
                )
            })
        }
        return CollectedIntervals(intervals)
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.endpoint(
        level: Int,
        root: RootExpr,
        closed: Boolean,
    ): Endpoint {
        val roots = ensureRoots(level, specializePoly(level, root.polynomial))
        return Endpoint(roots[root.rootIndex - 1], closed, root.polynomial)
    }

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
            val lower = if (startSlot == 0) null else {
                Endpoint(roots[(startSlot - 1) / 2], startSlot and 1 == 1, reductum)
            }
            val upper = if (slot == totalSlots - 1) null else Endpoint(roots[slot / 2], slot and 1 == 1, reductum)
            out.add(InfeasibleInterval(lower, upper, atom, null))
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
            return sampleInFeasibleInterval(null, false, first.lower, false, algebraic)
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
            val sample = sampleInFeasibleInterval(frontierVal, false, null, false, algebraic)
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
                    val gap = InfeasibleInterval(
                        integerEndpoint(xPoly, floorInt), integerEndpoint(xPoly, floorInt + BIG_ONE), null, null,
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

    private fun integerEndpoint(variable: Polynomial, value: BigInt): Endpoint {
        val rational = BigFraction.ofInteger(value)
        return Endpoint(
            algebraic.rational(rational), false, arithmetic.subtract(variable, Polynomial.constant(rational)),
        )
    }

    private fun exactIntegerReal(value: AlgebraicReal): AlgebraicReal? =
        algebraic.exactInteger(value)?.let { algebraic.rational(BigFraction.ofInteger(it)) }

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
            coreSet.addCore(rejector)
            lastRootCore = deduplicateSorted(coreSet)
            return -1
        }
        val projPolys = Array(level) { LinkedHashSet<Polynomial>() }
        val guardCells = Array(level) { LinkedHashSet<LevelCell>() }
        val eqPoly = arithmetic.subtract(Polynomial.variable(variable), Polynomial.constant(fixedValue))
        when (rejector) {
            is RootRejector.Atom -> {
                coreSet.add(rejector.atom.atomId)
                val spec = specializePoly(level, rejector.atom.polynomial)
                if (spec.effectiveDegree <= 0) {
                    addCoefficients(spec, projPolys, level)
                } else {
                    addSectionPairProjection(level, eqPoly, spec, projPolys)
                }
            }
            is RootRejector.Cell -> {
                addLearnedCellToCoreAndGuards(rejector.cell, guardCells, coreSet)
                projectEqAgainstLearnedTop(level, eqPoly, rejector.cell.topCell, projPolys)
            }
            is RootRejector.IntegerGap -> Unit
        }
        return generalizeAndBackjump(level, projPolys, guardCells, deduplicateSorted(coreSet))
    }

    private fun IntArrayList.addCore(rejector: RootRejector) {
        when (rejector) {
            is RootRejector.Atom -> add(rejector.atom.atomId)
            is RootRejector.Cell -> for (id in rejector.cell.coreAtoms) add(id)
            is RootRejector.IntegerGap -> Unit
        }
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
        val guardCells = Array(level) { LinkedHashSet<LevelCell>() }
        val spec = specializePoly(level, atom.polynomial)
        if (spec.effectiveDegree <= 0) {
            addCoefficients(spec, projPolys, level)
        } else {
            addIndividualDelineability(level, spec, projPolys)
        }
        return generalizeAndBackjump(level, projPolys, guardCells, intArrayOf(atom.atomId))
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
        val guardCells = Array(level) { LinkedHashSet<LevelCell>() }
        val coreSet = IntArrayList()
        addLearnedCellToCoreAndGuards(cell, guardCells, coreSet)
        return generalizeAndBackjump(level, projPolys, guardCells, deduplicateSorted(coreSet))
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.explainEquationalConflict(
        level: Int,
        eq: ActiveAtom,
        eqSpec: SpecializedPoly,
        rejectors: Array<RootRejector?>,
    ): Int {
        val coreSet = IntArrayList()
        coreSet.add(eq.atomId)
        if (level == 0) {
            for (i in rejectors.indices) {
                arithmetic.step()
                coreSet.addCore(checkNotNull(rejectors[i]))
            }
            lastRootCore = deduplicateSorted(coreSet)
            return -1
        }
        val beforeProj = work.projectedPolynomials
        val projPolys = Array(level) { LinkedHashSet<Polynomial>() }
        val guardCells = Array(level) { LinkedHashSet<LevelCell>() }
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
                        addCoefficients(spec, projPolys, level)
                    } else if (spec.effectiveReductum != eqSpec.effectiveReductum) {
                        addSectionPairProjection(level, eqSpec.effectiveReductum, spec, projPolys)
                    } else {
                        addVanishingCoefficients(spec, projPolys, level)
                    }
                }
                is RootRejector.Cell -> {
                    if (!seenCells.add(rej.cell)) continue
                    addLearnedCellToCoreAndGuards(rej.cell, guardCells, coreSet)
                    projectEqAgainstLearnedTop(level, eqSpec.effectiveReductum, rej.cell.topCell, projPolys)
                }
                is RootRejector.IntegerGap -> {
                    if (!seenGaps.add(rej.floor)) continue
                    val atFloor = arithmetic.substitute(
                        eqSpec.effectiveReductum, variable, Polynomial.constant(BigFraction.ofInteger(rej.floor)),
                    )
                    addProjectionPoly(atFloor, projPolys, level)
                    val atCeil = arithmetic.substitute(
                        eqSpec.effectiveReductum, variable,
                        Polynomial.constant(BigFraction.ofInteger(rej.floor + BIG_ONE)),
                    )
                    addProjectionPoly(atCeil, projPolys, level)
                }
            }
        }
        val target = generalizeAndBackjump(level, projPolys, guardCells, deduplicateSorted(coreSet))
        if (seenGaps.isNotEmpty()) {
            integerGapExclusions++
            integerGapProjections += (work.projectedPolynomials - beforeProj).coerceAtLeast(0L)
        }
        return target
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.projectEqAgainstLearnedTop(
        level: Int,
        eqPoly: Polynomial,
        topCell: LevelCell,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ) {
        val roots = when (topCell) {
            is LevelCell.Section -> listOf(topCell.root)
            is LevelCell.Sector -> listOfNotNull(topCell.lower, topCell.upper)
        }
        for (root in roots) {
            if (root.polynomial != eqPoly) addPairSubresultantsUpToNonzero(level, eqPoly, root.polynomial, projPolys)
        }
    }

    @Suppress("CyclomaticComplexMethod")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.explainCoverConflict(
        level: Int,
        cover: List<InfeasibleInterval>,
    ): Int {
        val hasIntegerGap = cover.any { it.sourceAtom == null && it.sourceCell == null }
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
            if (hasIntegerGap) integerGapExclusions++
            lastRootCore = deduplicateSorted(coreSet)
            return -1
        }
        val beforeProj = work.projectedPolynomials
        val projPolys = Array(level) { LinkedHashSet<Polynomial>() }
        val guardCells = Array(level) { LinkedHashSet<LevelCell>() }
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
                    addCoefficients(spec, projPolys, level)
                } else if (delineated.add(spec.effectiveReductum)) {
                    addIndividualDelineability(level, spec, projPolys)
                } else {
                    addVanishingCoefficients(spec, projPolys, level)
                }
            } else if (cell != null) {
                addLearnedCellToCoreAndGuards(cell, guardCells, coreSet)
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
        val target = generalizeAndBackjump(level, projPolys, guardCells, deduplicateSorted(coreSet))
        if (hasIntegerGap) {
            integerGapExclusions++
            integerGapProjections += (work.projectedPolynomials - beforeProj).coerceAtLeast(0L)
        }
        return target
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.generalizeAndBackjump(
        conflictLevel: Int,
        projPolys: Array<LinkedHashSet<Polynomial>>,
        guardCellsByLevel: Array<LinkedHashSet<LevelCell>>,
        coreAtoms: IntArray,
    ): Int {
        var topCandidate = conflictLevel - 1
        while (topCandidate >= 0 && projPolys[topCandidate].isEmpty() && guardCellsByLevel[topCandidate].isEmpty()) {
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
            val levelPolys = projPolys[j]
            val levelGuards = guardCellsByLevel[j]
            if (levelPolys.isEmpty() && levelGuards.isEmpty()) continue
            // A lone inherited guard with no new projections at level j stays delineable over its lower guards.
            if (levelPolys.isEmpty() && levelGuards.size == 1) {
                constructedCells[j] = levelGuards.first()
                continue
            }
            val savedAbove = ArrayList<Pair<Int, AlgebraicReal>>()
            for (k in j until conflictLevel) {
                val v = assignment[k] ?: continue
                savedAbove.add(k to v)
                coordinates.clear(activeOrder[k])
            }
            val cell = try {
                constructSingleCellAtLevel(j, levelPolys, levelGuards, checkNotNull(assignment[j]), projPolys)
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
            topCell = checkNotNull(constructedCells[effectiveTop]),
            guardLevels = guardLevelsList.toIntArray(),
            guardCells = guardCellsList.toTypedArray(),
            coreAtoms = coreAtoms,
        )
        learnedCells[effectiveTop].add(learned)
        levelActiveLearned[effectiveTop]?.add(learned)
        backjumpTo(effectiveTop, conflictLevel)
        return effectiveTop
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.constructSingleCellAtLevel(
        level: Int,
        polys: LinkedHashSet<Polynomial>,
        guardCells: LinkedHashSet<LevelCell>,
        sample: AlgebraicReal,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ): LevelCell? {
        val variable = activeOrder[level]
        val active = ArrayList<SpecializedPoly>(polys.size)
        val seenReducta = HashSet<Polynomial>()
        var polySection: SpecializedPoly? = null
        for (poly in polys) {
            arithmetic.step()
            val spec = specializePoly(level, poly)
            if (spec.effectiveDegree <= 0) {
                addCoefficients(spec, projPolys, level)
                continue
            }
            if (!seenReducta.add(spec.effectiveReductum)) {
                addVanishingCoefficients(spec, projPolys, level)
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
                if (polySection == null ||
                    isSimplerPoly(spec.effectiveReductum, polySection.effectiveReductum, variable)
                ) {
                    polySection = spec
                }
            }
        }
        if (active.isEmpty() && guardCells.isEmpty()) return null
        val guardSections = ArrayList<LevelCell.Section>()
        val guardSectors = ArrayList<LevelCell.Sector>()
        val guardPolys = HashSet<Polynomial>()
        for (g in guardCells) {
            arithmetic.step()
            when (g) {
                is LevelCell.Section -> {
                    guardSections.add(g)
                    guardPolys.add(g.root.polynomial)
                }
                is LevelCell.Sector -> {
                    guardSectors.add(g)
                    g.lower?.let { guardPolys.add(it.polynomial) }
                    g.upper?.let { guardPolys.add(it.polynomial) }
                }
            }
        }
        if (guardSections.isNotEmpty() || polySection != null) {
            return constructSectionCellAtLevel(
                level, variable, sample, active, guardCells, guardSections, guardPolys, polySection, projPolys,
            )
        }
        return constructSectorCellAtLevel(level, variable, sample, active, guardSectors, guardPolys, projPolys)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.constructSectionCellAtLevel(
        level: Int,
        variable: Int,
        sample: AlgebraicReal,
        active: List<SpecializedPoly>,
        guardCells: LinkedHashSet<LevelCell>,
        guardSections: List<LevelCell.Section>,
        guardPolys: HashSet<Polynomial>,
        polySection: SpecializedPoly?,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ): LevelCell.Section {
        var bestGuardSection: LevelCell.Section? = null
        for (g in guardSections) {
            arithmetic.step()
            if (bestGuardSection == null ||
                isSimplerPoly(g.root.polynomial, bestGuardSection.root.polynomial, variable)
            ) {
                bestGuardSection = g
            }
        }
        val usePolySection = polySection != null && (
            bestGuardSection == null || (
                polySection.effectiveReductum != bestGuardSection.root.polynomial &&
                    isSimplerPoly(polySection.effectiveReductum, bestGuardSection.root.polynomial, variable)
                )
            )
        val sectionPoly: Polynomial
        val rootIndex: Int
        if (usePolySection) {
            val chosen = checkNotNull(polySection)
            sectionPoly = chosen.effectiveReductum
            val sectionRoots = ensureRoots(level, chosen)
            var matched = -1
            for (i in sectionRoots.indices) {
                arithmetic.step()
                if (algebraic.compare(sectionRoots[i], sample) == 0) {
                    matched = i + 1
                    break
                }
            }
            check(matched > 0) { "section polynomial vanished at sample without matching an isolated root" }
            rootIndex = matched
            if (sectionPoly !in guardPolys) {
                addIndividualDelineability(level, chosen, projPolys)
            } else {
                addVanishingCoefficients(chosen, projPolys, level)
            }
        } else {
            val chosen = checkNotNull(bestGuardSection)
            sectionPoly = chosen.root.polynomial
            rootIndex = chosen.root.rootIndex
        }
        for (i in active.indices) {
            arithmetic.step()
            val other = active[i]
            val otherPoly = other.effectiveReductum
            if (otherPoly == sectionPoly) {
                if (other !== polySection) addVanishingCoefficients(other, projPolys, level)
                continue
            }
            if (otherPoly in guardPolys) {
                addVanishingCoefficients(other, projPolys, level)
                addPairSubresultantsUpToNonzero(level, sectionPoly, otherPoly, projPolys)
            } else {
                addSectionPairProjection(level, sectionPoly, other, projPolys)
            }
        }
        for (g in guardCells) {
            arithmetic.step()
            when (g) {
                is LevelCell.Section -> {
                    if (g.root.polynomial != sectionPoly) {
                        addPairSubresultantsUpToNonzero(level, sectionPoly, g.root.polynomial, projPolys)
                    }
                }
                is LevelCell.Sector -> {
                    g.lower?.let { low ->
                        if (low.polynomial != sectionPoly) {
                            addPairSubresultantsUpToNonzero(level, sectionPoly, low.polynomial, projPolys)
                        }
                    }
                    g.upper?.let { up ->
                        if (up.polynomial != sectionPoly) {
                            addPairSubresultantsUpToNonzero(level, sectionPoly, up.polynomial, projPolys)
                        }
                    }
                }
            }
        }
        return LevelCell.Section(RootExpr(sectionPoly, rootIndex))
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.constructSectorCellAtLevel(
        level: Int,
        variable: Int,
        sample: AlgebraicReal,
        active: List<SpecializedPoly>,
        guardSectors: List<LevelCell.Sector>,
        guardPolys: HashSet<Polynomial>,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ): LevelCell.Sector? {
        val below = NearestRoot(variable, 1)
        val above = NearestRoot(variable, -1)
        val maxBelow = arrayOfNulls<AlgebraicReal>(active.size)
        val minAbove = arrayOfNulls<AlgebraicReal>(active.size)
        val linearBelow = ArrayList<Pair<AlgebraicReal, Polynomial>>()
        val linearAbove = ArrayList<Pair<AlgebraicReal, Polynomial>>()
        for (i in active.indices) {
            arithmetic.step()
            val spec = active[i]
            val reductum = spec.effectiveReductum
            if (reductum !in guardPolys) {
                addIndividualDelineability(level, spec, projPolys)
            } else {
                addVanishingCoefficients(spec, projPolys, level)
            }
            val roots = ensureRoots(level, spec)
            for (rIdx in roots.indices) {
                arithmetic.step()
                val r = roots[rIdx]
                if (algebraic.compare(r, sample) < 0) {
                    maxBelow[i] = r
                    below.offer(r, reductum, rIdx + 1)
                    if (spec.effectiveDegree == 1) linearBelow.add(r to reductum)
                } else {
                    if (minAbove[i] == null) minAbove[i] = r
                    above.offer(r, reductum, rIdx + 1)
                    if (spec.effectiveDegree == 1) linearAbove.add(r to reductum)
                }
            }
        }
        for (g in guardSectors) {
            arithmetic.step()
            g.lower?.let { low ->
                val spec = specializePoly(level, low.polynomial)
                val r = ensureRoots(level, spec)[low.rootIndex - 1]
                below.offer(r, low.polynomial, low.rootIndex)
                if (spec.effectiveDegree == 1) linearBelow.add(r to low.polynomial)
            }
            g.upper?.let { up ->
                val spec = specializePoly(level, up.polynomial)
                val r = ensureRoots(level, spec)[up.rootIndex - 1]
                above.offer(r, up.polynomial, up.rootIndex)
                if (spec.effectiveDegree == 1) linearAbove.add(r to up.polynomial)
            }
        }
        val bestLowerExpr = below.expression
        val bestUpperExpr = above.expression
        if (bestLowerExpr == null && bestUpperExpr == null) return null
        val sameGuardPair = bestLowerExpr != null && bestUpperExpr != null &&
            guardSectors.any { it.lower == bestLowerExpr && it.upper == bestUpperExpr }
        if (!sameGuardPair && bestLowerExpr != null && bestUpperExpr != null &&
            bestLowerExpr.polynomial != bestUpperExpr.polynomial
        ) {
            addPairSubresultantsUpToNonzero(level, bestLowerExpr.polynomial, bestUpperExpr.polynomial, projPolys)
        }
        for (g in guardSectors) {
            arithmetic.step()
            g.lower?.let { low ->
                if (bestLowerExpr != null && low.polynomial != bestLowerExpr.polynomial) {
                    addPairSubresultantsUpToNonzero(level, low.polynomial, bestLowerExpr.polynomial, projPolys)
                }
            }
            g.upper?.let { up ->
                if (bestUpperExpr != null && up.polynomial != bestUpperExpr.polynomial) {
                    addPairSubresultantsUpToNonzero(level, up.polynomial, bestUpperExpr.polynomial, projPolys)
                }
            }
        }
        val bestLowerDeg = bestLowerExpr?.polynomial?.degree(variable) ?: 0
        val bestUpperDeg = bestUpperExpr?.polynomial?.degree(variable) ?: 0
        for (i in active.indices) {
            arithmetic.step()
            val poly = active[i].effectiveReductum
            val polyDeg = active[i].effectiveDegree
            val loRoot = maxBelow[i]
            if (loRoot != null && bestLowerExpr != null && poly != bestLowerExpr.polynomial) {
                val lowerPoly = bestLowerExpr.polynomial
                val target = if (polyDeg >= 2 && bestLowerDeg >= 2) {
                    findLinearBarrier(loRoot, checkNotNull(below.value), linearBelow, lowerPoly, variable) ?: lowerPoly
                } else {
                    lowerPoly
                }
                addPairSubresultantsUpToNonzero(level, poly, target, projPolys)
            }
            val hiRoot = minAbove[i]
            if (hiRoot != null && bestUpperExpr != null && poly != bestUpperExpr.polynomial) {
                val upperPoly = bestUpperExpr.polynomial
                val target = if (polyDeg >= 2 && bestUpperDeg >= 2) {
                    findLinearBarrier(checkNotNull(above.value), hiRoot, linearAbove, upperPoly, variable) ?: upperPoly
                } else {
                    upperPoly
                }
                addPairSubresultantsUpToNonzero(level, poly, target, projPolys)
            }
        }
        return LevelCell.Sector(bestLowerExpr, bestUpperExpr)
    }

    // Picks the simplest linear polynomial whose root separates [lo, hi], replacing a nonlinear-nonlinear resultant
    // with a linear substitution while preserving root order by transitivity through the linear guard.
    private fun findLinearBarrier(
        lo: AlgebraicReal,
        hi: AlgebraicReal,
        candidates: List<Pair<AlgebraicReal, Polynomial>>,
        exclude: Polynomial,
        variable: Int,
    ): Polynomial? {
        var best: Polynomial? = null
        for (i in candidates.indices) {
            arithmetic.step()
            val (root, poly) = candidates[i]
            if (poly == exclude) continue
            if (algebraic.compare(lo, root) <= 0 && algebraic.compare(root, hi) <= 0) {
                if (best == null || isSimplerPoly(poly, best, variable)) best = poly
            }
        }
        return best
    }

    // The offered root nearest to the sample: the largest root below it for side 1, the smallest above it for side -1.
    private inner class NearestRoot(private val variable: Int, private val side: Int) {
        var value: AlgebraicReal? = null
            private set
        var expression: RootExpr? = null
            private set

        fun offer(root: AlgebraicReal, polynomial: Polynomial, rootIndex: Int) {
            val previous = value
            val best = expression
            if (previous != null && best != null) {
                val nearer = side * algebraic.compare(root, previous)
                if (nearer < 0 || (nearer == 0 && !isSimplerPoly(polynomial, best.polynomial, variable))) return
            }
            value = root
            expression = RootExpr(polynomial, rootIndex)
        }
    }

    private fun addVanishingCoefficients(
        spec: SpecializedPoly,
        projPolys: Array<LinkedHashSet<Polynomial>>,
        maxLevel: Int,
    ) {
        if (maxLevel == 0) return
        for (c in spec.vanishingCoeffs) addProjectionPoly(c, projPolys, maxLevel)
    }

    private fun addCoefficients(
        spec: SpecializedPoly,
        projPolys: Array<LinkedHashSet<Polynomial>>,
        maxLevel: Int,
    ) {
        if (maxLevel == 0) return
        addVanishingCoefficients(spec, projPolys, maxLevel)
        spec.effectiveLeadingCoeff?.let { addProjectionPoly(it, projPolys, maxLevel) }
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.addIndividualDelineability(
        level: Int,
        spec: SpecializedPoly,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ) {
        if (level == 0) return
        addCoefficients(spec, projPolys, level)
        if (spec.effectiveDegree <= 1) return
        val variable = activeOrder[level]
        val poly = spec.effectiveReductum
        addSelfSubresultantsUpToNonzero(level, poly, variable, projPolys)
    }

    // On a delineable section, res(section, other) != 0 already forbids any finite common root even where ldcf(other)
    // vanishes, so ldcf(other) is only needed when the resultant vanishes at the sample point.
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.addSectionPairProjection(
        level: Int,
        sectionPoly: Polynomial,
        other: SpecializedPoly,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ) {
        if (level == 0) return
        addVanishingCoefficients(other, projPolys, level)
        val variable = activeOrder[level]
        val otherPoly = other.effectiveReductum
        if (sectionPoly.variables.size <= 1 && otherPoly.variables.size <= 1) return
        val res = computePairResultant(sectionPoly, otherPoly, variable)
        if (algebraic.signAt(res, coordinates) != 0) {
            addProjectionPoly(res, projPolys, level)
        } else {
            other.effectiveLeadingCoeff?.let { addProjectionPoly(it, projPolys, level) }
            if (other.effectiveDegree > 1) {
                addSelfSubresultantsUpToNonzero(level, otherPoly, variable, projPolys)
            }
            addPairSubresultantsUpToNonzero(level, sectionPoly, otherPoly, projPolys)
        }
    }

    @Suppress("ReturnCount")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.addSelfSubresultantsUpToNonzero(
        level: Int,
        poly: Polynomial,
        variable: Int,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ) {
        if (level == 0 || poly.variables.size <= 1) return
        val deg = poly.degree(variable)
        if (deg <= 1) return
        val maxPscs = deg - 1
        val cached = subresultantCache?.getDiscriminant(poly, variable)
        if (cached != null) {
            if (addSubresultantPrefix(cached, projPolys, level) || cached.size >= maxPscs) return
            extendSelfSubresultants(level, poly, variable, cached, maxPscs, projPolys)
            return
        }
        val disc = computeSelfDiscriminant(poly, variable)
        addProjectionPoly(disc, projPolys, level)
        if (algebraic.signAt(disc, coordinates) != 0 || maxPscs == 1) return
        extendSelfSubresultants(level, poly, variable, listOf(disc), maxPscs, projPolys)
    }

    @Suppress("LongParameterList")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.extendSelfSubresultants(
        level: Int,
        poly: Polynomial,
        variable: Int,
        prefix: List<Polynomial>,
        maxPscs: Int,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ) {
        val deriv = arithmetic.derivative(poly, variable)
        val ldcf = leadingCoefficient(poly, variable)
        val extended = ArrayList<Polynomial>(maxPscs).apply { addAll(prefix) }
        for (idx in prefix.size until maxPscs) {
            arithmetic.step()
            val raw = awaitResult(arithmetic.preparePrincipalSubresultant(poly, deriv, variable, idx))
            val psc = divideByLeadingCoeff(raw, ldcf)
            extended.add(psc)
            addProjectionPoly(psc, projPolys, level)
            if (algebraic.signAt(psc, coordinates) != 0) break
        }
        subresultantCache?.putDiscriminant(poly, variable, extended)
    }

    @Suppress("ReturnCount")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.addPairSubresultantsUpToNonzero(
        level: Int,
        first: Polynomial,
        second: Polynomial,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ) {
        if (level == 0) return
        if (first.variables.size <= 1 && second.variables.size <= 1) return
        val variable = activeOrder[level]
        val minDeg = minOf(first.degree(variable), second.degree(variable))
        if (minDeg <= 0) return
        val cached = subresultantCache?.getPair(first, second, variable)
        if (cached != null) {
            if (addSubresultantPrefix(cached, projPolys, level) || cached.size >= minDeg) return
            extendPairSubresultants(level, first, second, variable, cached, minDeg, projPolys)
            return
        }
        val res = computePairResultant(first, second, variable)
        addProjectionPoly(res, projPolys, level)
        if (algebraic.signAt(res, coordinates) != 0 || minDeg == 1) return
        extendPairSubresultants(level, first, second, variable, listOf(res), minDeg, projPolys)
    }

    @Suppress("LongParameterList")
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.extendPairSubresultants(
        level: Int,
        first: Polynomial,
        second: Polynomial,
        variable: Int,
        prefix: List<Polynomial>,
        minDeg: Int,
        projPolys: Array<LinkedHashSet<Polynomial>>,
    ) {
        val extended = ArrayList<Polynomial>(minDeg).apply { addAll(prefix) }
        for (idx in prefix.size until minDeg) {
            arithmetic.step()
            val psc = awaitResult(arithmetic.preparePrincipalSubresultant(first, second, variable, idx))
            extended.add(psc)
            addProjectionPoly(psc, projPolys, level)
            if (algebraic.signAt(psc, coordinates) != 0) break
        }
        subresultantCache?.putPair(first, second, variable, extended)
    }

    // Returns true once a subresultant nonzero at the current point has been projected.
    private fun addSubresultantPrefix(
        pscs: List<Polynomial>,
        projPolys: Array<LinkedHashSet<Polynomial>>,
        maxLevel: Int,
    ): Boolean {
        for (i in pscs.indices) {
            arithmetic.step()
            val psc = pscs[i]
            addProjectionPoly(psc, projPolys, maxLevel)
            if (algebraic.signAt(psc, coordinates) != 0) return true
        }
        return false
    }

    private fun leadingCoefficient(poly: Polynomial, variable: Int): Polynomial {
        val deg = poly.degree(variable)
        val coeffs = arithmetic.coefficients(poly, variable)
        return coeffs[deg]
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.divideByLeadingCoeff(
        poly: Polynomial,
        ldcf: Polynomial,
    ): Polynomial {
        if (poly.isZero || ldcf.variables.isEmpty()) return poly
        return awaitResult(arithmetic.prepareDivision(poly, ldcf))
    }

    // Computes disc(poly) = res(poly, poly') / ldcf(poly); ldcf(poly) is already projected by addCoefficients, so
    // dividing it out prevents duplicate factors and spurious zero resultants at lower levels.
    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.computeSelfDiscriminant(
        poly: Polynomial,
        variable: Int,
    ): Polynomial {
        subresultantCache?.getSelfResultant(poly, variable)?.let { return it }
        val deg = poly.degree(variable)
        val disc = if (deg == 2) {
            val coeffs = arithmetic.coefficients(poly, variable)
            val c = coeffs[0]
            val b = coeffs[1]
            val a = coeffs[2]
            val b2 = awaitResult(arithmetic.prepareMultiply(b, b))
            val ac = awaitResult(arithmetic.prepareMultiply(a, c))
            arithmetic.subtract(b2, arithmetic.scale(ac, BigFraction.ofLong(4)))
        } else {
            val deriv = arithmetic.derivative(poly, variable)
            val res = awaitResult(arithmetic.prepareResultant(poly, deriv, variable))
            divideByLeadingCoeff(res, leadingCoefficient(poly, variable))
        }
        if (deg == 2) {
            subresultantCache?.putDiscriminant(poly, variable, listOf(disc))
        } else {
            subresultantCache?.putSelfResultant(poly, variable, disc)
        }
        return disc
    }

    @Suppress("ReturnCount")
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
        val d1 = first.degree(variable)
        val d2 = second.degree(variable)
        val res = when {
            d1 == 1 && d2 == 1 -> linearPairResultant(first, second, variable)
            d1 == 1 -> linearAgainstHigherResultant(first, second, variable)
            d2 == 1 -> linearAgainstHigherResultant(second, first, variable)
            else -> awaitResult(arithmetic.prepareResultant(first, second, variable))
        }
        val minDeg = minOf(d1, d2)
        if (minDeg == 1) {
            subresultantCache?.putPair(first, second, variable, listOf(res))
        } else {
            subresultantCache?.putPairResultant(first, second, variable, res)
        }
        return res
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.linearPairResultant(
        first: Polynomial,
        second: Polynomial,
        variable: Int,
    ): Polynomial {
        val c1 = arithmetic.coefficients(first, variable)
        val c2 = arithmetic.coefficients(second, variable)
        val b1 = c1[0]
        val a1 = c1[1]
        val b2 = c2[0]
        val a2 = c2[1]
        if (a1.variables.isNotEmpty() && a1.termCount == a2.termCount) {
            val ratio = a2.terms.last().coefficient * a1.terms.last().coefficient.reciprocal()
            if (arithmetic.scale(a1, ratio) == a2) {
                return arithmetic.subtract(b2, arithmetic.scale(b1, ratio))
            }
        }
        val t1 = awaitResult(arithmetic.prepareMultiply(a1, b2))
        val t2 = awaitResult(arithmetic.prepareMultiply(b1, a2))
        return arithmetic.subtract(t1, t2)
    }

    private suspend fun SequenceScope<PolynomialSingleCellSearch?>.linearAgainstHigherResultant(
        linear: Polynomial,
        higher: Polynomial,
        variable: Int,
    ): Polynomial {
        val linCoeffs = arithmetic.coefficients(linear, variable)
        val b = linCoeffs[0]
        val a = linCoeffs[1]
        if (a.variables.isEmpty()) {
            val replacement = arithmetic.scale(b, a.terms.single().coefficient.reciprocal().negated())
            return arithmetic.substitute(higher, variable, replacement)
        }
        val coeffs = arithmetic.coefficients(higher, variable)
        val deg = higher.degree(variable)
        val negB = arithmetic.negate(b)
        var acc = coeffs[deg]
        var aPow = Polynomial.ONE
        for (k in deg - 1 downTo 0) {
            arithmetic.step()
            aPow = awaitResult(arithmetic.prepareMultiply(aPow, a))
            acc = awaitResult(arithmetic.prepareMultiply(acc, negB))
            val ck = coeffs[k]
            if (!ck.isZero) {
                acc = arithmetic.add(acc, awaitResult(arithmetic.prepareMultiply(ck, aPow)))
            }
        }
        return acc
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
        guardCellsByLevel: Array<LinkedHashSet<LevelCell>>,
        coreSet: IntArrayList,
    ) {
        for (id in cell.coreAtoms) coreSet.add(id)
        for (i in cell.guardLevels.indices) {
            arithmetic.step()
            val lvl = cell.guardLevels[i]
            if (lvl in guardCellsByLevel.indices) {
                guardCellsByLevel[lvl].add(cell.guardCells[i])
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

    @Suppress("ReturnCount")
    private fun insertCanonicalPoly(
        raw: Polynomial,
        projPolys: Array<LinkedHashSet<Polynomial>>,
        maxLevel: Int,
    ) {
        var poly = raw
        val vars = poly.variables
        if (vars.isEmpty()) return
        var lvl = -1
        for (v in vars) {
            arithmetic.step()
            val candidate = varToLevel[v]
            if (candidate > lvl) lvl = candidate
        }
        if (lvl !in 0 until maxLevel) return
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
        val canonical = primitiveIntegerCanonical(poly)
        if (projPolys[lvl].add(canonical)) {
            if (work.projectedPolynomials < Long.MAX_VALUE) work.projectedPolynomials++
        }
    }

    // Normalizes [poly] to its unique primitive integer form with positive trailing term, preserving canonical
    // deduplication while avoiding fractional denominators in downstream Bareiss resultants.
    private fun primitiveIntegerCanonical(poly: Polynomial): Polynomial {
        val terms = poly.terms
        var lcmDen = BIG_ONE
        for (term in terms) {
            arithmetic.step()
            val den = term.coefficient.den
            if (den != BIG_ONE) lcmDen = lcmDen.lcm(den)
        }
        val scaled = Array<BigInt>(terms.size) { i ->
            arithmetic.step()
            val coeff = terms[i].coefficient
            if (lcmDen == coeff.den) coeff.num else coeff.num * (lcmDen / coeff.den)
        }
        var content = BIG_ZERO
        for (c in scaled) {
            arithmetic.step()
            content = content.gcd(c.abs())
            if (content == BIG_ONE) break
        }
        val flip = scaled.last().signum() < 0
        if (lcmDen == BIG_ONE && content == BIG_ONE && !flip) return poly
        val normalized = ArrayList<PolynomialTerm>(terms.size)
        for (i in terms.indices) {
            arithmetic.step()
            var c = if (content == BIG_ONE) scaled[i] else scaled[i] / content
            if (flip) c = -c
            normalized.add(PolynomialTerm(terms[i].monomial, BigFraction.ofInteger(c)))
        }
        return Polynomial.of(normalized)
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
                val signed = formula.atoms[atomId].asserted(truth)
                if (signed.polynomial.variables.isEmpty()) {
                    if (!signed.constantTruth()) {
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
    return algebraic.rational(BigFraction.ofInteger(chosen))
}

private fun sampleLowerBoundedInterval(
    lower: AlgebraicReal,
    lowerClosed: Boolean,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal {
    val s = algebraic.sign(lower)
    if (s < 0 || (s == 0 && lowerClosed)) return algebraic.rational(BigFraction.ZERO)
    val chosen = if (lowerClosed) algebraic.ceilInteger(lower) else strictLowerInteger(lower, algebraic)
    return algebraic.rational(BigFraction.ofInteger(chosen))
}

private fun strictLowerInteger(value: AlgebraicReal, algebraic: AlgebraicArithmetic): BigInt {
    val c = algebraic.ceilInteger(value)
    return if (algebraic.compare(value, algebraic.rational(BigFraction.ofInteger(c))) == 0) c + BIG_ONE else c
}

private fun weakUpperInteger(value: AlgebraicReal, algebraic: AlgebraicArithmetic): BigInt {
    val c = algebraic.ceilInteger(value)
    return if (algebraic.compare(value, algebraic.rational(BigFraction.ofInteger(c))) == 0) c else c - BIG_ONE
}

private fun closestIntegerInRange(
    loInt: BigInt,
    hiInt: BigInt,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal? {
    if (loInt > hiInt) return null
    val chosen = when {
        loInt.signum() <= 0 && hiInt.signum() >= 0 -> BigFraction.ZERO
        loInt.signum() > 0 -> BigFraction.ofInteger(loInt)
        else -> BigFraction.ofInteger(hiInt)
    }
    return algebraic.rational(chosen)
}
