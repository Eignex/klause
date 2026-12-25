package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AffineLineEvaluation
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.PolynomialTerm
import com.eignex.klause.theory.qfnra.PolynomialSigns.ALL_SIGNS
import com.eignex.klause.theory.qfnra.PolynomialSigns.NEGATIVE_SIGN
import com.eignex.klause.theory.qfnra.PolynomialSigns.POSITIVE_SIGN
import com.eignex.klause.theory.qfnra.PolynomialSigns.ZERO_SIGN
import com.eignex.klause.theory.qfnra.PolynomialSigns.relationSigns
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.awaitResult
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

internal class PolynomialSampleCheck(val assignment: QfNraAssignment?)
internal class PolynomialCellSearchResult(
    val point: Map<Int, AlgebraicReal>?,
    val rejectedAtoms: IntArray? = null,
)

// Depth-first lifting over cylindrical algebraic decomposition cells: per coordinate, the projection
// polynomials' roots split the line into sections and sectors, each sampled once. Collins, "Quantifier
// elimination for real closed fields by cylindrical algebraic decomposition", LNCS 33, 1975.
// https://doi.org/10.1007/3-540-07407-4_17
internal fun prepareCellSearch(
    formula: PolynomialFormula,
    region: PolynomialBooleanRegion,
    projection: PolynomialProjection,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
    work: QfNraWork,
    fixed: Map<Int, BigFraction>,
    family: Set<Polynomial>? = null,
): Iterator<PolynomialCellSearchResult?> = sequence {
    val coordinates = HashMap<Int, AlgebraicReal>()
    val atoms = RegionAtoms(formula, region, projection, arithmetic, algebraic)
    val trackRejected = family == null
    val rejectedSeen = if (trackRejected) BooleanArray(formula.atoms.size) else null
    val rejectedList = if (trackRejected) IntArrayList() else null
    val rootRejected = atoms.rejectedAtRoot()
    if (rootRejected != null || projection.variableCount == 0) {
        val core = if (rootRejected != null && trackRejected) intArrayOf(rootRejected) else null
        yield(PolynomialCellSearchResult(if (rootRejected != null) null else coordinates, core))
        return@sequence
    }
    val independent = if (family == null) emptySet()
    else independentRegionAtoms(formula, region, family, fixed, arithmetic)
    val frames = ArrayDeque<CadFrame>()
    frames.addLast(liftFrame(projection, 0, coordinates, arithmetic, algebraic, fixed))
    var started = work.spentWork
    while (frames.isNotEmpty()) {
        if (work.spentWork - started >= 4_096) {
            yield(null)
            started = work.spentWork
        }
        arithmetic.step()
        val frame = frames.last()
        if (frame.nextCell >= frame.cellCount) {
            coordinates.remove(frame.variable)
            frames.removeLast()
            continue
        }
        val cell = frame.nextCell++
        val root = (cell / 2).toInt()
        val coordinate = frame.point ?: if (frame.rootsOnly) frame.roots[cell.toInt()]
        else if (cell and 1L != 0L) frame.roots[root] else {
            algebraic.rational(algebraic.sampleBetween(frame.roots.getOrNull(root - 1), frame.roots.getOrNull(root)))
        }
        coordinates[frame.variable] = coordinate
        if (work.liftedCells < Long.MAX_VALUE) work.liftedCells++
        val rejected = atoms.rejectedAt(frame.level, coordinates)
        if (rejected != null) {
            if (rejectedSeen != null && !rejectedSeen[rejected]) {
                rejectedSeen[rejected] = true
                rejectedList!!.add(rejected)
            }
            // Unprojected coordinates have one fixed sector sample throughout this family's CAD.
            if (rejected in independent) break
            continue
        }
        if (frame.level + 1 < projection.variableCount) {
            frames.addLast(liftFrame(projection, frame.level + 1, coordinates, arithmetic, algebraic, fixed))
        } else {
            yield(PolynomialCellSearchResult(coordinates))
            return@sequence
        }
    }
    yield(PolynomialCellSearchResult(null, rejectedList?.toIntArray()))
}.iterator()

private fun independentRegionAtoms(
    formula: PolynomialFormula,
    region: PolynomialBooleanRegion,
    family: Set<Polynomial>,
    fixed: Map<Int, BigFraction>,
    arithmetic: PolynomialArithmetic,
): Set<Int> {
    val projectedVariables = HashSet<Int>()
    for (polynomial in family) {
        for (variable in polynomial.variables) {
            arithmetic.step()
            projectedVariables.add(variable)
        }
    }
    val independent = HashSet<Int>()
    for (index in region.atoms.keys) {
        arithmetic.step()
        val polynomial = formula.atoms[index].polynomial
        if (polynomial !in family && polynomial.variables.none {
                arithmetic.step()
                it in projectedVariables && it !in fixed
            }
        ) independent.add(index)
    }
    return independent
}

private class CadFrame(
    val level: Int,
    val variable: Int,
    val roots: List<AlgebraicReal>,
    val point: AlgebraicReal? = null,
    val rootsOnly: Boolean = false,
) {
    val cellCount: Long = if (point != null) 1 else if (rootsOnly) roots.size.toLong() else 2L * roots.size + 1
    var nextCell: Long = 0
}

private suspend fun SequenceScope<PolynomialCellSearchResult?>.liftFrame(
    projection: PolynomialProjection,
    level: Int,
    coordinates: Map<Int, AlgebraicReal>,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
    fixed: Map<Int, BigFraction>,
): CadFrame {
    val variable = projection.variable(level)
    fixed[variable]?.let { return CadFrame(level, variable, emptyList(), algebraic.rational(it)) }
    projection.section(level)?.let {
        return CadFrame(level, variable, emptyList(), algebraic.evaluate(it, coordinates))
    }
    projection.rootSection(level)?.let {
        val specialized = algebraic.specialize(it.polynomial, variable, coordinates)
        // A lost leading degree violates this region's source nonzero premises.
        val roots = if (specialized.degree == it.degree) {
            awaitResult(algebraic.prepareRoots(specialized))
        } else emptyList()
        return CadFrame(level, variable, roots, rootsOnly = true)
    }
    return CadFrame(level, variable, distinctRoots(projection, level, variable, coordinates, algebraic, arithmetic))
}

// The ordered roots, without repeats, of the polynomials projected onto one level.
internal suspend fun <R : Any> SequenceScope<R?>.distinctRoots(
    projection: PolynomialProjection,
    level: Int,
    variable: Int,
    coordinates: Map<Int, AlgebraicReal>,
    algebraic: AlgebraicArithmetic,
    arithmetic: PolynomialArithmetic,
): List<AlgebraicReal> {
    val roots = mutableListOf<AlgebraicReal>()
    for (polynomial in projection.polynomials(level)) {
        arithmetic.step()
        val specialized = algebraic.specialize(polynomial, variable, coordinates)
        if (!specialized.isZero) roots.addAll(awaitResult(algebraic.prepareRoots(specialized)))
    }
    return sortedDistinct(roots, algebraic, arithmetic)
}

internal fun sortedDistinct(
    roots: MutableList<AlgebraicReal>,
    algebraic: AlgebraicArithmetic,
    arithmetic: PolynomialArithmetic,
): List<AlgebraicReal> {
    roots.sortWith(Comparator { left, right -> algebraic.compare(left, right) })
    val distinct = mutableListOf<AlgebraicReal>()
    for (root in roots) {
        arithmetic.step()
        if (distinct.isEmpty() || algebraic.compare(distinct.last(), root) != 0) distinct.add(root)
    }
    return distinct
}

internal fun regionFeasible(
    formula: PolynomialFormula,
    region: PolynomialBooleanRegion,
    coordinates: Map<Int, AlgebraicReal>,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
): Boolean {
    for ((index, required) in region.atoms) {
        arithmetic.step()
        val atom = formula.atoms[index]
        val variable = atom.polynomial.mainVariable
        if (variable != null && variable >= coordinates.size) continue
        if (atom.holds(algebraic.signAt(atom.polynomial, coordinates)) != required) return false
    }
    return true
}

// Lifting descends only through cells that rejected no atom. A coordinate can therefore change the verdict of
// just the atoms that mention its variable; every other atom keeps the verdict it had on the shorter prefix.
private class RegionAtoms(
    private val formula: PolynomialFormula,
    private val region: PolynomialBooleanRegion,
    projection: PolynomialProjection,
    private val arithmetic: PolynomialArithmetic,
    private val algebraic: AlgebraicArithmetic,
) {
    private val lastLevels = HashMap<Int, Int>()
    private val mentioning = List(projection.variableCount) {
        arithmetic.step()
        ArrayList<Int>()
    }

    init {
        for (index in region.atoms.keys) {
            var last = -1
            for (variable in formula.atoms[index].polynomial.variables) {
                arithmetic.step()
                val level = projection.level(variable)
                mentioning[level].add(index)
                last = maxOf(last, level)
            }
            lastLevels[index] = last
        }
    }

    fun rejectedAtRoot(): Int? = region.atoms.keys.firstOrNull { rejects(it, -1, emptyMap()) }

    fun rejectedAt(level: Int, coordinates: Map<Int, AlgebraicReal>): Int? =
        mentioning[level].firstOrNull { rejects(it, level, coordinates) }

    private fun rejects(index: Int, level: Int, coordinates: Map<Int, AlgebraicReal>): Boolean {
        arithmetic.step()
        val atom = formula.atoms[index]
        val required = region.atoms.getValue(index)
        if (lastLevels.getValue(index) <= level) {
            return atom.holds(algebraic.signAt(atom.polynomial, coordinates)) != required
        }
        val signs = try {
            partialRegionSigns(atom.polynomial, coordinates, arithmetic, algebraic)
        } catch (_: PolynomialResourceLimit) {
            ALL_SIGNS
        }
        val allowed = relationSigns(atom.relation)
        return signs and (if (required) allowed else ALL_SIGNS xor allowed) == 0
    }
}

private fun partialRegionSigns(
    polynomial: Polynomial,
    coordinates: Map<Int, AlgebraicReal>,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
): Int {
    val constantTerms = ArrayList<PolynomialTerm>()
    var positiveTerms = false
    var negativeTerms = false
    for (term in polynomial.terms) {
        arithmetic.step()
        val monomial = term.monomial
        var pending = false
        var odd = false
        for (variable in monomial.variables) {
            arithmetic.step()
            if (coordinates[variable] == null) {
                pending = true
                if (monomial.exponent(variable) and 1 != 0) odd = true
            }
        }
        if (!pending) {
            constantTerms.add(term)
            continue
        }
        var sign = term.coefficient.signum()
        for (variable in monomial.variables) {
            arithmetic.step()
            val coordinate = coordinates[variable] ?: continue
            val coordSign = algebraic.sign(coordinate)
            if (coordSign == 0) {
                sign = 0
                break
            }
            if (monomial.exponent(variable) and 1 != 0 && coordSign < 0) sign = -sign
        }
        if (sign == 0) continue
        if (odd) return ALL_SIGNS
        if (sign > 0) positiveTerms = true else negativeTerms = true
    }
    val constantSign = if (constantTerms.isEmpty()) 0 else algebraic.signAt(Polynomial.of(constantTerms), coordinates)
    return evenCompletionSigns(constantSign, positiveTerms, negativeTerms)
}

private fun evenCompletionSigns(constant: Int, positiveTerms: Boolean, negativeTerms: Boolean): Int = when {
    !positiveTerms && !negativeTerms -> when {
        constant < 0 -> NEGATIVE_SIGN
        constant > 0 -> POSITIVE_SIGN
        else -> ZERO_SIGN
    }
    !negativeTerms && constant >= 0 -> if (constant > 0) POSITIVE_SIGN else ZERO_SIGN or POSITIVE_SIGN
    !positiveTerms && constant <= 0 -> if (constant < 0) NEGATIVE_SIGN else ZERO_SIGN or NEGATIVE_SIGN
    else -> ALL_SIGNS
}

private fun checkedRegionBooleans(
    formula: PolynomialFormula,
    region: PolynomialBooleanRegion,
    boolCount: Int,
    atoms: IntArray,
    arithmetic: PolynomialArithmetic,
): BooleanArray {
    val bools = BooleanArray(boolCount) {
        arithmetic.step()
        region.bools[it] ?: false
    }
    val values = IntArray(boolCount) {
        arithmetic.step()
        if (bools[it]) PolynomialFormula.TRUE else PolynomialFormula.FALSE
    }
    check(formula.truth(values, atoms, arithmetic) == PolynomialFormula.TRUE)
    return bools
}

internal fun checkSample(
    formula: PolynomialFormula,
    coordinates: Map<Int, AlgebraicReal>,
    boolCount: Int,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
    rejected: ((AlgebraicArithmetic.PointEvaluation, IntArray) -> Unit)? = null,
    reusePowers: Boolean = false,
): QfNraAssignment? {
    val evaluation = if (reusePowers) algebraic.pointEvaluation(coordinates) else null
    val signs = if (rejected == null) null else signStore(formula, arithmetic)
    val bools = checkedBooleans(formula, boolCount, signs, arithmetic) {
        evaluation?.signAt(it) ?: algebraic.signAt(it, coordinates)
    } ?: run {
        if (signs != null) {
            arithmetic.step()
            rejected?.invoke(requireNotNull(evaluation), signs)
        }
        return null
    }
    arithmetic.step()
    return QfNraAssignment(bools, List(evaluation?.coordinateCount ?: coordinates.size) {
        arithmetic.step()
        evaluation?.coordinate(it) ?: coordinates.getValue(it)
    })
}

internal fun prepareSampleCheck(
    formula: PolynomialFormula,
    coordinates: Map<Int, AlgebraicReal>,
    boolCount: Int,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
    region: PolynomialBooleanRegion? = null,
): Iterator<PolynomialSampleCheck?> = arithmetic.execution.iterator(sequence {
    val atoms = IntArray(formula.atoms.size)
    for (index in atoms.indices) {
        arithmetic.step()
        val atom = formula.atoms[index]
        val sign = algebraic.signAt(atom.polynomial, coordinates)
        atoms[index] = if (atom.holds(sign)) PolynomialFormula.TRUE else PolynomialFormula.FALSE
        if ((index + 1) % 64 == 0) yield(null)
    }
    val bools = if (region == null) checkedBooleans(formula, boolCount, atoms, arithmetic) else {
        checkedRegionBooleans(formula, region, boolCount, atoms, arithmetic)
    }
    if (bools == null) yield(PolynomialSampleCheck(null)) else {
        arithmetic.step()
        val values = List(coordinates.size) {
            arithmetic.step()
            coordinates.getValue(it)
        }
        yield(PolynomialSampleCheck(QfNraAssignment(bools, values)))
    }
}.iterator())

internal fun checkLineSample(
    formula: PolynomialFormula,
    point: AffineLineEvaluation.Point,
    boolCount: Int,
    arithmetic: PolynomialArithmetic,
    algebraic: AlgebraicArithmetic,
    rejected: ((AlgebraicArithmetic.PointEvaluation, IntArray) -> Unit)? = null,
): QfNraAssignment? {
    val signs = if (rejected == null) null else signStore(formula, arithmetic)
    val bools = checkedBooleans(formula, boolCount, signs, arithmetic, point::sign) ?: run {
        if (signs != null) {
            val coordinates = (0 until point.coordinateCount).associateWith { id ->
                arithmetic.step()
                point.coordinate(id)
            }
            val captured = algebraic.pointEvaluation(coordinates)
            arithmetic.step()
            rejected?.invoke(captured, signs)
        }
        return null
    }
    arithmetic.step()
    return QfNraAssignment(bools, List(point.coordinateCount) { id ->
        arithmetic.step()
        point.coordinate(id)
    })
}

private fun signStore(formula: PolynomialFormula, arithmetic: PolynomialArithmetic): IntArray {
    repeat(formula.atoms.size + 1) { arithmetic.step() }
    return IntArray(formula.atoms.size)
}

// Completes the Booleans under the sign of every atom, which it also writes to [signs].
private inline fun checkedBooleans(
    formula: PolynomialFormula,
    boolCount: Int,
    signs: IntArray?,
    arithmetic: PolynomialArithmetic,
    signOf: (Polynomial) -> Int,
): BooleanArray? {
    val atomValues = IntArray(formula.atoms.size) { index ->
        arithmetic.step()
        val atom = formula.atoms[index]
        val sign = signOf(atom.polynomial)
        if (signs != null) {
            arithmetic.step()
            signs[index] = sign
        }
        if (atom.holds(sign)) PolynomialFormula.TRUE else PolynomialFormula.FALSE
    }
    return checkedBooleans(formula, boolCount, atomValues, arithmetic)
}

private fun checkedBooleans(
    formula: PolynomialFormula,
    boolCount: Int,
    atomValues: IntArray,
    arithmetic: PolynomialArithmetic,
): BooleanArray? {
    val bools = formula.completeBooleans(boolCount, atomValues, arithmetic) ?: return null
    val complete = IntArray(bools.size) {
        arithmetic.step()
        if (bools[it]) PolynomialFormula.TRUE else PolynomialFormula.FALSE
    }
    check(formula.truth(complete, atomValues, arithmetic) == PolynomialFormula.TRUE)
    return bools
}
