package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AffineLineEvaluation
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.awaitResult

internal class PolynomialSampleCheck(val assignment: QfNraAssignment?)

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
