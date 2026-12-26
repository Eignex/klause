package com.eignex.klause.solver.validation

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.ir.SourceEuclideanNorm
import com.eignex.klause.ir.SourceExponentialFunction
import com.eignex.klause.ir.SourceLogarithmFunction
import com.eignex.klause.ir.SourceLogisticFunction
import com.eignex.klause.ir.SourceNumericalFunction
import com.eignex.klause.ir.SourcePolynomialFunction
import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.INTEGRAL_DOUBLE_LIMIT
import com.eignex.klause.util.MIN_NORMAL
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.finiteFloatInterval
import com.eignex.klause.util.outwardInterval
import com.eignex.klause.util.outwardProduct
import com.eignex.klause.util.outwardSum
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.truncate

// Whether `direction`, in declaration order, is a ray of the original source through the accepted `base` along
// which the original objective strictly improves. Every coefficient is read exactly. A moved column has no bound on
// the side it moves to, and every row whose indicator guard holds at `base`, and every unguarded row, keeps its
// slope on its bounded sides, whether or not the row is tight at `base`. So no residual of `base` grows while every
// moved term's magnitude eventually does: the ray's tail stays accepted under the same tolerance. An integer column
// moves only by a whole step, so every whole multiple of the ray keeps the base's integrality. Indicator guards stay
// fixed, so the set of enforced rows holds along the ray. `withinRounding` reads a row slope within the rounding of
// its binary64 sum as level: tolerance semantics take the engine's reading of its rows, and a ray the engine computed
// in binary64 levels a decimal row only to that rounding.
@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
internal fun checkLinearSourceRecession(
    base: LinearSourceWitness,
    direction: List<BigFraction>,
    stop: ExecutionControl,
    withinRounding: Boolean = false,
): Boolean {
    val quadratic = base.quadraticSource
    if (quadratic != null && quadratic.linearized.variableValues.size > quadratic.originalColumnCount) {
        if (withinRounding) {
            if (direction.size != quadratic.originalColumnCount) return false
            val numeric = DoubleArray(direction.size) { index ->
                val value = direction[index].toDouble()
                if (!value.isFinite() || BigFraction.ofDouble(value) != direction[index]) return false
                value
            }
            return checkNumericalQuadraticSourceRecession(base, quadratic, numeric, stop)
        }
        return checkQuadraticSourceRecession(base, quadratic, direction, stop, withinRounding = false)
    }
    val source = quadratic?.takeIf { it.hasAffineForm }?.linearized ?: base.source
    val objective = source.objective ?: return false
    if (direction.size != source.variableValues.size || stop()) return false
    val poll = Poll(stop)
    for ((index, variable) in source.variableValues.withIndex()) {
        if (poll()) return false
        val step = direction[index]
        val sign = step.signum()
        val blocking = if (sign < 0) variable.lower else variable.upper
        if (sign != 0 && (blocking != null || (variable.integer && !step.isInteger))) return false
    }
    val values = base.values
    for (row in source.rowValues) {
        if (poll()) return false
        val guard = row.indicator
        if (guard != null && !direction[guard.column].isZero) return false
        if (!row.enforcedAt(values)) continue
        val slope = slope(row.termValues, direction, poll) ?: return false
        val sign = if (withinRounding) slope.roundedSign() else slope.value.signum()
        if ((row.lower != null && sign < 0) || (row.upper != null && sign > 0)) return false
    }
    if (!source.extensionsPermitRecession(values, direction, stop)) return false
    val tolerance = source.semantics.effective.feasibilityTolerance
    for (function in quadratic?.functions.orEmpty()) {
        val permits = when (function) {
            is SourceEuclideanNorm -> function.permitsRecession(direction, tolerance, stop)
            is SourcePolynomialFunction -> function.permitsRecession(values, direction, tolerance, stop)
            is SourceRationalPower -> function.permitsRecession(values, direction, tolerance, stop)
            is SourceExponentialFunction ->
                direction[function.result].isZero &&
                    (function.base == BigFraction.ONE || direction[function.input].isZero)
            is SourceLogarithmFunction, is SourceLogisticFunction, is SourceCircularFunction ->
                direction[function.input].isZero && direction[function.result].isZero
        }
        if (!permits) return false
    }
    val improvement = slope(objective.termValues, direction, poll)?.value?.signum() ?: return false
    val improves = if (objective.sense == ObjectiveSense.MAXIMIZE) improvement > 0 else improvement < 0
    return improves && !stop()
}

// Pure-numerical degree-2 trajectory verifier v_j(t) = c0[j] + c1[j] * t + c2[j] * t^2 (t >= 0) using
// directed-rounding binary64 intervals. Confirms that every original/lifted bound and enforced row stays
// monotonically non-worsening while the objective enclosure strictly improves; declines on overflow or ambiguity.
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
internal fun checkNumericalQuadraticSourceRecession(
    base: LinearSourceWitness,
    quadratic: QuadraticSourceProblem,
    direction: DoubleArray,
    stop: ExecutionControl,
): Boolean {
    val source = quadratic.linearized
    val objective = source.objective ?: return false
    val origCount = quadratic.originalColumnCount
    val totalCount = source.variableValues.size
    val baseValues = base.values
    if (direction.size != origCount || baseValues.size < origCount || stop()) return false
    val poll = Poll(stop)

    val c0 = arrayOfNulls<FloatInterval>(totalCount)
    val c1 = Array(totalCount) { ZERO_INTERVAL }
    val c2 = Array(totalCount) { ZERO_INTERVAL }

    for (index in 0 until origCount) {
        if (poll()) return false
        val variable = source.variableValues[index]
        val step = direction[index]
        if (!step.isFinite()) return false
        val blocking = if (step < 0.0) variable.lower else variable.upper
        if (step != 0.0 && (blocking != null || index in source.binaryColumns ||
                (variable.integer && !step.isExactBinary64Integer()))
        ) {
            return false
        }
        c0[index] = baseValues[index].outwardInterval()
        c1[index] = FloatInterval(step, step)
    }

    fun stationary(col: Int): Boolean =
        col >= totalCount || (c1[col] == ZERO_INTERVAL && c2[col] == ZERO_INTERVAL)

    for (definition in quadratic.definitions) {
        if (poll()) return false
        val r = definition.result
        if (r >= totalCount) break
        when (definition) {
            is QuadraticSourceDefinition.Product -> {
                val u = definition.left
                val v = definition.right
                val uMoves = !stationary(u)
                val vMoves = !stationary(v)
                if (!uMoves && !vMoves) {
                    val u0 = c0[u]
                    val v0 = c0[v]
                    if (u0 != null && v0 != null) c0[r] = u0.outwardProduct(v0)
                } else {
                    val u0 = c0[u] ?: return false
                    val v0 = c0[v] ?: return false
                    if ((c2[u] != ZERO_INTERVAL && vMoves) || (c2[v] != ZERO_INTERVAL && uMoves)) return false
                    val p0 = u0.intervalMul(v0) ?: return false
                    val p1a = u0.intervalMul(c1[v]) ?: return false
                    val p1b = c1[u].intervalMul(v0) ?: return false
                    val p2a = u0.intervalMul(c2[v]) ?: return false
                    val p2b = c1[u].intervalMul(c1[v]) ?: return false
                    val p2c = c2[u].intervalMul(v0) ?: return false
                    c0[r] = p0
                    c1[r] = p1a.intervalAdd(p1b) ?: return false
                    c2[r] = p2a.intervalAdd(p2b)?.intervalAdd(p2c) ?: return false
                }
            }
            is QuadraticSourceDefinition.Affine -> {
                var s0: FloatInterval? = definition.constant.fraction().outwardInterval()
                var s1 = ZERO_INTERVAL
                var s2 = ZERO_INTERVAL
                for (term in definition.terms) {
                    if (poll()) return false
                    val coeff = term.coefficient.fraction().outwardInterval() ?: return false
                    val col = term.column
                    val v0 = c0[col]
                    s0 = if (s0 != null && v0 != null) {
                        coeff.intervalMul(v0)?.let { s0.intervalAdd(it) }
                    } else null
                    if (c1[col] != ZERO_INTERVAL) {
                        val t1 = coeff.intervalMul(c1[col]) ?: return false
                        s1 = s1.intervalAdd(t1) ?: return false
                    }
                    if (c2[col] != ZERO_INTERVAL) {
                        val t2 = coeff.intervalMul(c2[col]) ?: return false
                        s2 = s2.intervalAdd(t2) ?: return false
                    }
                }
                c0[r] = s0
                c1[r] = s1
                c2[r] = s2
            }
            is QuadraticSourceDefinition.Reciprocal -> {
                if (!stationary(definition.argument)) return false
                c0[r] = base.evaluatedCoordinate(r)?.outwardInterval()
            }
            is QuadraticSourceDefinition.PrincipalRoot -> {
                if (!stationary(definition.radicand)) return false
            }
            is QuadraticSourceDefinition.Exponential -> {
                if (!stationary(definition.argument)) return false
            }
            is QuadraticSourceDefinition.Logarithm -> {
                if (!stationary(definition.argument)) return false
            }
            is QuadraticSourceDefinition.Circular -> {
                if (!stationary(definition.argument)) return false
            }
            is QuadraticSourceDefinition.Elementary -> {
                if (!stationary(definition.argument)) return false
            }
            is QuadraticSourceDefinition.Atan2 -> {
                if (!stationary(definition.ordinate) || !stationary(definition.abscissa)) return false
                definition.negativeZeroOrdinate?.let { if (!stationary(it)) return false }
                definition.negativeZeroAbscissa?.let { if (!stationary(it)) return false }
            }
            is QuadraticSourceDefinition.Selection -> {
                if (!stationary(definition.whenTrue) || !stationary(definition.whenFalse)) return false
                if (!logicalIsStationary(definition.condition, ::stationary)) return false
            }
            is QuadraticSourceDefinition.Extremum -> {
                if (definition.operands.any { !stationary(it) }) return false
            }
        }
    }

    for (index in origCount until totalCount) {
        if (poll()) return false
        if (stationary(index)) continue
        val variable = source.variableValues[index]
        if (index in source.binaryColumns) return false
        if (variable.integer && (!c1[index].isExactIntegerSingleton() || !c2[index].isExactIntegerSingleton())) {
            return false
        }
        if (variable.lower != null && (c2[index].lo < 0.0 || c1[index].lo < 0.0)) return false
        if (variable.upper != null && (c2[index].hi > 0.0 || c1[index].hi > 0.0)) return false
    }

    for (row in source.rowValues) {
        if (poll()) return false
        val guard = row.indicator
        if (guard != null) {
            if (!stationary(guard.column)) return false
            val required = if (guard.whenOne) BigFraction.ONE else BigFraction.ZERO
            val guardVal = base.evaluatedCoordinate(guard.column)
            if (guardVal != null) {
                if (guardVal != required) continue
            } else {
                val interval = c0[guard.column] ?: return false
                val target = if (guard.whenOne) 1.0 else 0.0
                if (!interval.isSingleton || interval.lo != target) continue
            }
        }
        val slope1 = intervalSlope(row.termValues, c1, poll) ?: return false
        val slope2 = intervalSlope(row.termValues, c2, poll) ?: return false
        if (row.lower != null && (slope2.lo < 0.0 || slope1.lo < 0.0)) return false
        if (row.upper != null && (slope2.hi > 0.0 || slope1.hi > 0.0)) return false
    }

    for (extension in source.extensions) {
        if (poll() || !extensionIsStationary(extension, ::stationary)) return false
    }
    for (function in quadratic.functions) {
        if (poll() || !functionIsStationary(function, ::stationary)) return false
    }
    for (fr in quadratic.functionResults) {
        if (poll() || !stationary(fr.result) || !stationary(fr.expected)) return false
    }

    val obj1 = intervalSlope(objective.termValues, c1, poll) ?: return false
    val obj2 = intervalSlope(objective.termValues, c2, poll) ?: return false
    val improves = if (objective.sense == ObjectiveSense.MAXIMIZE) {
        obj2.lo > 0.0 || (obj2 == ZERO_INTERVAL && obj1.lo > 0.0)
    } else {
        obj2.hi < 0.0 || (obj2 == ZERO_INTERVAL && obj1.hi < 0.0)
    }
    return improves && !stop()
}

// Exact polynomial trajectory v_j(t) = c0[j] + c1[j] * t + c2[j] * t^2 (t >= 0) for exact-mode lifted quadratic
// sources. Every original and lifted variable bound and every enforced row stays monotonically non-worsening for
// all t >= 0, while the objective tends to -Infinity (MINIMIZE) or +Infinity (MAXIMIZE).
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
private fun checkQuadraticSourceRecession(
    base: LinearSourceWitness,
    quadratic: QuadraticSourceProblem,
    direction: List<BigFraction>,
    stop: ExecutionControl,
    withinRounding: Boolean,
): Boolean {
    val source = quadratic.linearized
    val objective = source.objective ?: return false
    val origCount = quadratic.originalColumnCount
    val totalCount = source.variableValues.size
    val baseValues = base.values
    if (direction.size != origCount || baseValues.size < origCount || stop()) return false
    val poll = Poll(stop)

    val c0 = Array(totalCount) { BigFraction.ZERO }
    val c1 = Array(totalCount) { BigFraction.ZERO }
    val c2 = Array(totalCount) { BigFraction.ZERO }
    val exactValue = BooleanArray(totalCount)

    for (index in 0 until origCount) {
        if (poll()) return false
        val variable = source.variableValues[index]
        val step = direction[index]
        val sign = step.signum()
        val blocking = if (sign < 0) variable.lower else variable.upper
        if (sign != 0 && (blocking != null || (variable.integer && !step.isInteger) ||
                index in source.binaryColumns)
        ) {
            return false
        }
        c0[index] = baseValues[index]
        c1[index] = step
        exactValue[index] = true
    }

    fun stationary(col: Int): Boolean = col >= totalCount || (c1[col].isZero && c2[col].isZero)

    fun safeMul(a: BigFraction, b: BigFraction): BigFraction? {
        if (a.isZero || b.isZero) return BigFraction.ZERO
        val words = maxOf(1L, (a.maxBitLength().toLong() + b.maxBitLength().toLong() + 63L) / 64L)
        stop.charge(words)
        if (stop()) return null
        return a * b
    }

    for (definition in quadratic.definitions) {
        if (poll()) return false
        val r = definition.result
        if (r >= totalCount) break
        when (definition) {
            is QuadraticSourceDefinition.Product -> {
                val u = definition.left
                val v = definition.right
                val uMoves = !stationary(u)
                val vMoves = !stationary(v)
                if (!uMoves && !vMoves) {
                    if (exactValue[u] && exactValue[v]) {
                        val prod = safeMul(c0[u], c0[v])
                        if (prod != null) {
                            c0[r] = prod
                            exactValue[r] = true
                        }
                    }
                } else {
                    if (!exactValue[u] || !exactValue[v]) return false
                    if ((!c2[u].isZero && vMoves) || (!c2[v].isZero && uMoves)) return false
                    val p0 = safeMul(c0[u], c0[v]) ?: return false
                    val p1a = safeMul(c0[u], c1[v]) ?: return false
                    val p1b = safeMul(c1[u], c0[v]) ?: return false
                    val p2a = safeMul(c0[u], c2[v]) ?: return false
                    val p2b = safeMul(c1[u], c1[v]) ?: return false
                    val p2c = safeMul(c2[u], c0[v]) ?: return false
                    c0[r] = p0
                    c1[r] = p1a + p1b
                    c2[r] = p2a + p2b + p2c
                    exactValue[r] = true
                }
            }
            is QuadraticSourceDefinition.Affine -> {
                var s0 = definition.constant.fraction()
                var s1 = BigFraction.ZERO
                var s2 = BigFraction.ZERO
                var allExact = true
                for (term in definition.terms) {
                    if (poll()) return false
                    val coeff = term.coefficient.fraction()
                    val col = term.column
                    if (!exactValue[col]) {
                        allExact = false
                    } else {
                        val t0 = safeMul(coeff, c0[col])
                        if (t0 == null) allExact = false else s0 += t0
                    }
                    if (!c1[col].isZero) {
                        val t1 = safeMul(coeff, c1[col]) ?: return false
                        s1 += t1
                    }
                    if (!c2[col].isZero) {
                        val t2 = safeMul(coeff, c2[col]) ?: return false
                        s2 += t2
                    }
                }
                c0[r] = if (allExact) s0 else BigFraction.ZERO
                c1[r] = s1
                c2[r] = s2
                exactValue[r] = allExact
            }
            is QuadraticSourceDefinition.Reciprocal -> {
                val arg = definition.argument
                if (!stationary(arg)) return false
                if (exactValue[arg] && !c0[arg].isZero) {
                    c0[r] = c0[arg].reciprocal()
                    exactValue[r] = true
                }
            }
            is QuadraticSourceDefinition.PrincipalRoot -> {
                if (!stationary(definition.radicand)) return false
            }
            is QuadraticSourceDefinition.Exponential -> {
                if (!stationary(definition.argument)) return false
            }
            is QuadraticSourceDefinition.Logarithm -> {
                if (!stationary(definition.argument)) return false
            }
            is QuadraticSourceDefinition.Circular -> {
                if (!stationary(definition.argument)) return false
            }
            is QuadraticSourceDefinition.Elementary -> {
                if (!stationary(definition.argument)) return false
            }
            is QuadraticSourceDefinition.Atan2 -> {
                if (!stationary(definition.ordinate) || !stationary(definition.abscissa)) return false
                definition.negativeZeroOrdinate?.let { if (!stationary(it)) return false }
                definition.negativeZeroAbscissa?.let { if (!stationary(it)) return false }
            }
            is QuadraticSourceDefinition.Selection -> {
                if (!stationary(definition.whenTrue) || !stationary(definition.whenFalse)) return false
                if (!logicalIsStationary(definition.condition, ::stationary)) return false
            }
            is QuadraticSourceDefinition.Extremum -> {
                if (definition.operands.any { !stationary(it) }) return false
            }
        }
    }

    for (index in origCount until totalCount) {
        if (poll()) return false
        val variable = source.variableValues[index]
        val s1 = c1[index].signum()
        val s2 = c2[index].signum()
        if ((s1 != 0 || s2 != 0) &&
            (index in source.binaryColumns ||
                (variable.integer && (!c1[index].isInteger || !c2[index].isInteger)))
        ) {
            return false
        }
        if (variable.lower != null && (s2 < 0 || s1 < 0)) return false
        if (variable.upper != null && (s2 > 0 || s1 > 0)) return false
    }

    val linearDir = c1.asList()
    val quadDir = c2.asList()
    for (row in source.rowValues) {
        if (poll()) return false
        val guard = row.indicator
        if (guard != null) {
            if (!stationary(guard.column)) return false
            val guardVal = base.evaluatedCoordinate(guard.column)
                ?: if (exactValue[guard.column]) c0[guard.column] else return false
            val required = if (guard.whenOne) BigFraction.ONE else BigFraction.ZERO
            if (guardVal != required) continue
        }
        val slope1 = slope(row.termValues, linearDir, poll) ?: return false
        val slope2 = slope(row.termValues, quadDir, poll) ?: return false
        val sign1 = if (withinRounding) slope1.roundedSign() else slope1.value.signum()
        val sign2 = if (withinRounding) slope2.roundedSign() else slope2.value.signum()
        if (row.lower != null && (sign2 < 0 || sign1 < 0)) return false
        if (row.upper != null && (sign2 > 0 || sign1 > 0)) return false
    }

    val allLinear = c2.all { it.isZero }
    if (source.extensions.isNotEmpty() || quadratic.functions.isNotEmpty()) {
        if (!allLinear) return false
        val fullValues = ArrayList<BigFraction>(totalCount)
        for (col in 0 until totalCount) {
            val evaluated = base.evaluatedCoordinate(col)
                ?: if (exactValue[col]) c0[col] else return false
            fullValues.add(evaluated)
        }
        if (source.extensions.isNotEmpty() && !source.extensionsPermitRecession(fullValues, linearDir, stop)) {
            return false
        }
        val tolerance = source.semantics.effective.feasibilityTolerance
        for (function in quadratic.functions) {
            val permits = when (function) {
                is SourceEuclideanNorm -> function.permitsRecession(linearDir, tolerance, stop)
                is SourcePolynomialFunction -> function.permitsRecession(fullValues, linearDir, tolerance, stop)
                is SourceRationalPower -> function.permitsRecession(fullValues, linearDir, tolerance, stop)
                is SourceExponentialFunction ->
                    linearDir[function.result].isZero &&
                        (function.base == BigFraction.ONE || linearDir[function.input].isZero)
                is SourceLogarithmFunction, is SourceLogisticFunction, is SourceCircularFunction ->
                    linearDir[function.input].isZero && linearDir[function.result].isZero
            }
            if (!permits) return false
        }
    }
    for (fr in quadratic.functionResults) {
        if (!stationary(fr.result) || !stationary(fr.expected)) return false
    }

    val obj1 = slope(objective.termValues, linearDir, poll)?.value ?: return false
    val obj2 = slope(objective.termValues, quadDir, poll)?.value ?: return false
    val s2 = obj2.signum()
    val s1 = obj1.signum()
    val improves = if (objective.sense == ObjectiveSense.MAXIMIZE) {
        s2 > 0 || (s2 == 0 && s1 > 0)
    } else {
        s2 < 0 || (s2 == 0 && s1 < 0)
    }
    return improves && !stop()
}

private fun extensionIsStationary(extension: LinearSourceExtension, stationary: (Int) -> Boolean): Boolean =
    when (extension) {
        is LinearSourceExtension.OrderedSet -> extension.columns.all(stationary)
        is LinearSourceExtension.SemiRange -> stationary(extension.column)
        is LinearSourceExtension.Complementarity -> stationary(extension.column) && stationary(extension.body)
        is LinearSourceExtension.Logical -> logicalIsStationary(extension, stationary)
        is LinearSourceExtension.Extremum ->
            stationary(extension.result) && extension.operands.all { stationary(it.column) }
        is LinearSourceExtension.BooleanFold ->
            stationary(extension.result) && extension.operands.all(stationary)
        is LinearSourceExtension.AbsoluteSum ->
            stationary(extension.result) && extension.operands.all(stationary)
        is LinearSourceExtension.NonzeroCount ->
            stationary(extension.result) && extension.operands.all(stationary)
        is LinearSourceExtension.Piecewise ->
            stationary(extension.input) && stationary(extension.result)
    }

private fun functionIsStationary(function: SourceNumericalFunction, stationary: (Int) -> Boolean): Boolean =
    stationary(function.result) && stationary(function.expected) && when (function) {
        is SourceEuclideanNorm -> function.inputs.all(stationary)
        is SourcePolynomialFunction -> function.input?.let(stationary) != false
        is SourceRationalPower -> stationary(function.input)
        is SourceExponentialFunction -> stationary(function.input)
        is SourceLogarithmFunction -> stationary(function.input)
        is SourceLogisticFunction -> stationary(function.input)
        is SourceCircularFunction -> stationary(function.input)
    }

private fun logicalIsStationary(
    condition: LinearSourceExtension.Logical,
    stationary: (Int) -> Boolean,
): Boolean {
    for (node in condition.nodes) {
        when (node) {
            is LinearSourcePredicate.Comparison -> {
                if (node.difference.terms.any { !stationary(it.column) }) return false
            }
            is LinearSourcePredicate.Distinct -> {
                if (node.operands.any { affine -> affine.terms.any { !stationary(it.column) } }) return false
            }
            is LinearSourcePredicate.Fixed,
            is LinearSourcePredicate.Not,
            is LinearSourcePredicate.Junction,
            -> Unit
        }
    }
    return true
}

private fun intervalSlope(
    terms: List<LinearSourceTerm>,
    direction: Array<FloatInterval>,
    poll: Poll,
): FloatInterval? {
    var sum = ZERO_INTERVAL
    for (term in terms) {
        if (poll()) return null
        val step = direction[term.column]
        if (step == ZERO_INTERVAL) continue
        val coeff = term.coefficient.fraction().outwardInterval() ?: return null
        val rate = coeff.intervalMul(step) ?: return null
        sum = sum.intervalAdd(rate) ?: return null
    }
    return sum
}

// Preserves exact singletons on sign flips and normal power-of-two scaling so exact binary64 cancellation holds.
@Suppress("ReturnCount")
private fun FloatInterval.intervalMul(other: FloatInterval): FloatInterval? {
    if (this == ZERO_INTERVAL || other == ZERO_INTERVAL) return ZERO_INTERVAL
    if (this == ONE_INTERVAL) return other
    if (other == ONE_INTERVAL) return this
    if (this == MINUS_ONE_INTERVAL) return FloatInterval(-other.hi, -other.lo)
    if (other == MINUS_ONE_INTERVAL) return FloatInterval(-hi, -lo)
    if (isSingleton && other.isSingleton && (lo.isExactPowerOfTwo() || other.lo.isExactPowerOfTwo())) {
        val prod = lo * other.lo
        if (prod.isFinite() && abs(prod) >= MIN_NORMAL) return FloatInterval(prod, prod)
    }
    return outwardProduct(other)
}

private fun Double.isExactPowerOfTwo(): Boolean {
    val mag = abs(this)
    if (!mag.isFinite() || mag < MIN_NORMAL) return false
    return (mag.toRawBits() and MANTISSA_MASK) == 0L
}

// A representable singleton sum keeps its exact zero when opposite affine terms cancel.
private fun FloatInterval.intervalAdd(other: FloatInterval): FloatInterval? {
    if (!isSingleton || !other.isSingleton) return outwardSum(other)
    val sum = lo + other.lo
    if (!sum.isFinite()) return null
    val part = sum - lo
    val error = (lo - (sum - part)) + (other.lo - part)
    if (!error.isFinite()) return outwardSum(other)
    return finiteFloatInterval(if (error < 0.0) sum.nextDown() else sum, if (error > 0.0) sum.nextUp() else sum)
}

private fun Double.isExactBinary64Integer(): Boolean =
    isFinite() && abs(this) < INTEGRAL_DOUBLE_LIMIT && this == truncate(this)

private fun FloatInterval.isExactIntegerSingleton(): Boolean = isSingleton && lo.isExactBinary64Integer()

private val ZERO_INTERVAL = FloatInterval(0.0, 0.0)
private val ONE_INTERVAL = FloatInterval(1.0, 1.0)
private val MINUS_ONE_INTERVAL = FloatInterval(-1.0, -1.0)
private const val MANTISSA_MASK: Long = 0x000F_FFFF_FFFF_FFFFL

// A row's slope along a ray, with the magnitudes and count of the products it sums.
private class Slope(val value: BigFraction, val magnitude: BigFraction, val terms: Int) {
    fun roundedSign(): Int {
        val rounding = magnitude * (BigFraction.ofDouble((terms + 4) * UNIT_ROUNDOFF) ?: return value.signum())
        return if (value.magnitude() <= rounding) 0 else value.signum()
    }
}

// A row is enforced when it is unguarded or its indicator guard holds; tightness at the point does not matter.
internal fun LinearSourceRow.enforcedAt(values: List<BigFraction>): Boolean {
    val guard = indicator ?: return true
    return values[guard.column] == if (guard.whenOne) BigFraction.ONE else BigFraction.ZERO
}

private fun slope(terms: List<LinearSourceTerm>, direction: List<BigFraction>, poll: Poll): Slope? {
    var slope = BigFraction.ZERO
    var magnitude = BigFraction.ZERO
    var moving = 0
    for (term in terms) {
        if (poll()) return null
        val step = direction[term.column]
        if (step.isZero) continue
        val rate = term.coefficient.fraction() * step
        slope += rate
        magnitude += rate.magnitude()
        moving++
    }
    return Slope(slope, magnitude, moving)
}

private class Poll(private val stop: ExecutionControl) {
    private var visits = 0

    operator fun invoke(): Boolean {
        stop.charge(1L)
        return ++visits % RECESSION_POLL_BATCH == 0 && stop()
    }
}
