package com.eignex.klause.solver.witness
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
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.allColumns
import com.eignex.klause.ir.allOperands
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.solver.validation.RECESSION_POLL_BATCH
import com.eignex.klause.solver.validation.extensionsPermitRecession
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.INTEGRAL_DOUBLE_LIMIT
import com.eignex.klause.util.MIN_NORMAL
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.isPowerOfTwo
import com.eignex.klause.util.numeric.outwardInterval
import com.eignex.klause.util.numeric.outwardProduct
import com.eignex.klause.util.numeric.tightSum
import com.eignex.klause.util.toDoubleExactOrNull
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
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
            val numeric = DoubleArray(direction.size) { direction[it].toDoubleExactOrNull() ?: return false }
            return checkNumericalQuadraticSourceRecession(base, quadratic, numeric, stop)
        }
        return direction.size == quadratic.originalColumnCount &&
            checkTrajectory(base, quadratic, ExactTrajectoryLane(base, stop)) { direction[it] }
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
        if (!permitsRay(function, values, direction, tolerance, stop)) return false
    }
    val improvement = slope(objective.termValues, direction, poll)?.value?.signum() ?: return false
    val improves = if (objective.sense == ObjectiveSense.MAXIMIZE) improvement > 0 else improvement < 0
    return improves && !stop()
}

// The ray through the original columns of a lifted quadratic source in directed-rounding binary64 intervals. Declines
// on overflow or ambiguity.
internal fun checkNumericalQuadraticSourceRecession(
    base: LinearSourceWitness,
    quadratic: QuadraticSourceProblem,
    direction: DoubleArray,
    stop: ExecutionControl,
): Boolean = direction.size == quadratic.originalColumnCount &&
    checkTrajectory(base, quadratic, IntervalTrajectoryLane(base, stop)) { index ->
        val step = direction[index]
        if (step.isFinite()) FloatInterval(step, step) else null
    }

// The numbers of a trajectory. An operation that answers null cannot represent its result or was stopped.
private abstract class TrajectoryLane<T : Any>(protected val base: LinearSourceWitness, val stop: ExecutionControl) {
    val poll = Poll(stop)

    abstract val zero: T
    abstract fun of(value: BigFraction): T?
    abstract fun plus(a: T, b: T): T?
    abstract fun times(a: T, b: T): T?
    abstract fun isInteger(value: T): Boolean

    // The signs of the least and the greatest number `value` may stand for.
    abstract fun lowSign(value: T): Int
    abstract fun highSign(value: T): Int

    abstract fun isIndicated(value: T, whenOne: Boolean): Boolean
    abstract fun slopeOf(terms: List<LinearSourceTerm>, direction: List<T>): T?

    // The product of two columns that do not move, and the value of a reciprocal column whose argument does not.
    abstract fun fixedProduct(a: T, b: T): T?
    abstract fun reciprocal(result: Int, argument: T?): T?

    // Whether the parts of the source that are not linear rows stay satisfied.
    abstract fun nonlinearPartsPermitRay(
        source: QuadraticSourceProblem, c0: List<T?>, c1: List<T>, c2: List<T>, stationary: (Int) -> Boolean,
    ): Boolean
}

private class IntervalTrajectoryLane(
    base: LinearSourceWitness,
    stop: ExecutionControl,
) : TrajectoryLane<FloatInterval>(base, stop) {
    override val zero: FloatInterval get() = ZERO_INTERVAL
    override fun of(value: BigFraction): FloatInterval? = value.outwardInterval()
    override fun plus(a: FloatInterval, b: FloatInterval): FloatInterval? = a.tightSum(b)
    override fun times(a: FloatInterval, b: FloatInterval): FloatInterval? = a.intervalMul(b)
    override fun isInteger(value: FloatInterval): Boolean = value.isExactIntegerSingleton()
    override fun lowSign(value: FloatInterval): Int = signOf(value.lo)
    override fun highSign(value: FloatInterval): Int = signOf(value.hi)
    override fun isIndicated(value: FloatInterval, whenOne: Boolean): Boolean =
        value.isSingleton && value.lo == if (whenOne) 1.0 else 0.0

    override fun slopeOf(terms: List<LinearSourceTerm>, direction: List<FloatInterval>): FloatInterval? =
        intervalSlope(terms, direction, poll)

    override fun fixedProduct(a: FloatInterval, b: FloatInterval): FloatInterval? = a.outwardProduct(b)
    override fun reciprocal(result: Int, argument: FloatInterval?): FloatInterval? =
        base.evaluatedCoordinate(result)?.outwardInterval()

    override fun nonlinearPartsPermitRay(
        source: QuadraticSourceProblem,
        c0: List<FloatInterval?>,
        c1: List<FloatInterval>,
        c2: List<FloatInterval>,
        stationary: (Int) -> Boolean,
    ): Boolean = source.linearized.extensions.all { !poll() && it.allColumns(stationary) } &&
        source.functions.all { !poll() && it.allColumns(stationary) } &&
        source.functionResults.all { !poll() && stationary(it.result) && stationary(it.expected) }

    private fun signOf(value: Double): Int = if (value < 0.0) -1 else if (value > 0.0) 1 else 0
}

private class ExactTrajectoryLane(
    base: LinearSourceWitness,
    stop: ExecutionControl,
) : TrajectoryLane<BigFraction>(base, stop) {
    override val zero: BigFraction get() = BigFraction.ZERO
    override fun of(value: BigFraction): BigFraction = value
    override fun plus(a: BigFraction, b: BigFraction): BigFraction = a + b
    override fun isInteger(value: BigFraction): Boolean = value.isInteger
    override fun lowSign(value: BigFraction): Int = value.signum()
    override fun highSign(value: BigFraction): Int = value.signum()
    override fun isIndicated(value: BigFraction, whenOne: Boolean): Boolean =
        value == if (whenOne) BigFraction.ONE else BigFraction.ZERO

    override fun times(a: BigFraction, b: BigFraction): BigFraction? {
        if (a.isZero || b.isZero) return BigFraction.ZERO
        val words = maxOf(1L, (a.maxBitLength().toLong() + b.maxBitLength().toLong() + 63L) / 64L)
        if (stop.stoppedAfter(words)) return null
        return a * b
    }

    override fun slopeOf(terms: List<LinearSourceTerm>, direction: List<BigFraction>): BigFraction? =
        slope(terms, direction, poll)?.value

    override fun fixedProduct(a: BigFraction, b: BigFraction): BigFraction? = times(a, b)
    override fun reciprocal(result: Int, argument: BigFraction?): BigFraction? =
        argument?.takeIf { !it.isZero }?.reciprocal()

    @Suppress("ReturnCount")
    override fun nonlinearPartsPermitRay(
        source: QuadraticSourceProblem,
        c0: List<BigFraction?>,
        c1: List<BigFraction>,
        c2: List<BigFraction>,
        stationary: (Int) -> Boolean,
    ): Boolean {
        val linearized = source.linearized
        if (linearized.extensions.isNotEmpty() || source.functions.isNotEmpty()) {
            if (!c2.all { it.isZero }) return false
            val values = c0.mapIndexed { column, value -> base.evaluatedCoordinate(column) ?: value ?: return false }
            if (linearized.extensions.isNotEmpty() && !linearized.extensionsPermitRecession(values, c1, stop)) {
                return false
            }
            val tolerance = linearized.semantics.effective.feasibilityTolerance
            if (!source.functions.all { permitsRay(it, values, c1, tolerance, stop) }) return false
        }
        return source.functionResults.all { stationary(it.result) && stationary(it.expected) }
    }
}

// Follows v_j(t) = c0[j] + c1[j] * t + c2[j] * t^2 for t >= 0 through the definitions of a lifted quadratic source,
// from `direction` over its original columns. Every original and lifted bound and every enforced row stays
// monotonically non-worsening while the objective tends to -Infinity (MINIMIZE) or +Infinity (MAXIMIZE). A null c0 is
// unknown.
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
private fun <T : Any> checkTrajectory(
    base: LinearSourceWitness,
    quadratic: QuadraticSourceProblem,
    lane: TrajectoryLane<T>,
    direction: (Int) -> T?,
): Boolean {
    val source = quadratic.linearized
    val objective = source.objective ?: return false
    val origCount = quadratic.originalColumnCount
    val totalCount = source.variableValues.size
    val baseValues = base.values
    if (baseValues.size < origCount || lane.stop()) return false
    val poll = lane.poll

    val c0 = MutableList<T?>(totalCount) { null }
    val c1 = MutableList(totalCount) { lane.zero }
    val c2 = MutableList(totalCount) { lane.zero }

    for (index in 0 until origCount) {
        if (poll()) return false
        val variable = source.variableValues[index]
        val step = direction(index) ?: return false
        val sign = lane.lowSign(step)
        val blocking = if (sign < 0) variable.lower else variable.upper
        if (sign != 0 && (blocking != null || index in source.binaryColumns ||
                (variable.integer && !lane.isInteger(step)))
        ) {
            return false
        }
        c0[index] = lane.of(baseValues[index])
        c1[index] = step
    }

    fun moves(value: T): Boolean = value != lane.zero
    fun stationary(col: Int): Boolean = col >= totalCount || (!moves(c1[col]) && !moves(c2[col]))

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
                val u0 = c0[u]
                val v0 = c0[v]
                if (!uMoves && !vMoves) {
                    if (u0 != null && v0 != null) c0[r] = lane.fixedProduct(u0, v0)
                } else {
                    if (u0 == null || v0 == null) return false
                    if ((moves(c2[u]) && vMoves) || (moves(c2[v]) && uMoves)) return false
                    val p0 = lane.times(u0, v0) ?: return false
                    val p1a = lane.times(u0, c1[v]) ?: return false
                    val p1b = lane.times(c1[u], v0) ?: return false
                    val p2a = lane.times(u0, c2[v]) ?: return false
                    val p2b = lane.times(c1[u], c1[v]) ?: return false
                    val p2c = lane.times(c2[u], v0) ?: return false
                    c0[r] = p0
                    c1[r] = lane.plus(p1a, p1b) ?: return false
                    c2[r] = lane.plus(lane.plus(p2a, p2b) ?: return false, p2c) ?: return false
                }
            }
            is QuadraticSourceDefinition.Affine -> {
                var s0 = lane.of(definition.constant.fraction())
                var s1 = lane.zero
                var s2 = lane.zero
                for (term in definition.terms) {
                    if (poll()) return false
                    val coeff = lane.of(term.coefficient.fraction()) ?: return false
                    val col = term.column
                    val t0 = c0[col]?.let { lane.times(coeff, it) }
                    s0 = if (s0 != null && t0 != null) lane.plus(s0, t0) else null
                    if (moves(c1[col])) {
                        val t1 = lane.times(coeff, c1[col]) ?: return false
                        s1 = lane.plus(s1, t1) ?: return false
                    }
                    if (moves(c2[col])) {
                        val t2 = lane.times(coeff, c2[col]) ?: return false
                        s2 = lane.plus(s2, t2) ?: return false
                    }
                }
                c0[r] = s0
                c1[r] = s1
                c2[r] = s2
            }
            is QuadraticSourceDefinition.Reciprocal -> {
                if (!stationary(definition.argument)) return false
                c0[r] = lane.reciprocal(r, c0[definition.argument])
            }
            else -> if (!definition.allOperands(::stationary)) return false
        }
    }

    for (index in origCount until totalCount) {
        if (poll()) return false
        if (stationary(index)) continue
        val variable = source.variableValues[index]
        if (index in source.binaryColumns) return false
        if (variable.integer && (!lane.isInteger(c1[index]) || !lane.isInteger(c2[index]))) return false
        if (variable.lower != null && (lane.lowSign(c2[index]) < 0 || lane.lowSign(c1[index]) < 0)) return false
        if (variable.upper != null && (lane.highSign(c2[index]) > 0 || lane.highSign(c1[index]) > 0)) return false
    }

    for (row in source.rowValues) {
        if (poll()) return false
        val guard = row.indicator
        if (guard != null) {
            if (!stationary(guard.column)) return false
            val required = if (guard.whenOne) BigFraction.ONE else BigFraction.ZERO
            val evaluated = base.evaluatedCoordinate(guard.column)
            val enforced = if (evaluated != null) evaluated == required else {
                lane.isIndicated(c0[guard.column] ?: return false, guard.whenOne)
            }
            if (!enforced) continue
        }
        val slope1 = lane.slopeOf(row.termValues, c1) ?: return false
        val slope2 = lane.slopeOf(row.termValues, c2) ?: return false
        if (row.lower != null && (lane.lowSign(slope2) < 0 || lane.lowSign(slope1) < 0)) return false
        if (row.upper != null && (lane.highSign(slope2) > 0 || lane.highSign(slope1) > 0)) return false
    }
    if (!lane.nonlinearPartsPermitRay(quadratic, c0, c1, c2, ::stationary)) return false

    val obj1 = lane.slopeOf(objective.termValues, c1) ?: return false
    val obj2 = lane.slopeOf(objective.termValues, c2) ?: return false
    val leading = if (moves(obj2)) obj2 else obj1
    val improves = if (objective.sense == ObjectiveSense.MAXIMIZE) lane.lowSign(leading) > 0
    else lane.highSign(leading) < 0
    return improves && !lane.stop()
}

private fun permitsRay(
    function: SourceNumericalFunction,
    values: List<BigFraction>,
    direction: List<BigFraction>,
    tolerance: SourceTolerance?,
    stop: ExecutionControl,
): Boolean = when (function) {
    is SourceEuclideanNorm -> function.permitsRecession(direction, tolerance, stop)
    is SourcePolynomialFunction -> function.permitsRecession(values, direction, tolerance, stop)
    is SourceRationalPower -> function.permitsRecession(values, direction, tolerance, stop)
    is SourceExponentialFunction ->
        direction[function.result].isZero && (function.base == BigFraction.ONE || direction[function.input].isZero)
    is SourceLogarithmFunction, is SourceLogisticFunction, is SourceCircularFunction ->
        direction[function.input].isZero && direction[function.result].isZero
}

private fun intervalSlope(
    terms: List<LinearSourceTerm>,
    direction: List<FloatInterval>,
    poll: Poll,
): FloatInterval? {
    var sum = ZERO_INTERVAL
    for (term in terms) {
        if (poll()) return null
        val step = direction[term.column]
        if (step == ZERO_INTERVAL) continue
        val coeff = term.coefficient.fraction().outwardInterval() ?: return null
        val rate = coeff.intervalMul(step) ?: return null
        sum = sum.tightSum(rate) ?: return null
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
    if (isSingleton && other.isSingleton && (lo.isPowerOfTwo() || other.lo.isPowerOfTwo())) {
        val prod = lo * other.lo
        if (prod.isFinite() && abs(prod) >= MIN_NORMAL) return FloatInterval(prod, prod)
    }
    return outwardProduct(other)
}

private fun Double.isExactBinary64Integer(): Boolean =
    isFinite() && abs(this) < INTEGRAL_DOUBLE_LIMIT && this == truncate(this)

private fun FloatInterval.isExactIntegerSingleton(): Boolean = isSingleton && lo.isExactBinary64Integer()

private val ZERO_INTERVAL = FloatInterval(0.0, 0.0)
private val ONE_INTERVAL = FloatInterval(1.0, 1.0)
private val MINUS_ONE_INTERVAL = FloatInterval(-1.0, -1.0)

// A row's slope along a ray, with the magnitudes and count of the products it sums.
private class Slope(val value: BigFraction, val magnitude: BigFraction, val terms: Int) {
    fun roundedSign(): Int {
        val rounding = magnitude * (BigFraction.ofDouble((terms + 4) * UNIT_ROUNDOFF) ?: return value.signum())
        return if (value.abs() <= rounding) 0 else value.signum()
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
        magnitude += rate.abs()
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
