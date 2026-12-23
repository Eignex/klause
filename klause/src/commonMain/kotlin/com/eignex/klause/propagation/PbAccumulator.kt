package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

// Linear pseudo-Boolean accumulator representing `Σ c(v)·v ≥ rhs`. Runs in primitive 64-bit arrays while every
// coefficient and bound stays word-safe, promoting atomically to exact `BigInt` storage on overflow or wide input.
internal class PbAccumulator(initialVars: Int = 0) {
    private var compactCoef: LongArray = if (initialVars > 0) LongArray(initialVars) else LongArray(0)
    private var compactInActive: BooleanArray = if (initialVars > 0) BooleanArray(initialVars) else BooleanArray(0)
    private val compactActive = IntArrayList()
    private var compactRhs = 0L
    private var compactNegativeSum = 0L
    private var compactMaxAbs = 0L
    private var wideMode = false

    private val coefficients = LinkedHashMap<Int, BigInt>()
    private var rhs = BIG_ZERO
    private var negativeSum = BIG_ZERO
    private var maxAbsCoef = BIG_ZERO

    var budget: ArithmeticLearningBudget? = null
    var onCoefChanged: ((Int, BigInt, BigInt) -> Unit)? = null
    var onCompactCoefChanged: ((Int, Long, Long) -> Unit)? = null
    var onCleared: (() -> Unit)? = null

    val isWide: Boolean get() = wideMode

    private fun ensureCompactCapacity(variable: Int) {
        if (variable < compactCoef.size) return
        val next = maxOf(variable + 1, compactCoef.size * 2, 16)
        compactCoef = compactCoef.copyOf(next)
        compactInActive = compactInActive.copyOf(next)
    }

    private fun promoteToWide() {
        if (wideMode) return
        wideMode = true
        coefficients.clear()
        rhs = bigIntOf(compactRhs)
        negativeSum = BIG_ZERO
        maxAbsCoef = BIG_ZERO
        for (i in 0 until compactActive.size) {
            val v = compactActive[i]
            val c = compactCoef[v]
            compactCoef[v] = 0L
            compactInActive[v] = false
            if (c != 0L) {
                val bc = bigIntOf(c)
                coefficients[v] = bc
                if (c < 0L) negativeSum -= bc
                val absC = bc.abs()
                if (absC > maxAbsCoef) maxAbsCoef = absC
            }
        }
        compactActive.clear()
        compactRhs = 0L
        compactNegativeSum = 0L
        compactMaxAbs = 0L
    }

    fun forEachVar(action: (Int) -> Unit) {
        if (!wideMode) {
            for (i in 0 until compactActive.size) {
                budget?.spend()
                action(compactActive[i])
            }
            return
        }
        for (variable in coefficients.keys) {
            budget?.spend()
            action(variable)
        }
    }

    inline fun forEachCompactTerm(action: (Int, Long) -> Unit) {
        for (i in 0 until compactActive.size) {
            val v = compactActive[i]
            action(v, compactCoef[v])
        }
    }

    fun clear() {
        if (!wideMode) {
            for (i in 0 until compactActive.size) {
                val v = compactActive[i]
                compactCoef[v] = 0L
                compactInActive[v] = false
            }
            compactActive.clear()
            compactRhs = 0L
            compactNegativeSum = 0L
            compactMaxAbs = 0L
        } else {
            coefficients.clear()
            rhs = BIG_ZERO
            negativeSum = BIG_ZERO
            maxAbsCoef = BIG_ZERO
            wideMode = false
        }
        onCleared?.invoke()
    }

    fun isEmpty(): Boolean = if (!wideMode) compactActive.size == 0 else coefficients.isEmpty()

    fun hasSafeActivity(): Boolean = if (!wideMode) {
        val deg = addExactOrNull(compactRhs, compactNegativeSum)
        if (deg != null) deg > 0L else {
            promoteToWide()
            positiveDegree() > BIG_ZERO
        }
    } else positiveDegree() > BIG_ZERO

    private fun putWide(variable: Int, value: BigInt) {
        val old = coefficients[variable] ?: BIG_ZERO
        if (old == value) return
        if (old < BIG_ZERO) negativeSum += old
        if (value == BIG_ZERO) {
            coefficients.remove(variable)
        } else {
            if (old == BIG_ZERO) budget?.spend(bytes = 64)
            coefficients[variable] = value
            if (value < BIG_ZERO) negativeSum -= value
            val absVal = value.abs()
            if (absVal > maxAbsCoef) maxAbsCoef = absVal
        }
        onCoefChanged?.invoke(variable, old, value)
    }

    private fun putCompact(variable: Int, value: Long): Boolean {
        if (value == Long.MIN_VALUE) return false
        ensureCompactCapacity(variable)
        val old = compactCoef[variable]
        if (old == value) return true
        val negAfterRemove = if (old < 0L) compactNegativeSum + old else compactNegativeSum
        val negAfterAdd = if (value < 0L) subExactOrNull(negAfterRemove, value) ?: return false else negAfterRemove
        compactNegativeSum = negAfterAdd
        if (value != 0L && !compactInActive[variable]) {
            compactInActive[variable] = true
            compactActive.add(variable)
        }
        compactCoef[variable] = value
        if (value != 0L) {
            val absVal = if (value < 0L) -value else value
            if (absVal > compactMaxAbs) compactMaxAbs = absVal
        }
        onCompactCoefChanged?.invoke(variable, old, value)
        return true
    }

    private fun compactZeroes() {
        var write = 0
        for (i in 0 until compactActive.size) {
            val v = compactActive[i]
            if (compactCoef[v] != 0L) {
                compactActive[write++] = v
            } else {
                compactInActive[v] = false
            }
        }
        compactActive.truncateTo(write)
    }

    fun positiveDegree(): BigInt {
        if (!wideMode) {
            val deg = addExactOrNull(compactRhs, compactNegativeSum)
            if (deg != null) return bigIntOf(deg)
            promoteToWide()
        }
        return rhs + negativeSum
    }

    fun activeCount(): Int = if (!wideMode) compactActive.size else coefficients.size

    fun totalAbsWeightCompactOrNull(): Long? {
        if (wideMode) return null
        var total = 0L
        for (i in 0 until compactActive.size) {
            val c = compactCoef[compactActive[i]]
            if (c == 0L) continue
            if (c == Long.MIN_VALUE) return null
            val w = if (c < 0L) -c else c
            total = addExactOrNull(total, w) ?: return null
        }
        return total
    }

    fun totalAbsWeight(): BigInt {
        if (!wideMode) {
            totalAbsWeightCompactOrNull()?.let { return bigIntOf(it) }
            promoteToWide()
        }
        var total = BIG_ZERO
        for (c in coefficients.values) {
            val w = c.abs()
            budget?.scalar(total, w)
            total += w
        }
        return total
    }

    fun positiveDegreeCompactOrNull(): Long? = if (!wideMode) addExactOrNull(compactRhs, compactNegativeSum) else null

    fun conflicting(state: PropagationState): Boolean {
        if (!wideMode) {
            var available = 0L
            for (i in 0 until compactActive.size) {
                budget?.spend()
                val v = compactActive[i]
                val c = compactCoef[v]
                val truth = state.boolValues[v]
                if (truth == true || (truth == null && c > 0L)) {
                    val next = addExactOrNull(available, c)
                    if (next == null) {
                        promoteToWide()
                        return conflicting(state)
                    }
                    available = next
                }
            }
            return available < compactRhs
        }
        var available = BIG_ZERO
        for ((variable, coefficient) in coefficients) {
            budget?.scalar(available, coefficient)
            val truth = state.boolValues[variable]
            if (truth == true || (truth == null && coefficient > BIG_ZERO)) available += coefficient
        }
        return available < rhs
    }

    fun coefOf(variable: Int): BigInt {
        if (!wideMode) {
            return if (variable < compactCoef.size) bigIntOf(compactCoef[variable]) else BIG_ZERO
        }
        return coefficients[variable] ?: BIG_ZERO
    }

    fun compactCoefOf(variable: Int): Long = if (variable < compactCoef.size) compactCoef[variable] else 0L

    fun isNonZero(variable: Int): Boolean = if (!wideMode) {
        variable < compactCoef.size && compactCoef[variable] != 0L
    } else {
        coefficients.containsKey(variable)
    }

    fun isPositiveCoef(variable: Int): Boolean = if (!wideMode) {
        compactCoef[variable] > 0L
    } else {
        (coefficients[variable] ?: BIG_ZERO) > BIG_ZERO
    }

    fun loadPb(weights: LongArray, literals: IntArray, geBound: Long): Boolean =
        loadLongPb(weights.size, literals, geBound) { weights[it] }

    fun loadPb(coefficients: LongConstList, literals: IntArray, geBound: Long): Boolean =
        loadLongPb(coefficients.size, literals, geBound) { coefficients.at(it) }

    fun beginCompactCutoff() {
        clear()
    }

    fun addCompactCutoffTerm(variable: Int, signed: Long): Boolean {
        if (signed == Long.MIN_VALUE) return false
        ensureCompactCapacity(variable)
        val prev = compactCoef[variable]
        val next = addExactOrNull(prev, signed) ?: return false
        return putCompact(variable, next)
    }

    fun finishCompactCutoff(rhsValue: Long) {
        compactRhs = rhsValue
        if (addExactOrNull(compactRhs, compactNegativeSum) == null) promoteToWide()
    }

    fun beginWideCutoff() {
        clear()
        wideMode = true
    }

    fun addWideCutoffTerm(variable: Int, signed: BigInt) {
        budget?.scalar(coefOf(variable), signed)
        putWide(variable, coefOf(variable) + signed)
    }

    fun finishWideCutoff(rhsValue: BigInt) {
        rhs = rhsValue
    }

    // Loads `Σ weights(k)·vars(k) ≤ bound` directly as `Σ (−weights(k))·vars(k) ≥ −bound` without allocation.
    fun loadCutoffLe(vars: IntArray, weights: LongArray, bound: Long): Boolean {
        budget?.spend(work = vars.size.toLong())
        if (bound == Long.MIN_VALUE) {
            return loadCutoffLeWide(vars, weights, bigIntOf(bound))
        }
        clear()
        compactRhs = -bound
        for (i in vars.indices) {
            val w = weights[i]
            if (w == Long.MIN_VALUE) {
                return loadCutoffLeWide(vars, weights, bigIntOf(bound))
            }
            val signed = -w
            val v = vars[i]
            ensureCompactCapacity(v)
            val prev = compactCoef[v]
            val next = addExactOrNull(prev, signed)
            if (next == null || !putCompact(v, next)) {
                return loadCutoffLeWide(vars, weights, bigIntOf(bound))
            }
        }
        if (addExactOrNull(compactRhs, compactNegativeSum) == null) promoteToWide()
        return true
    }

    fun loadCutoffLeWide(vars: IntArray, weights: LongArray, bound: BigInt): Boolean {
        budget?.spend(work = vars.size.toLong(), bytes = vars.size.toLong() * 40L)
        clear()
        wideMode = true
        rhs = -bound
        for (i in vars.indices) {
            val v = vars[i]
            val signed = -bigIntOf(weights[i])
            budget?.scalar(coefOf(v), signed)
            putWide(v, coefOf(v) + signed)
        }
        return true
    }

    private inline fun loadLongPb(size: Int, literals: IntArray, geBound: Long, weight: (Int) -> Long): Boolean {
        budget?.spend(work = size.toLong())
        if (geBound == Long.MIN_VALUE) {
            budget?.spend(bytes = size.toLong() * 40L)
            return loadPb(Array(size) { bigIntOf(weight(it)) }, literals, bigIntOf(geBound))
        }
        clear()
        compactRhs = geBound
        var overflow = false
        for (i in 0 until size) {
            val literal = literals[i]
            val w = weight(i)
            if (w == Long.MIN_VALUE) {
                overflow = true
                break
            }
            val v = Lit.variable(literal)
            ensureCompactCapacity(v)
            val prev = compactCoef[v]
            if (Lit.isPositive(literal)) {
                val next = addExactOrNull(prev, w)
                if (next == null || !putCompact(v, next)) {
                    overflow = true
                    break
                }
            } else {
                val next = subExactOrNull(prev, w)
                val nextRhs = subExactOrNull(compactRhs, w)
                if (next == null || nextRhs == null || !putCompact(v, next)) {
                    overflow = true
                    break
                }
                compactRhs = nextRhs
            }
        }
        if (overflow) {
            budget?.spend(bytes = size.toLong() * 40L)
            return loadPb(Array(size) { bigIntOf(weight(it)) }, literals, bigIntOf(geBound))
        }
        if (addExactOrNull(compactRhs, compactNegativeSum) == null) promoteToWide()
        return true
    }

    fun loadPb(weights: Array<BigInt>, literals: IntArray, geBound: BigInt): Boolean {
        clear()
        wideMode = true
        rhs = geBound
        for (index in literals.indices) {
            val literal = literals[index]
            val weight = weights[index]
            val variable = Lit.variable(literal)
            budget?.scalar(coefOf(variable), weight)
            if (Lit.isPositive(literal)) putWide(variable, coefOf(variable) + weight) else {
                putWide(variable, coefOf(variable) - weight)
                budget?.scalar(rhs, weight)
                rhs -= weight
            }
        }
        return true
    }

    fun loadSignedLe(vars: IntArray, weights: LongArray, leBound: BigInt): Boolean =
        if (leBound.fitsLong()) loadCutoffLe(vars, weights, leBound.toLongExact())
        else loadCutoffLeWide(vars, weights, leBound)

    fun loadClause(literals: IntArray): Boolean {
        budget?.spend(work = literals.size.toLong())
        clear()
        compactRhs = 1L
        for (i in literals.indices) {
            val literal = literals[i]
            val v = Lit.variable(literal)
            ensureCompactCapacity(v)
            val prev = compactCoef[v]
            if (Lit.isPositive(literal)) {
                val next = addExactOrNull(prev, 1L)
                if (next == null || !putCompact(v, next)) {
                    return loadPb(Array(literals.size) { BIG_ONE }, literals, BIG_ONE)
                }
            } else {
                val next = subExactOrNull(prev, 1L)
                val nextRhs = subExactOrNull(compactRhs, 1L)
                if (next == null || nextRhs == null || !putCompact(v, next)) {
                    return loadPb(Array(literals.size) { BIG_ONE }, literals, BIG_ONE)
                }
                compactRhs = nextRhs
            }
        }
        return true
    }

    fun loadClauseWithExtra(literals: IntArray, extraLit: Int): Boolean {
        budget?.spend(work = literals.size.toLong() + 1L)
        clear()
        compactRhs = 1L
        var overflow = false
        for (i in 0..literals.size) {
            val literal = if (i < literals.size) literals[i] else extraLit
            val v = Lit.variable(literal)
            ensureCompactCapacity(v)
            val prev = compactCoef[v]
            if (Lit.isPositive(literal)) {
                val next = addExactOrNull(prev, 1L)
                if (next == null || !putCompact(v, next)) {
                    overflow = true
                    break
                }
            } else {
                val next = subExactOrNull(prev, 1L)
                val nextRhs = subExactOrNull(compactRhs, 1L)
                if (next == null || nextRhs == null || !putCompact(v, next)) {
                    overflow = true
                    break
                }
                compactRhs = nextRhs
            }
        }
        if (overflow) {
            val all = IntArray(literals.size + 1)
            literals.copyInto(all)
            all[literals.size] = extraLit
            return loadPb(Array(all.size) { BIG_ONE }, all, BIG_ONE)
        }
        return true
    }

    // Weakens away a single variable `v` by replacing `w·ℓ` with `w` (subtracting `w` from the positive degree).
    // Call [compactActiveZeroes] once after a batch of compact calls.
    fun weakenVar(variable: Int) {
        if (!wideMode) {
            if (variable >= compactCoef.size) return
            val c = compactCoef[variable]
            if (c == 0L) return
            if (c > 0L) {
                val nextRhs = subExactOrNull(compactRhs, c)
                if (nextRhs == null) {
                    promoteToWide()
                    weakenVar(variable)
                    return
                }
                compactRhs = nextRhs
            }
            putCompact(variable, 0L)
            return
        }
        val coefficient = coefficients.remove(variable) ?: return
        if (coefficient > BIG_ZERO) {
            budget?.scalar(rhs, coefficient)
            rhs -= coefficient
        } else {
            negativeSum += coefficient
        }
        onCoefChanged?.invoke(variable, coefficient, BIG_ZERO)
    }

    fun compactActiveZeroes() {
        if (!wideMode) compactZeroes()
    }

    // Weakens away every literal `ℓ` (other than `keepVar`) matching `shouldWeaken(var, isPositive)` by replacing
    // `w·ℓ` with its upper bound `w` (subtracting `w` from the positive degree). Always sound since `ℓ ≤ 1`.
    fun weakenWhere(keepVar: Int, shouldWeaken: (Int, Boolean) -> Boolean) {
        if (!wideMode) {
            var changed = false
            for (i in 0 until compactActive.size) {
                budget?.spend()
                val v = compactActive[i]
                if (v == keepVar) continue
                val c = compactCoef[v]
                if (c == 0L) continue
                if (!shouldWeaken(v, c > 0L)) continue
                if (c > 0L) {
                    val nextRhs = subExactOrNull(compactRhs, c)
                    if (nextRhs == null) {
                        promoteToWide()
                        weakenWhere(keepVar, shouldWeaken)
                        return
                    }
                    compactRhs = nextRhs
                }
                // For c < 0: removing `-w·v` reduces `negativeSum` by `w`, which drops `positiveDegree = rhs + negSum`
                // by `w` directly while keeping `rhs` unchanged.
                putCompact(v, 0L)
                changed = true
            }
            if (changed) compactZeroes()
            return
        }
        val iterator = coefficients.iterator()
        while (iterator.hasNext()) {
            val (variable, coefficient) = iterator.next()
            budget?.spend()
            if (variable == keepVar) continue
            if (!shouldWeaken(variable, coefficient > BIG_ZERO)) continue
            if (coefficient > BIG_ZERO) {
                budget?.scalar(rhs, coefficient)
                rhs -= coefficient
            } else {
                negativeSum += coefficient
            }
            iterator.remove()
            onCoefChanged?.invoke(variable, coefficient, BIG_ZERO)
        }
    }

    fun addScaled(other: PbAccumulator, mulSelf: Long, mulOther: Long): Boolean {
        if (!wideMode && !other.wideMode && mulSelf == 1L && mulOther > 0L) {
            if (canAddScaledCompact(other, mulOther)) {
                compactRhs += other.compactRhs * mulOther
                for (i in 0 until other.compactActive.size) {
                    budget?.spend()
                    val v = other.compactActive[i]
                    val c = other.compactCoef[v]
                    if (c == 0L) continue
                    ensureCompactCapacity(v)
                    val next = compactCoef[v] + c * mulOther
                    check(putCompact(v, next))
                }
                compactZeroes()
                return true
            }
        }
        return addScaled(other, bigIntOf(mulSelf), bigIntOf(mulOther))
    }

    private fun canAddScaledCompact(other: PbAccumulator, mulOther: Long): Boolean {
        val scaledMax = mulExactOrNull(other.compactMaxAbs, mulOther) ?: return false
        addExactOrNull(compactMaxAbs, scaledMax) ?: return false
        val scaledNeg = mulExactOrNull(other.compactNegativeSum, mulOther) ?: return false
        val totalNeg = addExactOrNull(compactNegativeSum, scaledNeg) ?: return false
        val scaledRhs = mulExactOrNull(other.compactRhs, mulOther) ?: return false
        val totalRhs = addExactOrNull(compactRhs, scaledRhs) ?: return false
        addExactOrNull(totalRhs, totalNeg) ?: return false
        return true
    }

    fun addScaled(other: PbAccumulator, mulSelf: BigInt, mulOther: BigInt): Boolean {
        require(mulSelf > BIG_ZERO && mulOther > BIG_ZERO)
        promoteToWide()
        other.promoteToWide()
        if (mulSelf != BIG_ONE) {
            for ((variable, coefficient) in coefficients) {
                budget?.scalar(coefficient, mulSelf)
                coefficients[variable] = coefficient * mulSelf
            }
            negativeSum *= mulSelf
            maxAbsCoef *= mulSelf
        }
        budget?.scalar(rhs, mulSelf)
        budget?.scalar(other.rhs, mulOther)
        rhs = rhs * mulSelf + other.rhs * mulOther
        for ((variable, coefficient) in other.coefficients) {
            budget?.scalar(coefficient, mulOther)
            val scaled = coefficient * mulOther
            budget?.scalar(coefOf(variable), scaled)
            putWide(variable, coefOf(variable) + scaled)
        }
        return true
    }

    fun guardedBy(guard: Int) {
        if (guard == Lit.NONE) return
        promoteToWide()
        val degree = positiveDegree()
        if (degree <= BIG_ZERO) return
        val variable = Lit.variable(guard)
        budget?.scalar(coefOf(variable), degree)
        // The inactive guard can pay the complete positive degree, independently of the body.
        if (Lit.isPositive(guard)) {
            putWide(variable, coefOf(variable) - degree)
            budget?.scalar(rhs, degree)
            rhs -= degree
        } else putWide(variable, coefOf(variable) + degree)
    }

    fun saturate() {
        if (!wideMode) {
            val degree = addExactOrNull(compactRhs, compactNegativeSum)
            if (degree == null) {
                promoteToWide()
                saturate()
                return
            }
            if (degree <= 0L || compactMaxAbs <= degree) return
            var negatives = 0L
            for (i in 0 until compactActive.size) {
                budget?.spend()
                val v = compactActive[i]
                val c = compactCoef[v]
                if (c == 0L) continue
                val absC = if (c < 0L) -c else c
                val w = if (absC > degree) degree else absC
                compactCoef[v] = if (c > 0L) w else -w
                if (c < 0L) negatives += w
            }
            compactNegativeSum = negatives
            compactMaxAbs = degree
            compactRhs = degree - negatives
            return
        }
        val degree = positiveDegree()
        if (degree <= BIG_ZERO || maxAbsCoef <= degree) return
        var negatives = BIG_ZERO
        for ((variable, coefficient) in coefficients) {
            budget?.scalar(coefficient, degree)
            val weight = minOf(coefficient.abs(), degree)
            coefficients[variable] = if (coefficient > BIG_ZERO) weight else -weight
            if (coefficient < BIG_ZERO) negatives += weight
        }
        budget?.scalar(degree, negatives)
        negativeSum = negatives
        maxAbsCoef = degree
        rhs = degree - negatives
    }

    fun normalizeByGcd() {
        if (!wideMode) {
            var divisor = 0L
            for (i in 0 until compactActive.size) {
                budget?.spend()
                val c = compactCoef[compactActive[i]]
                if (c == 0L) continue
                val absC = if (c < 0L) -c else c
                divisor = gcdLong(divisor, absC)
                if (divisor == 1L) return
            }
            if (divisor <= 1L) return
            val priorDegree = addExactOrNull(compactRhs, compactNegativeSum)
            if (priorDegree == null) {
                promoteToWide()
                normalizeByGcd()
                return
            }
            val degree = ceilDivPositiveLong(priorDegree, divisor)
            var negatives = 0L
            var peak = 0L
            for (i in 0 until compactActive.size) {
                budget?.spend()
                val v = compactActive[i]
                val c = compactCoef[v]
                if (c == 0L) continue
                val next = c / divisor
                compactCoef[v] = next
                val absNext = if (next < 0L) -next else next
                if (absNext > peak) peak = absNext
                if (next < 0L) negatives -= next
            }
            compactNegativeSum = negatives
            compactMaxAbs = peak
            compactRhs = degree - negatives
            return
        }
        var divisor = BIG_ZERO
        for (coefficient in coefficients.values) {
            budget?.scalar(divisor, coefficient)
            divisor = divisor.gcd(coefficient.abs())
            if (divisor == BIG_ONE) return
        }
        if (divisor <= BIG_ONE) return
        val priorDegree = positiveDegree()
        budget?.scalar(priorDegree, divisor)
        val degree = ceilDiv(priorDegree, divisor)
        var negatives = BIG_ZERO
        var peak = BIG_ZERO
        for ((variable, coefficient) in coefficients) {
            budget?.scalar(coefficient, divisor)
            val next = coefficient / divisor
            coefficients[variable] = next
            val absNext = next.abs()
            if (absNext > peak) peak = absNext
            if (next < BIG_ZERO) negatives -= next
        }
        budget?.scalar(degree, negatives)
        negativeSum = negatives
        maxAbsCoef = peak
        rhs = degree - negatives
    }

    // Substitutes every variable [fixedValue] names, keeping the rest; the result holds wherever those values do.
    fun substitute(fixedValue: (Int) -> Boolean?) {
        if (!wideMode) {
            var write = 0
            for (i in 0 until compactActive.size) {
                budget?.spend()
                val v = compactActive[i]
                val c = compactCoef[v]
                if (c == 0L) {
                    compactInActive[v] = false
                    continue
                }
                val value = fixedValue(v)
                if (value == null) {
                    compactActive[write++] = v
                    continue
                }
                if (value) {
                    val nextRhs = subExactOrNull(compactRhs, c)
                    if (nextRhs == null) {
                        for (rest in i until compactActive.size) compactActive[write++] = compactActive[rest]
                        compactActive.truncateTo(write)
                        promoteToWide()
                        substitute(fixedValue)
                        return
                    }
                    compactRhs = nextRhs
                }
                if (c < 0L) compactNegativeSum += c
                compactCoef[v] = 0L
                compactInActive[v] = false
                onCompactCoefChanged?.invoke(v, c, 0L)
            }
            compactActive.truncateTo(write)
            return
        }
        val iterator = coefficients.iterator()
        while (iterator.hasNext()) {
            val (variable, coefficient) = iterator.next()
            budget?.spend()
            val value = fixedValue(variable) ?: continue
            if (coefficient < BIG_ZERO) negativeSum += coefficient
            if (value) {
                budget?.scalar(rhs, coefficient)
                rhs -= coefficient
            }
            iterator.remove()
            onCoefChanged?.invoke(variable, coefficient, BIG_ZERO)
        }
    }

    fun divideRoundUp(divisor: Long) = divideKeepingCompact(Lit.NONE, divisor) { true }

    fun divideRoundUp(divisor: BigInt) = divideKeeping(Lit.NONE, divisor) { true }

    fun divideKeepingCompact(keepVar: Int, divisor: Long, isFalse: (Int) -> Boolean) {
        if (divisor <= 1L) return
        if (wideMode) {
            divideKeeping(keepVar, bigIntOf(divisor), isFalse)
            return
        }
        val priorDegree = addExactOrNull(compactRhs, compactNegativeSum)
        if (priorDegree == null) {
            promoteToWide()
            divideKeeping(keepVar, bigIntOf(divisor), isFalse)
            return
        }
        // Pass 1: weaken non-false non-divisible literals before dividing so any overflow promotes cleanly.
        var weakened: Long = priorDegree
        for (i in 0 until compactActive.size) {
            budget?.spend()
            val v = compactActive[i]
            val c = compactCoef[v]
            if (c == 0L) {
                compactInActive[v] = false
                continue
            }
            val w = if (c < 0L) -c else c
            val rem = w % divisor
            if (rem != 0L && v != keepVar && !isFalse(Lit.make(v, c > 0L))) {
                val nextWeak = subExactOrNull(weakened, w)
                if (nextWeak == null) {
                    promoteToWide()
                    divideKeeping(keepVar, bigIntOf(divisor), isFalse)
                    return
                }
                weakened = nextWeak
                compactCoef[v] = 0L
                if (c < 0L) compactNegativeSum += c else {
                    val nextRhs = subExactOrNull(compactRhs, w)
                    if (nextRhs == null) {
                        // Restore weakened variable before promoting so wide path sees a consistent accumulator.
                        compactCoef[v] = c
                        promoteToWide()
                        divideKeeping(keepVar, bigIntOf(divisor), isFalse)
                        return
                    }
                    compactRhs = nextRhs
                }
            }
        }
        // Pass 2: divide surviving coefficients rounding up.
        var negatives = 0L
        var peak = 0L
        var write = 0
        for (i in 0 until compactActive.size) {
            budget?.spend()
            val v = compactActive[i]
            val c = compactCoef[v]
            if (c == 0L) {
                compactInActive[v] = false
                continue
            }
            val w = if (c < 0L) -c else c
            val rem = w % divisor
            val q = (w / divisor) + if (rem != 0L) 1L else 0L
            compactCoef[v] = if (c < 0L) -q else q
            if (q > peak) peak = q
            if (c < 0L) negatives += q
            compactActive[write++] = v
        }
        compactActive.truncateTo(write)
        val degree = ceilDivPositiveLong(weakened, divisor)
        compactNegativeSum = negatives
        compactMaxAbs = peak
        compactRhs = degree - negatives
    }

    // Weakens away every literal other than [keepVar] that is not false and whose coefficient [divisor] does not
    // divide, then divides rounding up.
    fun divideKeeping(keepVar: Int, divisor: BigInt, isFalse: (Int) -> Boolean) {
        if (divisor <= BIG_ONE) return
        promoteToWide()
        budget?.spend(work = coefficients.size.toLong(), bytes = coefficients.size.toLong() * 16)
        val variables = coefficients.keys.toIntArray()
        val signed = Array(variables.size) { coefficients.getValue(variables[it]) }
        val weights = Array(variables.size) { signed[it].abs() }
        val degree = divideRoundingUp(weights, positiveDegree(), divisor, budget, span = { BIG_ONE }) { index, _ ->
            val variable = variables[index]
            if (variable == keepVar || isFalse(Lit.make(variable, signed[index] > BIG_ZERO))) BIG_ZERO
            else weights[index]
        }
        var negatives = BIG_ZERO
        var peak = BIG_ZERO
        for (index in variables.indices) {
            val weight = weights[index]
            if (weight == BIG_ZERO) {
                coefficients.remove(variables[index])
                continue
            }
            val negative = signed[index] < BIG_ZERO
            coefficients[variables[index]] = if (negative) -weight else weight
            if (weight > peak) peak = weight
            if (negative) {
                budget?.scalar(negatives, weight)
                negatives += weight
            }
        }
        budget?.scalar(degree, negatives)
        negativeSum = negatives
        maxAbsCoef = peak
        rhs = degree - negatives
    }

    fun materialize(): PbLearned? {
        saturate()
        normalizeByGcd()
        if (!wideMode) {
            val degree = addExactOrNull(compactRhs, compactNegativeSum)
            if (degree == null) {
                promoteToWide()
                return materialize()
            }
            val n = compactActive.size
            if (degree <= 0L || n == 0) return null
            budget?.spend(bytes = n.toLong() * 12L)
            val weights = LongArray(n)
            val literals = IntArray(n)
            var total = 0L
            var totalFits = true
            var allUnit = degree == 1L
            for (i in 0 until n) {
                budget?.spend()
                val v = compactActive[i]
                val c = compactCoef[v]
                val w = if (c < 0L) -c else c
                weights[i] = w
                if (w != 1L) allUnit = false
                if (totalFits) {
                    val nextTotal = addExactOrNull(total, w)
                    if (nextTotal == null) totalFits = false else total = nextTotal
                }
                literals[i] = Lit.make(v, c > 0L)
            }
            val degreePlusMaxFits = totalFits && addExactOrNull(degree, compactMaxAbs) != null
            return PbLearned(
                exactWeights = if (degreePlusMaxFits) null else Array(n) { bigIntOf(weights[it]) },
                literals = literals,
                exactDegree = if (degreePlusMaxFits) null else bigIntOf(degree),
                compactWeights = if (degreePlusMaxFits) weights else null,
                compactDegree = degree,
                isUnitClause = allUnit,
            )
        }
        val degree = positiveDegree()
        if (degree <= BIG_ZERO || coefficients.isEmpty()) return null
        budget?.spend(bytes = coefficients.size.toLong() * 12)
        val weights = Array(coefficients.size) { BIG_ZERO }
        val literals = IntArray(coefficients.size)
        var index = 0
        var allUnit = degree == BIG_ONE
        for ((variable, coefficient) in coefficients) {
            budget?.spend()
            val w = coefficient.abs()
            if (w != BIG_ONE) allUnit = false
            weights[index] = w
            literals[index++] = Lit.make(variable, coefficient > BIG_ZERO)
        }
        return PbLearned(
            exactWeights = weights,
            literals = literals,
            exactDegree = degree,
            compactWeights = null,
            compactDegree = 0L,
            isUnitClause = allUnit,
        )
    }

    private companion object {
        fun gcdLong(a: Long, b: Long): Long {
            var x = a
            var y = b
            while (y != 0L) {
                val r = x % y
                x = y
                y = r
            }
            return x
        }

        fun ceilDivPositiveLong(numerator: Long, divisor: Long): Long {
            val q = numerator / divisor
            val r = numerator % divisor
            return if (r > 0L) q + 1L else q
        }
    }
}

internal class PbLearned(
    private val exactWeights: Array<BigInt>?,
    val literals: IntArray,
    private val exactDegree: BigInt?,
    val compactWeights: LongArray?,
    val compactDegree: Long,
    val isUnitClause: Boolean,
) {
    val weights: Array<BigInt>
        get() = exactWeights ?: Array(compactWeights!!.size) { bigIntOf(compactWeights[it]) }

    val degree: BigInt
        get() = exactDegree ?: bigIntOf(compactDegree)
}
