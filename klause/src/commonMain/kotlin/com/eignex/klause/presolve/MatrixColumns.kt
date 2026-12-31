package com.eignex.klause.presolve

import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.intdomain.intDomainFromRuns
import com.eignex.klause.ir.intdomain.runBounds
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.util.NO_SCALING_MAX_MAGNITUDE
import com.eignex.util.collections.Bits
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.LongArrayList
import kotlin.math.abs

internal enum class IntExcludeResult {
    ALREADY_EXCLUDED,
    EXCLUDED,
    RETAIN_OPEN_INTERIOR,
    INFEASIBLE,
}

// Mutable column bounds and sparse hole overrides across all three Term namespaces.
internal class MatrixColumns private constructor(
    numBoolVars: Int,
    val numIntVars: Int,
    val numRealVars: Int,
    val semantics: EffectiveSourceSemantics,
    private val storageSettings: DomainStorageSettings,
    private var boolState: ByteArray,
    private val initialBoolPins: DynamicBits,
    private val intLower: LongArray,
    private val intUpper: LongArray,
    private val openIntLower: Bits,
    private val openIntUpper: Bits,
    private val intDomains: Array<IntDomain?>,
    private val realLower: DoubleArray,
    private val realUpper: DoubleArray,
    val baseBoolPinCount: Int,
    infeasibleOnLoad: Boolean,
) {
    var numBoolVars: Int = numBoolVars
        private set
    val relaxesRows: Boolean = semantics.relaxesRows(numRealVars)

    // Pre-converted float tolerance parameters used only when relaxesRows is true; never falls back to exact.
    val absTolerance: Double = if (relaxesRows) {
        semantics.effective.feasibilityTolerance?.absolute?.toDouble() ?: 0.0
    } else {
        0.0
    }
    val relTolerance: Double = if (relaxesRows) {
        semantics.effective.feasibilityTolerance?.relative?.toDouble() ?: 0.0
    } else {
        0.0
    }

    var infeasible: Boolean = infeasibleOnLoad
        private set

    var newBoolPinCount: Int = 0
        private set

    var boolColumnsModified: Boolean = false
        private set

    var intColumnsModified: Boolean = false
        private set

    var intColumnsWidened: Boolean = false
        private set

    var realColumnsModified: Boolean = false
        private set

    private val consumedInitialBoolPins = DynamicBits(numBoolVars).apply { resize(numBoolVars) }
    private val eliminatedBools = DynamicBits(numBoolVars).apply { resize(numBoolVars) }
    private var eliminatedReals: Bits = Bits(numRealVars)

    fun fork(): MatrixColumns = MatrixColumns(
        numBoolVars, numIntVars, numRealVars, semantics, storageSettings,
        boolState.copyOf(), initialBoolPins.copy(), intLower.copyOf(), intUpper.copyOf(),
        openIntLower.copy(), openIntUpper.copy(), intDomains.copyOf(), realLower.copyOf(),
        realUpper.copyOf(), baseBoolPinCount, infeasible,
    ).also { dest ->
        dest.newBoolPinCount = newBoolPinCount
        dest.boolColumnsModified = boolColumnsModified
        dest.intColumnsModified = intColumnsModified
        dest.intColumnsWidened = intColumnsWidened
        dest.realColumnsModified = realColumnsModified
        consumedInitialBoolPins.forEachSet { dest.consumedInitialBoolPins.set(it) }
        eliminatedBools.forEachSet { dest.eliminatedBools.set(it) }
        dest.eliminatedReals = eliminatedReals.copy()
    }

    internal fun boundSlack(bound: Double): Double {
        if (!relaxesRows || !bound.isFinite()) return 0.0
        return maxOf(absTolerance, relTolerance * abs(bound))
    }

    internal fun rowSlack(bound: Double, activityMagnitude: Double): Double {
        if (!relaxesRows) return 0.0
        val scale = maxOf(if (bound.isFinite()) abs(bound) else 0.0, activityMagnitude)
        return maxOf(absTolerance, relTolerance * scale)
    }

    // Whether source tolerance (including row equilibration up to 2 * max |c_k|) can admit an integer
    // point that an integral-storage row refuses.
    internal fun rowAdmitsIntegerSlack(coeffs: LongArray): Boolean {
        if (!semantics.relaxesRows(0)) return false
        if (absTolerance >= 0.5 || relTolerance > 0.0) return true
        return absTolerance * maxOf(1.0, 2.0 * maxMagnitude(coeffs)) >= 0.5
    }

    // Whether power-of-two row equilibration on a large-coefficient integral row (max |c_k| > NO_SCALING_MAX_MAGNITUDE)
    // scales the source tolerance to at least 0.5, admitting non-exact integer solutions.
    internal fun rowEquilibrationAdmitsIntegerSlack(coeffs: LongArray): Boolean {
        if (!semantics.relaxesRows(0) || absTolerance <= 0.0) return false
        val maxAbs = maxMagnitude(coeffs)
        return maxAbs > NO_SCALING_MAX_MAGNITUDE && absTolerance * (2.0 * maxAbs) >= 0.5
    }

    // Whether power-of-two row equilibration on a rewritten integer coefficient scales source tolerance to >= 0.5.
    internal fun coeffEquilibrationAdmitsIntegerSlack(coeff: Long): Boolean {
        if (!semantics.relaxesRows(0) || absTolerance <= 0.0) return false
        val mag = abs(coeff.toDouble())
        return (mag > NO_SCALING_MAX_MAGNITUDE || absTolerance < 0.5) && absTolerance * (2.0 * mag) >= 0.5
    }

    private fun maxMagnitude(coeffs: LongArray): Double {
        var maxAbs = 0.0
        for (c in coeffs) {
            val a = abs(c.toDouble())
            if (a > maxAbs) maxAbs = a
        }
        return maxAbs
    }

    fun isBoolPinned(v: Int): Boolean = boolState[v] != BOOL_UNPINNED

    fun boolValueOrNull(v: Int): Boolean? = when (boolState[v]) {
        BOOL_FALSE -> false
        BOOL_TRUE -> true
        else -> null
    }

    fun isNewlyPinnedBool(v: Int): Boolean = boolState[v] != BOOL_UNPINNED && !initialBoolPins[v]

    fun isInitialBoolPinConsumed(v: Int): Boolean = consumedInitialBoolPins[v]

    fun isBoolEliminated(v: Int): Boolean = eliminatedBools[v]

    fun isRealEliminated(r: Int): Boolean = r in 0 until numRealVars && eliminatedReals[r]

    fun markRealEliminated(r: Int) {
        if (r in 0 until numRealVars) eliminatedReals.set(r)
    }

    fun markInitialBoolPinConsumed(v: Int, journal: MatrixUndoJournal? = null) {
        if (v !in 0 until numBoolVars || !initialBoolPins[v] || consumedInitialBoolPins[v]) return
        recordPinFlags(v, journal)
        consumedInitialBoolPins.set(v)
    }

    fun markBoolEliminated(v: Int, journal: MatrixUndoJournal? = null) {
        if (v !in 0 until numBoolVars || eliminatedBools[v]) return
        recordPinFlags(v, journal)
        eliminatedBools.set(v)
    }

    private fun recordPinFlags(v: Int, journal: MatrixUndoJournal?) {
        journal?.entries?.add(
            MatrixUndoJournal.Entry.BoolPinFlags(v, consumedInitialBoolPins[v], eliminatedBools[v]),
        )
    }

    internal fun restore(entry: MatrixUndoJournal.Entry.BoolPinFlags) {
        consumedInitialBoolPins[entry.v] = entry.consumed
        eliminatedBools[entry.v] = entry.eliminated
    }

    private fun Bits.assign(index: Int, value: Boolean) = if (value) set(index) else clear(index)

    // Seeds an already-declared pin on load (such as a unit Clause); conflicting seeds latch infeasibility.
    internal fun seedInitialBoolPin(v: Int, value: Boolean) {
        val target = if (value) BOOL_TRUE else BOOL_FALSE
        val existing = boolState[v]
        if (existing == BOOL_UNPINNED) {
            boolState[v] = target
            initialBoolPins.set(v)
        } else if (existing != target) {
            infeasible = true
        }
    }

    // Returns true when v was newly pinned (or latched infeasibility on conflict).
    fun pinBool(v: Int, value: Boolean, journal: MatrixUndoJournal? = null): Boolean {
        val target = if (value) BOOL_TRUE else BOOL_FALSE
        val existing = boolState[v]
        if (existing == target) return false
        journal?.entries?.add(
            MatrixUndoJournal.Entry.BoolCol(
                v, existing, initialBoolPins[v], newBoolPinCount, boolColumnsModified, infeasible,
            ),
        )
        if (existing != BOOL_UNPINNED) {
            infeasible = true
            boolColumnsModified = true
            return true
        }
        boolState[v] = target
        if (!initialBoolPins[v]) newBoolPinCount++
        boolColumnsModified = true
        return true
    }

    fun hasIntLower(v: Int): Boolean = !openIntLower[v]

    fun hasIntUpper(v: Int): Boolean = !openIntUpper[v]

    fun isIntClosed(v: Int): Boolean = !openIntLower[v] && !openIntUpper[v]

    fun isIntBinary(v: Int): Boolean = isIntClosed(v) && intLower[v] == 0L && intUpper[v] == 1L

    fun intLower(v: Int): Long {
        check(!openIntLower[v]) { "integer column $v has open lower bound" }
        return intLower[v]
    }

    fun intUpper(v: Int): Long {
        check(!openIntUpper[v]) { "integer column $v has open upper bound" }
        return intUpper[v]
    }

    fun isIntFixed(v: Int): Boolean = !openIntLower[v] && !openIntUpper[v] && intLower[v] == intUpper[v]

    fun intFixedValue(v: Int): Long {
        check(isIntFixed(v)) { "integer column $v is not fixed" }
        return intLower[v]
    }

    // Sparse finite IntDomain override when interior holes exist; null when contiguous or open.
    fun intDomainOrNull(v: Int): IntDomain? = intDomains[v]

    fun closedIntDomainOrNull(v: Int): IntDomain? {
        if (!isIntClosed(v) || intLower[v] > intUpper[v]) return null
        return intDomains[v] ?: IntDomain(intLower[v], intUpper[v], storageSettings)
    }

    fun isIntValueExcluded(v: Int, value: Long): Boolean {
        if (!openIntLower[v] && value < intLower[v]) return true
        if (!openIntUpper[v] && value > intUpper[v]) return true
        val domain = intDomains[v]
        return domain != null && value !in domain
    }

    private fun recordInt(v: Int, journal: MatrixUndoJournal?) {
        journal?.entries?.add(
            MatrixUndoJournal.Entry.IntCol(
                v, intLower[v], intUpper[v], openIntLower[v], openIntUpper[v],
                intDomains[v], intColumnsModified, intColumnsWidened, infeasible,
            ),
        )
    }

    private fun recordReal(r: Int, journal: MatrixUndoJournal?) {
        journal?.entries?.add(
            MatrixUndoJournal.Entry.RealCol(r, realLower[r], realUpper[r], realColumnsModified, infeasible),
        )
    }

    // Latches the infeasibility of an integer column that has no value left.
    private fun refuteInt(v: Int, journal: MatrixUndoJournal?) {
        recordInt(v, journal)
        intDomains[v] = null
        infeasible = true
        intColumnsModified = true
    }

    private fun storeInt(v: Int, domain: IntDomain) {
        intLower[v] = domain.min
        intUpper[v] = domain.max
        intDomains[v] = if (domain.holeCount > 0L) domain else null
        intColumnsModified = true
    }

    fun tightenIntLower(v: Int, newLower: Long, journal: MatrixUndoJournal? = null): Boolean {
        if (!openIntLower[v] && newLower <= intLower[v]) return false
        recordInt(v, journal)
        val domain = intDomains[v]
        val outside = (!openIntUpper[v] && newLower > intUpper[v]) || (domain != null && newLower > domain.max)
        val narrowed = if (outside) null else domain?.withMinAtLeast(newLower)
        val bound = narrowed?.min ?: newLower
        val empty = outside || (!openIntUpper[v] && bound > intUpper[v])
        openIntLower.clear(v)
        intLower[v] = bound
        intDomains[v] = narrowed?.takeIf { !empty && it.holeCount > 0L }
        if (empty) infeasible = true
        intColumnsModified = true
        return true
    }

    fun tightenIntUpper(v: Int, newUpper: Long, journal: MatrixUndoJournal? = null): Boolean {
        if (!openIntUpper[v] && newUpper >= intUpper[v]) return false
        recordInt(v, journal)
        val domain = intDomains[v]
        val outside = (!openIntLower[v] && newUpper < intLower[v]) || (domain != null && newUpper < domain.min)
        val narrowed = if (outside) null else domain?.withMaxAtMost(newUpper)
        val bound = narrowed?.max ?: newUpper
        val empty = outside || (!openIntLower[v] && bound < intLower[v])
        openIntUpper.clear(v)
        intUpper[v] = bound
        intDomains[v] = narrowed?.takeIf { !empty && it.holeCount > 0L }
        if (empty) infeasible = true
        intColumnsModified = true
        return true
    }

    fun excludeIntValue(v: Int, value: Long, journal: MatrixUndoJournal? = null): IntExcludeResult {
        if (!openIntLower[v] && value < intLower[v]) return IntExcludeResult.ALREADY_EXCLUDED
        if (!openIntUpper[v] && value > intUpper[v]) return IntExcludeResult.ALREADY_EXCLUDED
        if (!openIntLower[v] && value == intLower[v]) {
            if (!openIntUpper[v] && intLower[v] == intUpper[v]) {
                recordInt(v, journal)
                infeasible = true
                intColumnsModified = true
                return IntExcludeResult.INFEASIBLE
            }
            if (value == Long.MAX_VALUE) return IntExcludeResult.RETAIN_OPEN_INTERIOR
            tightenIntLower(v, value + 1L, journal)
            return if (infeasible) IntExcludeResult.INFEASIBLE else IntExcludeResult.EXCLUDED
        }
        if (!openIntUpper[v] && value == intUpper[v]) {
            if (value == Long.MIN_VALUE) return IntExcludeResult.RETAIN_OPEN_INTERIOR
            tightenIntUpper(v, value - 1L, journal)
            return if (infeasible) IntExcludeResult.INFEASIBLE else IntExcludeResult.EXCLUDED
        }
        if (openIntLower[v] || openIntUpper[v]) return IntExcludeResult.RETAIN_OPEN_INTERIOR
        val domain = intDomains[v] ?: IntDomain(intLower[v], intUpper[v], storageSettings)
        if (value !in domain) return IntExcludeResult.ALREADY_EXCLUDED
        if (domain.isFixed) {
            refuteInt(v, journal)
            return IntExcludeResult.INFEASIBLE
        }
        recordInt(v, journal)
        storeInt(v, domain.excludeValue(value))
        return IntExcludeResult.EXCLUDED
    }

    fun excludeIntValues(v: Int, values: LongArray, journal: MatrixUndoJournal? = null): IntExcludeResult {
        if (values.isEmpty()) return IntExcludeResult.ALREADY_EXCLUDED
        if (openIntLower[v] || openIntUpper[v]) return IntExcludeResult.RETAIN_OPEN_INTERIOR
        val domain = intDomains[v] ?: IntDomain(intLower[v], intUpper[v], storageSettings)
        val narrowed = domain.excludeValues(values)
        if (narrowed == null) {
            refuteInt(v, journal)
            return IntExcludeResult.INFEASIBLE
        }
        if (narrowed === domain) return IntExcludeResult.ALREADY_EXCLUDED
        recordInt(v, journal)
        storeInt(v, narrowed)
        return IntExcludeResult.EXCLUDED
    }

    internal fun restrictIntDomain(v: Int, domain: IntDomain, journal: MatrixUndoJournal? = null): Boolean {
        val current = intDomains[v]
        val lo = if (!openIntLower[v]) maxOf(intLower[v], domain.min) else domain.min
        val hi = if (!openIntUpper[v]) minOf(intUpper[v], domain.max) else domain.max
        val intersected = when {
            lo > hi -> null
            current != null -> intersectDomains(current, domain, storageSettings)
            else -> clipDomain(domain, lo, hi)
        }
        if (intersected == null) {
            refuteInt(v, journal)
            return true
        }
        if (!openIntLower[v] && !openIntUpper[v] && intLower[v] == intersected.min && intUpper[v] == intersected.max) {
            val curHoles = current?.holeCount ?: 0L
            if (curHoles == intersected.holeCount && (curHoles == 0L || current === intersected)) return false
        }
        recordInt(v, journal)
        openIntLower.clear(v)
        openIntUpper.clear(v)
        storeInt(v, intersected)
        return true
    }

    private fun clipDomain(domain: IntDomain, lo: Long, hi: Long): IntDomain? {
        if (lo > hi || lo > domain.max || hi < domain.min) return null
        val first = domain.ceilingOrNull(lo) ?: return null
        if (first > hi) return null
        return domain.withMinAtLeast(first).withMaxAtMost(hi)
    }

    private fun intersectDomains(a: IntDomain, b: IntDomain, storage: DomainStorageSettings): IntDomain? {
        if (a.max < b.min || b.max < a.min) return null
        if (b.holeCount == 0L) {
            val clipped = clipDomain(a, b.min, b.max) ?: return null
            return if (clipped.min == a.min && clipped.max == a.max) a else clipped
        }
        val ra = a.runBounds()
        val rb = b.runBounds()
        val out = LongArrayList()
        var ia = 0
        var ib = 0
        while (ia < ra.size && ib < rb.size) {
            val lo = maxOf(ra[ia], rb[ib])
            val hi = minOf(ra[ia + 1], rb[ib + 1])
            if (lo <= hi) {
                out.add(lo)
                out.add(hi)
            }
            if (ra[ia + 1] < rb[ib + 1]) ia += 2 else ib += 2
        }
        if (out.isEmpty()) return null
        if (out.size == ra.size) {
            var same = true
            for (k in 0 until out.size) {
                if (out[k] != ra[k]) {
                    same = false
                    break
                }
            }
            if (same) return a
        }
        return intDomainFromRuns(out, storage)
    }

    fun widenIntDomain(v: Int, newLower: Long, newUpper: Long, journal: MatrixUndoJournal? = null): Boolean {
        if (!openIntLower[v] && !openIntUpper[v] &&
            intLower[v] == newLower && intUpper[v] == newUpper && intDomains[v] == null
        ) {
            return false
        }
        recordInt(v, journal)
        openIntLower.clear(v)
        openIntUpper.clear(v)
        intLower[v] = newLower
        intUpper[v] = newUpper
        intDomains[v] = null
        intColumnsModified = true
        intColumnsWidened = true
        return true
    }

    fun realLower(r: Int): Double = realLower[r]

    fun realUpper(r: Int): Double = realUpper[r]

    // The largest magnitude the column of term `ref` can take, infinite when a bound is open.
    fun maxMagnitude(ref: Int): Double = when {
        Term.isBool(ref) -> 1.0
        Term.isInt(ref) -> {
            val v = Term.intVar(ref)
            if (isIntClosed(v)) {
                maxOf(abs(intLower[v].toDouble()), abs(intUpper[v].toDouble()))
            } else {
                Double.POSITIVE_INFINITY
            }
        }
        else -> {
            val lo = realLower[Term.realVar(ref)]
            val hi = realUpper[Term.realVar(ref)]
            if (lo.isFinite() && hi.isFinite()) maxOf(abs(lo), abs(hi)) else Double.POSITIVE_INFINITY
        }
    }

    fun isRealFixed(r: Int): Boolean = realLower[r].isFinite() && realLower[r] == realUpper[r]

    fun tightenRealLower(r: Int, value: Double, journal: MatrixUndoJournal? = null): Boolean {
        if (value.isNaN() || value == Double.NEGATIVE_INFINITY) return false
        val normalized = normalizeZero(value)
        val currentLower = realLower[r]
        if (normalized <= currentLower) return false
        val currentUpper = realUpper[r]
        recordReal(r, journal)
        if (normalized == Double.POSITIVE_INFINITY) {
            infeasible = true
            realColumnsModified = true
            return true
        }
        if (normalized > currentUpper) return crossReal(r, normalized, currentUpper)
        realLower[r] = normalized
        realColumnsModified = true
        return true
    }

    fun tightenRealUpper(r: Int, value: Double, journal: MatrixUndoJournal? = null): Boolean {
        if (value.isNaN() || value == Double.POSITIVE_INFINITY) return false
        val normalized = normalizeZero(value)
        val currentUpper = realUpper[r]
        if (normalized >= currentUpper) return false
        val currentLower = realLower[r]
        recordReal(r, journal)
        if (normalized == Double.NEGATIVE_INFINITY) {
            infeasible = true
            realColumnsModified = true
            return true
        }
        if (normalized < currentLower) return crossReal(r, currentLower, normalized)
        realUpper[r] = normalized
        realColumnsModified = true
        return true
    }

    // Stores a lower side above the upper one. Sides whose slacks overlap still fix the column inside the overlap.
    private fun crossReal(r: Int, lower: Double, upper: Double): Boolean {
        val currentLower = realLower[r]
        val currentUpper = realUpper[r]
        if (relaxesRows) {
            val feasLo = maxOf(currentLower - boundSlack(currentLower), lower - boundSlack(lower))
            val feasHi = minOf(currentUpper + boundSlack(currentUpper), upper + boundSlack(upper))
            if (feasLo <= feasHi) {
                val mid = normalizeZero((0.5 * feasLo + 0.5 * feasHi).coerceIn(feasLo, feasHi))
                if (currentLower == mid && currentUpper == mid) return false
                realLower[r] = mid
                realUpper[r] = mid
                realColumnsModified = true
                return true
            }
        }
        realLower[r] = lower
        realUpper[r] = upper
        infeasible = true
        realColumnsModified = true
        return true
    }

    internal fun restore(entry: MatrixUndoJournal.Entry.BoolCol) {
        boolState[entry.v] = entry.state
        initialBoolPins[entry.v] = entry.wasInitial
        newBoolPinCount = entry.newBoolPinCount
        boolColumnsModified = entry.modified
        infeasible = entry.infeasible
    }

    internal fun restore(entry: MatrixUndoJournal.Entry.IntCol) {
        intLower[entry.v] = entry.lo
        intUpper[entry.v] = entry.hi
        openIntLower.assign(entry.v, entry.openLo)
        openIntUpper.assign(entry.v, entry.openHi)
        intDomains[entry.v] = entry.domain
        intColumnsModified = entry.modified
        intColumnsWidened = entry.widened
        infeasible = entry.infeasible
    }

    internal fun restore(entry: MatrixUndoJournal.Entry.RealCol) {
        realLower[entry.r] = entry.lo
        realUpper[entry.r] = entry.hi
        realColumnsModified = entry.modified
        infeasible = entry.infeasible
    }

    internal fun copyRealLower(): DoubleArray = realLower.copyOf()

    internal fun copyRealUpper(): DoubleArray = realUpper.copyOf()

    internal fun buildIntDomains(source: SourceIntDomains): SourceIntDomains {
        if (!intColumnsModified && !infeasible) return source
        val openLo = if (openIntLower.cardinality() > 0) openIntLower.copy() else null
        val openHi = if (openIntUpper.cardinality() > 0) openIntUpper.copy() else null
        val bounds = IntBounds.fromModelBounds(intLower.copyOf(), intUpper.copyOf(), openLo, openHi)
        val hasAnyHoles = intDomains.any { it != null }
        if (!hasAnyHoles && !intColumnsWidened) {
            if (!infeasible) {
                source.rebounded(bounds)?.let { return it }
            }
            return SourceIntDomains.ofBounds(bounds)
        }
        val domains = Array(numIntVars) { v ->
            val holes = intDomains[v]
            when {
                holes != null -> holes
                isIntClosed(v) && intLower[v] <= intUpper[v] -> IntDomain(intLower[v], intUpper[v], storageSettings)
                else -> source.statedOrNull(v) ?: IntDomain(0L, 0L, storageSettings)
            }
        }
        return SourceIntDomains.ofDomains(domains, shared = true, modelBounds = bounds)
    }

    internal fun markInfeasible() {
        infeasible = true
    }

    internal fun markIntColumnsModified() {
        intColumnsModified = true
    }

    internal fun restoreInfeasible(value: Boolean) {
        infeasible = value
    }

    internal fun boolFixings(): PropagationResult {
        if (infeasible) return PropagationResult.Implied.EMPTY
        val keys = com.eignex.util.collections.IntArrayList()
        for (v in 0 until numBoolVars) if (boolState[v] != BOOL_UNPINNED) keys.add(v)
        if (keys.isEmpty()) return PropagationResult.Implied.EMPTY
        return PropagationResult.Implied(
            boolKeys = keys.toIntArray(),
            boolValues = BooleanArray(keys.size) { boolState[keys[it]] == BOOL_TRUE },
            intKeys = com.eignex.util.arrays.emptyIntArray(),
            intValues = com.eignex.util.arrays.emptyLongArray(),
        )
    }

    internal fun appendBoolColumns(count: Int): Int {
        require(count >= 0) { "count must be non-negative: $count" }
        val start = numBoolVars
        if (count == 0) return start
        val nextCount = start + count
        resizeBools(nextCount)
        boolColumnsModified = true
        return start
    }

    internal fun shrinkBoolColumns(targetCount: Int, savedModified: Boolean) {
        require(targetCount in 0..numBoolVars) { "invalid target bool count $targetCount (current $numBoolVars)" }
        if (targetCount < numBoolVars) resizeBools(targetCount)
        boolColumnsModified = savedModified
    }

    private fun resizeBools(count: Int) {
        boolState = boolState.copyOf(count)
        initialBoolPins.resize(count)
        consumedInitialBoolPins.resize(count)
        eliminatedBools.resize(count)
        numBoolVars = count
    }

    companion object {
        internal const val BOOL_UNPINNED: Byte = 0
        internal const val BOOL_FALSE: Byte = 1
        internal const val BOOL_TRUE: Byte = 2

        internal fun normalizeZero(value: Double): Double = if (value == 0.0) 0.0 else value

        fun fromProblem(problem: Problem): MatrixColumns {
            val numInts = problem.numIntVars

            val intBounds = problem.intBounds
            val intLo = LongArray(numInts)
            val intHi = LongArray(numInts)
            val openLo = Bits(numInts)
            val openHi = Bits(numInts)
            val domains = arrayOfNulls<IntDomain>(numInts)
            var infeasible = false

            for (v in 0 until numInts) {
                val hasLo = intBounds.hasLower(v)
                val hasHi = intBounds.hasUpper(v)
                if (hasLo) intLo[v] = intBounds.lower(v) else openLo.set(v)
                if (hasHi) intHi[v] = intBounds.upper(v) else openHi.set(v)
                if (hasLo && hasHi && intLo[v] > intHi[v]) {
                    infeasible = true
                    continue
                }
                val declared = problem.intDomainOrNull(v) ?: continue
                if (intLo[v] > declared.max || intHi[v] < declared.min) {
                    infeasible = true
                    continue
                }
                var clipped = declared
                if (intLo[v] > clipped.min) clipped = clipped.withMinAtLeast(intLo[v])
                if (intHi[v] < clipped.min) {
                    infeasible = true
                    continue
                }
                if (intHi[v] < clipped.max) clipped = clipped.withMaxAtMost(intHi[v])
                intLo[v] = clipped.min
                intHi[v] = clipped.max
                if (clipped.holeCount > 0L) domains[v] = clipped
            }

            return assemble(problem, intLo, intHi, openLo, openHi, domains, infeasible)
        }

        private fun assemble(
            problem: Problem,
            intLower: LongArray,
            intUpper: LongArray,
            openIntLower: Bits,
            openIntUpper: Bits,
            intDomains: Array<IntDomain?>,
            infeasible: Boolean,
            boolState: ByteArray = ByteArray(problem.numBoolVars),
            initialBoolPins: DynamicBits = DynamicBits(problem.numBoolVars).apply { resize(problem.numBoolVars) },
            baseBoolPinCount: Int = 0,
        ): MatrixColumns {
            val realLower = DoubleArray(problem.numRealVars) { normalizeZero(problem.realLower[it]) }
            val realUpper = DoubleArray(problem.numRealVars) { normalizeZero(problem.realUpper[it]) }
            val realsMeet = meetCrossedReals(problem.semantics, realLower, realUpper)
            return MatrixColumns(
                numBoolVars = problem.numBoolVars,
                numIntVars = problem.numIntVars,
                numRealVars = problem.numRealVars,
                semantics = problem.semantics,
                storageSettings = problem.settings.storage,
                boolState = boolState,
                initialBoolPins = initialBoolPins,
                intLower = intLower,
                intUpper = intUpper,
                openIntLower = openIntLower,
                openIntUpper = openIntUpper,
                intDomains = intDomains,
                realLower = realLower,
                realUpper = realUpper,
                baseBoolPinCount = baseBoolPinCount,
                infeasibleOnLoad = infeasible || !realsMeet,
            )
        }

        // Moves each real column whose bounds cross within the feasibility tolerance to a point inside both relaxed
        // bounds. False when some column admits no value.
        private fun meetCrossedReals(
            semantics: EffectiveSourceSemantics,
            lower: DoubleArray,
            upper: DoubleArray,
        ): Boolean {
            val tolerance = semantics.effective.feasibilityTolerance?.takeIf { semantics.relaxesRows(lower.size) }
            val absTol = tolerance?.absolute?.toDouble() ?: 0.0
            val relTol = tolerance?.relative?.toDouble() ?: 0.0
            var feasible = true
            for (r in lower.indices) {
                val lo = lower[r]
                val hi = upper[r]
                if (lo.isNaN() || hi.isNaN() || lo == Double.POSITIVE_INFINITY || hi == Double.NEGATIVE_INFINITY) {
                    feasible = false
                } else if (lo > hi) {
                    val feasLo = if (lo.isFinite()) lo - maxOf(absTol, relTol * abs(lo)) else lo
                    val feasHi = if (hi.isFinite()) hi + maxOf(absTol, relTol * abs(hi)) else hi
                    if (feasLo <= feasHi) {
                        val mid = normalizeZero((0.5 * feasLo + 0.5 * feasHi).coerceIn(feasLo, feasHi))
                        lower[r] = mid
                        upper[r] = mid
                    } else {
                        feasible = false
                    }
                }
            }
            return feasible
        }

        fun fromBakedProblem(problem: BakedProblem): MatrixColumns {
            val numBools = problem.numBoolVars
            val numInts = problem.numIntVars

            val rootDomains = problem.rootIntDomainsInPlace
            val intLo = LongArray(numInts) { rootDomains[it].min }
            val intHi = LongArray(numInts) { rootDomains[it].max }
            val openLo = Bits(numInts)
            val openHi = Bits(numInts)
            val domains = Array<IntDomain?>(numInts) { v ->
                val d = rootDomains[v]
                if (d.holeCount > 0L) d else null
            }

            val boolState = ByteArray(numBools)
            val initialBoolPins = DynamicBits(numBools).apply { resize(numBools) }
            var baseBoolPinCount = 0
            val implied = problem.rootDeductions as? PropagationResult.Implied
            if (implied != null) {
                for (i in implied.boolKeys.indices) {
                    val v = implied.boolKeys[i]
                    if (v in 0 until numBools) {
                        if (boolState[v] == BOOL_UNPINNED) baseBoolPinCount++
                        boolState[v] = if (implied.boolValues[i]) BOOL_TRUE else BOOL_FALSE
                        initialBoolPins.set(v)
                    }
                }
            }

            return assemble(
                problem, intLo, intHi, openLo, openHi, domains, infeasible = false,
                boolState, initialBoolPins, baseBoolPinCount,
            )
        }
    }
}
