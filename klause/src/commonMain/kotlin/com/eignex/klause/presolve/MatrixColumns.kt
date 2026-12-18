package com.eignex.klause.presolve

import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.util.collections.Bits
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
    private var initialBoolPins: Bits,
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

    private var consumedInitialBoolPins: Bits = Bits(numBoolVars)
    private var eliminatedBools: Bits = Bits(numBoolVars)

    internal fun boundSlack(bound: Double): Double {
        if (!relaxesRows || !bound.isFinite()) return 0.0
        return maxOf(absTolerance, relTolerance * abs(bound))
    }

    internal fun rowSlack(bound: Double, activityMagnitude: Double): Double {
        if (!relaxesRows) return 0.0
        val scale = maxOf(if (bound.isFinite()) abs(bound) else 0.0, activityMagnitude)
        return maxOf(absTolerance, relTolerance * scale)
    }

    fun isBoolPinned(v: Int): Boolean = boolState[v] != BOOL_UNPINNED

    fun boolValueOrNull(v: Int): Boolean? = when (boolState[v]) {
        BOOL_FALSE -> false
        BOOL_TRUE -> true
        else -> null
    }

    fun isInitiallyPinnedBool(v: Int): Boolean = initialBoolPins[v]

    fun isNewlyPinnedBool(v: Int): Boolean = boolState[v] != BOOL_UNPINNED && !initialBoolPins[v]

    fun isInitialBoolPinConsumed(v: Int): Boolean = consumedInitialBoolPins[v]

    fun isBoolEliminated(v: Int): Boolean = eliminatedBools[v]

    fun markInitialBoolPinConsumed(v: Int, journal: MatrixUndoJournal? = null) {
        if (v !in 0 until numBoolVars || !initialBoolPins[v] || consumedInitialBoolPins[v]) return
        journal?.recordBoolPinFlags(v, consumedInitialBoolPins[v], eliminatedBools[v])
        consumedInitialBoolPins.set(v)
    }

    fun markBoolEliminated(v: Int, journal: MatrixUndoJournal? = null) {
        if (v !in 0 until numBoolVars || eliminatedBools[v]) return
        journal?.recordBoolPinFlags(v, consumedInitialBoolPins[v], eliminatedBools[v])
        eliminatedBools.set(v)
    }

    internal fun restoreBoolPinFlags(v: Int, consumed: Boolean, eliminated: Boolean) {
        if (consumed) consumedInitialBoolPins.set(v) else consumedInitialBoolPins.clear(v)
        if (eliminated) eliminatedBools.set(v) else eliminatedBools.clear(v)
    }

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
        journal?.recordBool(v, existing, initialBoolPins[v], newBoolPinCount, boolColumnsModified, infeasible)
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

    fun tightenIntLower(v: Int, newLower: Long, journal: MatrixUndoJournal? = null): Boolean {
        if (!openIntLower[v] && newLower <= intLower[v]) return false
        journal?.recordInt(
            v, intLower[v], intUpper[v], openIntLower[v], openIntUpper[v],
            intDomains[v], intColumnsModified, intColumnsWidened, infeasible,
        )
        if (!openIntUpper[v] && newLower > intUpper[v]) {
            openIntLower.clear(v)
            intLower[v] = newLower
            intDomains[v] = null
            infeasible = true
            intColumnsModified = true
            return true
        }
        val domain = intDomains[v]
        if (domain != null) {
            if (newLower > domain.max) {
                openIntLower.clear(v)
                intLower[v] = newLower
                intDomains[v] = null
                infeasible = true
                intColumnsModified = true
                return true
            }
            val narrowed = domain.withMinAtLeast(newLower)
            if (!openIntUpper[v] && narrowed.min > intUpper[v]) {
                openIntLower.clear(v)
                intLower[v] = narrowed.min
                intDomains[v] = null
                infeasible = true
                intColumnsModified = true
                return true
            }
            openIntLower.clear(v)
            intLower[v] = narrowed.min
            intDomains[v] = if (narrowed.holeCount > 0L) narrowed else null
        } else {
            openIntLower.clear(v)
            intLower[v] = newLower
        }
        intColumnsModified = true
        return true
    }

    fun tightenIntUpper(v: Int, newUpper: Long, journal: MatrixUndoJournal? = null): Boolean {
        if (!openIntUpper[v] && newUpper >= intUpper[v]) return false
        journal?.recordInt(
            v, intLower[v], intUpper[v], openIntLower[v], openIntUpper[v],
            intDomains[v], intColumnsModified, intColumnsWidened, infeasible,
        )
        if (!openIntLower[v] && newUpper < intLower[v]) {
            openIntUpper.clear(v)
            intUpper[v] = newUpper
            intDomains[v] = null
            infeasible = true
            intColumnsModified = true
            return true
        }
        val domain = intDomains[v]
        if (domain != null) {
            if (newUpper < domain.min) {
                openIntUpper.clear(v)
                intUpper[v] = newUpper
                intDomains[v] = null
                infeasible = true
                intColumnsModified = true
                return true
            }
            val narrowed = domain.withMaxAtMost(newUpper)
            if (!openIntLower[v] && narrowed.max < intLower[v]) {
                openIntUpper.clear(v)
                intUpper[v] = narrowed.max
                intDomains[v] = null
                infeasible = true
                intColumnsModified = true
                return true
            }
            openIntUpper.clear(v)
            intUpper[v] = narrowed.max
            intDomains[v] = if (narrowed.holeCount > 0L) narrowed else null
        } else {
            openIntUpper.clear(v)
            intUpper[v] = newUpper
        }
        intColumnsModified = true
        return true
    }

    fun excludeIntValue(v: Int, value: Long, journal: MatrixUndoJournal? = null): IntExcludeResult {
        if (!openIntLower[v] && value < intLower[v]) return IntExcludeResult.ALREADY_EXCLUDED
        if (!openIntUpper[v] && value > intUpper[v]) return IntExcludeResult.ALREADY_EXCLUDED
        if (!openIntLower[v] && value == intLower[v]) {
            if (!openIntUpper[v] && intLower[v] == intUpper[v]) {
                journal?.recordInt(
                    v, intLower[v], intUpper[v], openIntLower[v], openIntUpper[v],
                    intDomains[v], intColumnsModified, intColumnsWidened, infeasible,
                )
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
        journal?.recordInt(
            v, intLower[v], intUpper[v], openIntLower[v], openIntUpper[v],
            intDomains[v], intColumnsModified, intColumnsWidened, infeasible,
        )
        if (domain.isFixed) {
            intDomains[v] = null
            infeasible = true
            intColumnsModified = true
            return IntExcludeResult.INFEASIBLE
        }
        val narrowed = domain.excludeValue(value)
        intLower[v] = narrowed.min
        intUpper[v] = narrowed.max
        intDomains[v] = if (narrowed.holeCount > 0L) narrowed else null
        intColumnsModified = true
        return IntExcludeResult.EXCLUDED
    }

    fun excludeIntValues(v: Int, values: LongArray, journal: MatrixUndoJournal? = null): IntExcludeResult {
        if (values.isEmpty()) return IntExcludeResult.ALREADY_EXCLUDED
        if (openIntLower[v] || openIntUpper[v]) return IntExcludeResult.RETAIN_OPEN_INTERIOR
        val domain = intDomains[v] ?: IntDomain(intLower[v], intUpper[v], storageSettings)
        val narrowed = domain.excludeValues(values)
        if (narrowed == null) {
            journal?.recordInt(
                v, intLower[v], intUpper[v], openIntLower[v], openIntUpper[v],
                intDomains[v], intColumnsModified, intColumnsWidened, infeasible,
            )
            intDomains[v] = null
            infeasible = true
            intColumnsModified = true
            return IntExcludeResult.INFEASIBLE
        }
        if (narrowed === domain || (narrowed.min == domain.min && narrowed.max == domain.max &&
                narrowed.holeCount == domain.holeCount)
        ) {
            return IntExcludeResult.ALREADY_EXCLUDED
        }
        journal?.recordInt(
            v, intLower[v], intUpper[v], openIntLower[v], openIntUpper[v],
            intDomains[v], intColumnsModified, intColumnsWidened, infeasible,
        )
        intLower[v] = narrowed.min
        intUpper[v] = narrowed.max
        intDomains[v] = if (narrowed.holeCount > 0L) narrowed else null
        intColumnsModified = true
        return IntExcludeResult.EXCLUDED
    }

    internal fun syncFiniteIntDomain(v: Int, domain: IntDomain, journal: MatrixUndoJournal? = null): Boolean {
        val current = intDomains[v]
        if (!openIntLower[v] && !openIntUpper[v] && intLower[v] == domain.min && intUpper[v] == domain.max) {
            val curHoles = current?.holeCount ?: 0L
            if (curHoles == domain.holeCount && (curHoles == 0L || current == domain)) return false
        }
        journal?.recordInt(
            v, intLower[v], intUpper[v], openIntLower[v], openIntUpper[v],
            intDomains[v], intColumnsModified, intColumnsWidened, infeasible,
        )
        openIntLower.clear(v)
        openIntUpper.clear(v)
        intLower[v] = domain.min
        intUpper[v] = domain.max
        intDomains[v] = if (domain.holeCount > 0L) domain else null
        intColumnsModified = true
        return true
    }

    fun widenIntDomain(v: Int, newLower: Long, newUpper: Long, journal: MatrixUndoJournal? = null): Boolean {
        if (!openIntLower[v] && !openIntUpper[v] &&
            intLower[v] == newLower && intUpper[v] == newUpper && intDomains[v] == null
        ) {
            return false
        }
        journal?.recordInt(
            v, intLower[v], intUpper[v], openIntLower[v], openIntUpper[v],
            intDomains[v], intColumnsModified, intColumnsWidened, infeasible,
        )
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

    fun hasRealLower(r: Int): Boolean = realLower[r].isFinite()

    fun hasRealUpper(r: Int): Boolean = realUpper[r].isFinite()

    fun isRealFixed(r: Int): Boolean = realLower[r].isFinite() && realLower[r] == realUpper[r]

    fun tightenRealLower(r: Int, value: Double, journal: MatrixUndoJournal? = null): Boolean {
        if (value.isNaN() || value == Double.NEGATIVE_INFINITY) return false
        val normalized = normalizeZero(value)
        val currentLower = realLower[r]
        if (normalized <= currentLower) return false
        val currentUpper = realUpper[r]
        journal?.recordReal(r, currentLower, currentUpper, realColumnsModified, infeasible)
        if (normalized == Double.POSITIVE_INFINITY) {
            infeasible = true
            realColumnsModified = true
            return true
        }
        if (normalized > currentUpper) {
            if (relaxesRows) {
                val prevFeasLo = if (currentLower.isFinite()) {
                    currentLower - boundSlack(currentLower)
                } else {
                    Double.NEGATIVE_INFINITY
                }
                val feasLo = maxOf(prevFeasLo, normalized - boundSlack(normalized))
                val feasHi = currentUpper + boundSlack(currentUpper)
                if (feasLo <= feasHi) {
                    val mid = normalizeZero((0.5 * feasLo + 0.5 * feasHi).coerceIn(feasLo, feasHi))
                    if (currentLower == mid && currentUpper == mid) return false
                    realLower[r] = mid
                    realUpper[r] = mid
                    realColumnsModified = true
                    return true
                }
            }
            realLower[r] = normalized
            infeasible = true
            realColumnsModified = true
            return true
        }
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
        journal?.recordReal(r, currentLower, currentUpper, realColumnsModified, infeasible)
        if (normalized == Double.NEGATIVE_INFINITY) {
            infeasible = true
            realColumnsModified = true
            return true
        }
        if (normalized < currentLower) {
            if (relaxesRows) {
                val feasLo = currentLower - boundSlack(currentLower)
                val prevFeasHi = if (currentUpper.isFinite()) {
                    currentUpper + boundSlack(currentUpper)
                } else {
                    Double.POSITIVE_INFINITY
                }
                val feasHi = minOf(prevFeasHi, normalized + boundSlack(normalized))
                if (feasLo <= feasHi) {
                    val mid = normalizeZero((0.5 * feasLo + 0.5 * feasHi).coerceIn(feasLo, feasHi))
                    if (currentLower == mid && currentUpper == mid) return false
                    realLower[r] = mid
                    realUpper[r] = mid
                    realColumnsModified = true
                    return true
                }
            }
            realUpper[r] = normalized
            infeasible = true
            realColumnsModified = true
            return true
        }
        realUpper[r] = normalized
        realColumnsModified = true
        return true
    }

    fun asColumnRanges(): ColumnRanges = object : ColumnRanges {
        override fun isClosed(v: Int): Boolean = isIntClosed(v)
        override fun hasLower(v: Int): Boolean = hasIntLower(v)
        override fun hasUpper(v: Int): Boolean = hasIntUpper(v)
        override fun min(v: Int): Long = intLower(v)
        override fun max(v: Int): Long = intUpper(v)
        override fun domainOrNull(v: Int): IntDomain? = closedIntDomainOrNull(v)
        override fun hasHoles(v: Int): Boolean = intDomains[v] != null
    }

    internal fun restoreBool(
        v: Int,
        state: Byte,
        wasInitial: Boolean,
        pinCount: Int,
        modified: Boolean,
        wasInfeasible: Boolean,
    ) {
        boolState[v] = state
        if (wasInitial) initialBoolPins.set(v) else initialBoolPins.clear(v)
        newBoolPinCount = pinCount
        boolColumnsModified = modified
        infeasible = wasInfeasible
    }

    internal fun restoreInt(
        v: Int,
        lo: Long,
        hi: Long,
        wasOpenLo: Boolean,
        wasOpenHi: Boolean,
        domain: IntDomain?,
        modified: Boolean,
        widened: Boolean,
        wasInfeasible: Boolean,
    ) {
        intLower[v] = lo
        intUpper[v] = hi
        if (wasOpenLo) openIntLower.set(v) else openIntLower.clear(v)
        if (wasOpenHi) openIntUpper.set(v) else openIntUpper.clear(v)
        intDomains[v] = domain
        intColumnsModified = modified
        intColumnsWidened = widened
        infeasible = wasInfeasible
    }

    internal fun restoreReal(
        r: Int,
        lo: Double,
        hi: Double,
        modified: Boolean,
        wasInfeasible: Boolean,
    ) {
        realLower[r] = lo
        realUpper[r] = hi
        realColumnsModified = modified
        infeasible = wasInfeasible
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

    internal fun restoreInfeasibleFlag(value: Boolean) {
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
        boolState = boolState.copyOf(nextCount)
        val nextPins = Bits(nextCount)
        val nextConsumed = Bits(nextCount)
        val nextEliminated = Bits(nextCount)
        for (b in 0 until start) {
            if (initialBoolPins[b]) nextPins.set(b)
            if (consumedInitialBoolPins[b]) nextConsumed.set(b)
            if (eliminatedBools[b]) nextEliminated.set(b)
        }
        initialBoolPins = nextPins
        consumedInitialBoolPins = nextConsumed
        eliminatedBools = nextEliminated
        numBoolVars = nextCount
        boolColumnsModified = true
        return start
    }

    internal fun shrinkBoolColumns(targetCount: Int, savedModified: Boolean) {
        require(targetCount in 0..numBoolVars) { "invalid target bool count $targetCount (current $numBoolVars)" }
        if (targetCount < numBoolVars) {
            boolState = boolState.copyOf(targetCount)
            val nextPins = Bits(targetCount)
            val nextConsumed = Bits(targetCount)
            val nextEliminated = Bits(targetCount)
            for (b in 0 until targetCount) {
                if (initialBoolPins[b]) nextPins.set(b)
                if (consumedInitialBoolPins[b]) nextConsumed.set(b)
                if (eliminatedBools[b]) nextEliminated.set(b)
            }
            initialBoolPins = nextPins
            consumedInitialBoolPins = nextConsumed
            eliminatedBools = nextEliminated
            numBoolVars = targetCount
        }
        boolColumnsModified = savedModified
    }

    companion object {
        internal const val BOOL_UNPINNED: Byte = 0
        internal const val BOOL_FALSE: Byte = 1
        internal const val BOOL_TRUE: Byte = 2

        internal fun normalizeZero(value: Double): Double = if (value == 0.0) 0.0 else value

        fun fromProblem(problem: Problem): MatrixColumns {
            val numBools = problem.numBoolVars
            val numInts = problem.numIntVars
            val numReals = problem.numRealVars
            val semantics = problem.semantics
            val relaxes = semantics.relaxesRows(numReals)
            val absTol = if (relaxes) semantics.effective.feasibilityTolerance?.absolute?.toDouble() ?: 0.0 else 0.0
            val relTol = if (relaxes) semantics.effective.feasibilityTolerance?.relative?.toDouble() ?: 0.0 else 0.0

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

            val rLo = DoubleArray(numReals) { normalizeZero(problem.realLower[it]) }
            val rHi = DoubleArray(numReals) { normalizeZero(problem.realUpper[it]) }
            for (r in 0 until numReals) {
                val lo = rLo[r]
                val hi = rHi[r]
                if (lo.isNaN() || hi.isNaN() || lo == Double.POSITIVE_INFINITY || hi == Double.NEGATIVE_INFINITY) {
                    infeasible = true
                } else if (lo > hi) {
                    if (relaxes) {
                        val sLo = if (lo.isFinite()) maxOf(absTol, relTol * abs(lo)) else 0.0
                        val sHi = if (hi.isFinite()) maxOf(absTol, relTol * abs(hi)) else 0.0
                        val feasLo = lo - sLo
                        val feasHi = hi + sHi
                        if (feasLo <= feasHi) {
                            val mid = normalizeZero((0.5 * feasLo + 0.5 * feasHi).coerceIn(feasLo, feasHi))
                            rLo[r] = mid
                            rHi[r] = mid
                        } else {
                            infeasible = true
                        }
                    } else {
                        infeasible = true
                    }
                }
            }

            return MatrixColumns(
                numBoolVars = numBools,
                numIntVars = numInts,
                numRealVars = numReals,
                semantics = semantics,
                storageSettings = problem.settings.storage,
                boolState = ByteArray(numBools),
                initialBoolPins = Bits(numBools),
                intLower = intLo,
                intUpper = intHi,
                openIntLower = openLo,
                openIntUpper = openHi,
                intDomains = domains,
                realLower = rLo,
                realUpper = rHi,
                baseBoolPinCount = 0,
                infeasibleOnLoad = infeasible,
            )
        }

        fun fromBakedProblem(problem: BakedProblem): MatrixColumns {
            val numBools = problem.numBoolVars
            val numInts = problem.numIntVars
            val numReals = problem.numRealVars
            val semantics = problem.semantics
            val relaxes = semantics.relaxesRows(numReals)
            val absTol = if (relaxes) semantics.effective.feasibilityTolerance?.absolute?.toDouble() ?: 0.0 else 0.0
            val relTol = if (relaxes) semantics.effective.feasibilityTolerance?.relative?.toDouble() ?: 0.0 else 0.0

            val rootDomains = problem.rootIntDomainsInPlace
            val intLo = LongArray(numInts) { rootDomains[it].min }
            val intHi = LongArray(numInts) { rootDomains[it].max }
            val openLo = Bits(numInts)
            val openHi = Bits(numInts)
            val domains = Array<IntDomain?>(numInts) { v ->
                val d = rootDomains[v]
                if (d.holeCount > 0L) d else null
            }
            var infeasible = false

            val boolState = ByteArray(numBools)
            val initialBoolPins = Bits(numBools)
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

            val rLo = DoubleArray(numReals) { normalizeZero(problem.realLower[it]) }
            val rHi = DoubleArray(numReals) { normalizeZero(problem.realUpper[it]) }
            for (r in 0 until numReals) {
                val lo = rLo[r]
                val hi = rHi[r]
                if (lo.isNaN() || hi.isNaN() || lo == Double.POSITIVE_INFINITY || hi == Double.NEGATIVE_INFINITY) {
                    infeasible = true
                } else if (lo > hi) {
                    if (relaxes) {
                        val sLo = if (lo.isFinite()) maxOf(absTol, relTol * abs(lo)) else 0.0
                        val sHi = if (hi.isFinite()) maxOf(absTol, relTol * abs(hi)) else 0.0
                        val feasLo = lo - sLo
                        val feasHi = hi + sHi
                        if (feasLo <= feasHi) {
                            val mid = normalizeZero((0.5 * feasLo + 0.5 * feasHi).coerceIn(feasLo, feasHi))
                            rLo[r] = mid
                            rHi[r] = mid
                        } else {
                            infeasible = true
                        }
                    } else {
                        infeasible = true
                    }
                }
            }

            return MatrixColumns(
                numBoolVars = numBools,
                numIntVars = numInts,
                numRealVars = numReals,
                semantics = semantics,
                storageSettings = problem.settings.storage,
                boolState = boolState,
                initialBoolPins = initialBoolPins,
                intLower = intLo,
                intUpper = intHi,
                openIntLower = openLo,
                openIntUpper = openHi,
                intDomains = domains,
                realLower = rLo,
                realUpper = rHi,
                baseBoolPinCount = baseBoolPinCount,
                infeasibleOnLoad = infeasible,
            )
        }
    }
}
