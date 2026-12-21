package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.ReifiedCardinalityPropagator
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.IndexedPresolveClausePropagator
import com.eignex.klause.factor.global.AffineMatchingScratch
import com.eignex.klause.factor.global.internals.ReginDirtyScratch
import com.eignex.klause.factor.global.internals.ReginGraphScratch
import com.eignex.klause.factor.global.internals.ReginTarjanScratch
import com.eignex.klause.factor.scheduling.internals.SchedulingScratch
import com.eignex.klause.factor.scheduling.internals.SchedulingSortScratch
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.difference.DifferenceSystem
import com.eignex.klause.util.ContiguousColumnPromotion
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PagedByteColumn
import com.eignex.klause.util.ScanMeter
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.klause.util.StopPolling
import com.eignex.klause.util.monotonicNanos
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.Bits
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap

internal const val NO_CARVE: Long = Long.MIN_VALUE

// Lit ids are non-negative, so -1 is a safe sentinel; the watcher always fires.
internal const val NO_BLOCKER: Int = -1

// Power of two minus one so the poll gate is a single `and`.
private const val CANCEL_POLL_MASK: Int = 1023

// Fires a runToFixpoint must exceed before its cancellation poll engages, so only a runaway fixpoint (an O(span)
// bound crawl) pays for it. A multiple of CANCEL_POLL_MASK + 1 so the aligned poll lands on it. A floor counts
// fires while a deadline is spent in work, so atom-allocating fires can overrun it; BacktrackParams has a per-run
// override.
internal const val PROPAGATION_CANCEL_FLOOR: Int = 1 shl 20

/**
 * Mutable working state passed to [Propagator.propagate]: pinned bools, tightened int domains and a decision level
 * per pinned variable. Decisions bump the level; implied pins inherit the deepest level among the variables the
 * firing factor reads. On contradiction, the failing factor's levels become
 * [PropagationResult.Unsat.conflictLevels].
 */
class PropagationState private constructor(
    /** Propagation-engine projection of the problem being propagated. */
    val projection: PropagationProblem,
    assumptions: Assumptions,
    // Supports mid-life factors appended and tombstoned between presolve rounds, with the int-event machinery
    // forced live. A search state never adds presolve factors.
    internal val incremental: Boolean = false,
    // Runs propagation through `NativeSatState` when the problem is eligible, leaving the general watch indices
    // unregistered.
    internal val nativeSat: Boolean = false,
    // Ignored on problems with integer variables: order-literal atoms have no PB reason.
    internal val pbLearning: Boolean = false,
    prepared: PropagationBuffers?,
    oneShotRoot: Boolean = false,
    reserveEmptyWatchPositions: Boolean = true,
    rebindable: Boolean = false,
) {
    constructor(
        projection: PropagationProblem,
        assumptions: Assumptions,
        incremental: Boolean = false,
        nativeSat: Boolean = false,
        pbLearning: Boolean = false,
    ) : this(projection, assumptions, incremental, nativeSat, pbLearning, null)
    constructor(
        problem: Problem,
        assumptions: Assumptions,
        incremental: Boolean = false,
        nativeSat: Boolean = false,
        pbLearning: Boolean = false,
    ) : this(PropagationProblem(problem), assumptions, incremental, nativeSat, pbLearning)

    /** Immutable model data addressed by this state. */
    val problem: Problem get() = projection.problem

    internal var cumulativeUnarySubsets: Boolean = false

    private val usesNativeSat = nativeSat && projection.isNativeSatEligible
    private val nativeVariablePromotion = if (usesNativeSat && !oneShotRoot) {
        ContiguousColumnPromotion { copyWork ->
            if (copyWork > workLimit - work) false
            else {
                work += copyWork
                true
            }
        }
    } else null

    private val compactRootBools: Boolean
    internal val keepsBoolPinOrder: Boolean
    private val baseBinaryClauseCount: Int
    private val rootQueued: DynamicBits?

    init {
        val provider = projection.selection?.providers?.propagation ?: BuiltInPropagationProjectionProvider
        var compact = oneShotRoot && provider === BuiltInPropagationProjectionProvider
        var binaries = 0
        var scansPinOrder = false
        if (prepared == null) {
            for (factor in problem.factors) {
                if (factor is Clause && factor.literals.size == 2) binaries++
                // Custom propagators can read or mutate the public metadata arrays during a fire.
                if (compact && factor is Propagator) compact = false
                if (compact && factor is DifferenceSystem) scansPinOrder = true
            }
        }
        compactRootBools = compact
        val compactQueue = compact && !usesNativeSat && problem.numIntVars == 0 && problem.numRealVars == 0
        rootQueued = if (compactQueue || projection.clausalPresolve) DynamicBits(problem.numFactors) else null
        keepsBoolPinOrder = !compactQueue || scansPinOrder
        baseBinaryClauseCount = prepared?.binaryClauseCount ?: binaries
    }

    // `boolValueBits` holds the value when `boolAssigned` is set; packed bits are denser than `Array<Boolean?>`.
    internal val boolAssigned: Bits = prepared?.boolAssigned ?: (Bits(problem.numBoolVars))
    internal val boolValueBits: Bits = prepared?.boolValueBits ?: (Bits(problem.numBoolVars))

    // Native BCP reads one byte per lookup instead of testing two packed bitsets. All pin and
    // undo writes mirror the canonical bits: 0 is open, 1 is false, and 2 is true.
    internal val nativeBoolTruth = when {
        usesNativeSat -> PagedByteColumn(problem.numBoolVars, nativeVariablePromotion)
        projection.mixedClauseWatches -> PagedByteColumn(problem.numBoolVars)
        else -> null
    }

    internal var hasDirectBoolWrites: Boolean = false
        private set

    internal fun clearBoolValue(v: Int) {
        boolAssigned.clear(v)
        nativeBoolTruth?.set(v, 0)
    }

    /** Indexable view of the Boolean assignment: reads `null` when unassigned, and writing `null` unassigns. */
    inner class BoolView {
        /** Number of Boolean variables. */
        val size: Int get() = problem.numBoolVars

        /** Valid Boolean variable id range. */
        val indices: IntRange get() = 0 until problem.numBoolVars

        /** Current value of bool `v`, or null if unassigned. */
        operator fun get(v: Int): Boolean? = if (boolAssigned.get(v)) boolValueBits.get(v) else null

        /** Assign bool `v` to [value], or null to unassign. */
        operator fun set(v: Int, value: Boolean?) {
            hasDirectBoolWrites = true
            if (value == null) {
                clearBoolValue(v)
                return
            }
            if (value) boolValueBits.set(v) else boolValueBits.clear(v)
            boolAssigned.set(v)
            nativeBoolTruth?.set(v, (if (value) 2 else 1).toByte())
        }
    }

    /** Read/write view over the current Boolean assignment. */
    val boolValues: BoolView = BoolView()

    private val bakedRoot = problem as? BakedProblem

    internal val bakedRootUnsat: PropagationResult.Unsat? =
        bakedRoot?.settledRootDeductions as? PropagationResult.Unsat

    /** Whether the root declarations and the initial assumptions could both be installed. */
    var seeded: Boolean = !(prepared?.rootDomainsRefuted ?: bakedRoot?.rootDomainsRefuted ?: false) &&
        bakedRootUnsat == null
        private set

    /**
     * The root domains this state was seeded from, read by propagators for a variable's original bounds. A
     * [BakedProblem] hands over its folded array, so seeding a state per probe costs no copy.
     */
    val rootDomains: Array<IntDomain> =
        prepared?.rootDomains ?: bakedRoot?.foldedIntDomains ?: RootIntDomainReader(problem).let { reader ->
            Array(problem.numIntVars, reader::domain).also { seeded = !reader.refuted }
        }

    /** Per-int current domain (copy of [rootDomains], narrowed as propagation proceeds). */
    val intDomains: Array<IntDomain> = prepared?.intDomains ?: (Array(problem.numIntVars) { rootDomains[it] })

    // Primitive ring buffers avoid autoboxing on every push and poll.
    private val growBoolBuffers = compactRootBools || usesNativeSat || projection.clausalPresolve
    internal val dirtyBools: IntArrayDeque =
        prepared?.dirtyBools ?: IntArrayDeque(
            initialCapacity = if (growBoolBuffers) 8 else problem.numBoolVars.coerceAtLeast(8),
        )
    internal val dirtyInts: IntArrayDeque =
        prepared?.dirtyInts ?: (IntArrayDeque(initialCapacity = problem.numIntVars.coerceAtLeast(8)))

    internal val intEvents: IntEventMachinery = prepared?.intEvents ?: (IntEventMachinery(projection, incremental))

    // At a one-shot Boolean root the initial FIFO prefix is contiguous. Only subsequent wakes need queue slots.
    private var rootInitialNext = 0
    private var rootInitialEnd = 0
    private val rootInitialPending: Boolean get() = rootInitialNext < rootInitialEnd

    internal val propQueue: IntArrayDeque =
        prepared?.propQueue ?: IntArrayDeque(
            initialCapacity = if (usesNativeSat || rootQueued != null) 8 else problem.numFactors.coerceAtLeast(8),
        )

    // Retained states reset the queue per pin by bumping `propGen`.
    private var propStamp: IntArray = prepared?.propStamp ?: IntArray(
        if (usesNativeSat || rootQueued != null) 8 else problem.numFactors.coerceAtLeast(8),
    )
    private val splitPropStamps =
        prepared != null && !usesNativeSat && problem.numIntVars == 0 && problem.numRealVars == 0
    private var appendedPropStamps = emptyIntArray()
    internal val propagationQueueStampCapacityBytes: Long
        get() = (propStamp.size.toLong() + appendedPropStamps.size) * Int.SIZE_BYTES
    private var propGen: Int = 0
    internal var propagationSchedule: PropagationSchedule? = null

    private fun propBegin(factorCount: Int) {
        val queued = rootQueued
        if (queued == null) {
            beginPropStamps(factorCount)
        } else {
            queued.clear()
            queued.resize(factorCount)
            rootInitialNext = 0
            rootInitialEnd = 0
        }
        propQueue.clear()
        propagationSchedule?.begin()
    }

    private fun beginPropStamps(factorCount: Int) {
        if (propStamp.size < factorCount) {
            if (splitPropStamps) {
                val additional = factorCount - propStamp.size
                if (additional > appendedPropStamps.size) {
                    // This fixpoint starts a new generation, so the appended stamps need no copy.
                    appendedPropStamps = IntArray(maxOf(8, additional, appendedPropStamps.size * 2))
                }
            } else {
                var n = propStamp.size
                while (n < factorCount) n *= 2
                propStamp = propStamp.copyOf(n)
            }
        }
        if (propGen == Int.MAX_VALUE) {
            propStamp.fill(0)
            appendedPropStamps.fill(0)
            propGen = 0
        }
        propGen++
    }

    private fun propStampAt(fid: Int): Int =
        if (fid < propStamp.size) propStamp[fid] else appendedPropStamps[fid - propStamp.size]

    private fun setPropStamp(fid: Int, generation: Int) {
        if (fid < propStamp.size) propStamp[fid] = generation
        else appendedPropStamps[fid - propStamp.size] = generation
    }

    private fun factorQueued(fid: Int): Boolean {
        val queued = rootQueued ?: return propStampAt(fid) == propGen
        return (fid >= rootInitialNext && fid < rootInitialEnd) || queued[fid]
    }

    internal fun propEnq(fid: Int) {
        if (nativeBaseClauseAt(fid)) return
        if (retiredLearnedFactor(fid)) {
            work++
            return
        }
        if (!factorQueued(fid)) {
            val queued = rootQueued
            if (queued == null) setPropStamp(fid, propGen) else queued.set(fid)
            propQueue.addLast(fid)
        }
    }

    private val nativeBoolLevels = if (usesNativeSat &&
        (!compactRootBools || !assumptions.isEmpty || !assumptions.deductions.isEmpty)
    ) PagedPropagationInts(problem.numBoolVars, -1, nativeVariablePromotion) else null
    private val boolLevels = prepared?.boolLevel
        ?: if (usesNativeSat || (compactRootBools && assumptions.isEmpty && assumptions.deductions.isEmpty)) null
        else IntArray(problem.numBoolVars) { -1 }

    /** Decision level when each bool was first pinned (-1 = unpinned). */
    val boolLevel: IntArray get() = nativeBoolLevels?.materialize() ?: checkNotNull(boolLevels)

    internal fun boolLevelAt(variable: Int): Int =
        nativeBoolLevels?.get(variable) ?: boolLevels?.get(variable) ?: if (boolAssignedAt(variable)) 0 else -1

    /** Deepest decision level contributing to this int var's current domain (-1 = untouched). */
    val intLevel: IntArray = prepared?.intLevel ?: (IntArray(problem.numIntVars) { -1 })

    // Level at which the current lower (resp. upper) bound was established; `intLevel` is the max of the two.
    // -1 means the bound is still at its root value.
    internal val intMinLevel: IntArray = prepared?.intMinLevel ?: (IntArray(problem.numIntVars) { -1 })
    internal val intMaxLevel: IntArray = prepared?.intMaxLevel ?: (IntArray(problem.numIntVars) { -1 })

    // Interior-hole carve history: an eq atom materialized after the carve reads its level and reason here. Bound
    // moves need none, since order literals carry their own.
    internal val holeHistAnt: Array<ArrayList<IntArray?>?> = prepared?.holeHistAnt ?: (arrayOfNulls(problem.numIntVars))

    // Per int var, the undo-log positions of its bound-move records on the current path, oldest first, so a
    // bound's history is searched without walking the whole log. Appended by `logIntChange`, popped as the
    // undo replay passes each record.
    internal val boundMoves: Array<IntArrayList?> = prepared?.boundMoves ?: (arrayOfNulls(problem.numIntVars))

    // The bounds each of those moves started from, parallel to `boundMoves`: a search over a bound's history reads
    // these contiguous values, not the prior-domain snapshot of every record it probes, scattered over the heap.
    internal val boundMovePriorMin: Array<LongArrayList?> =
        prepared?.boundMovePriorMin ?: (arrayOfNulls(problem.numIntVars))
    internal val boundMovePriorMax: Array<LongArrayList?> =
        prepared?.boundMovePriorMax ?: (arrayOfNulls(problem.numIntVars))

    // Built lazy reasons, keyed by their marker array (identity); see `reasonOf`.
    // Diagnostic iteration must visit entries without scanning spare hash-table capacity.
    internal val lazyReasonMemo = LinkedHashMap<IntArray, IntArray?>()
    internal val holeHistVal: Array<LongArrayList?> = prepared?.holeHistVal ?: (arrayOfNulls(problem.numIntVars))
    internal val holeHistIndex: Array<MutableLongIntMap?> = prepared?.holeHistIndex ?: arrayOfNulls(problem.numIntVars)
    internal val holeHistLvl: Array<IntArrayList?> = prepared?.holeHistLvl ?: (arrayOfNulls(problem.numIntVars))

    // The undo-log size when each carve was recorded, so a lazy reason can tell a hole that predates its
    // deduction from one carved after it (`carvedAt`).
    internal val holeHistPos: Array<IntArrayList?> = prepared?.holeHistPos ?: (arrayOfNulls(problem.numIntVars))

    // Untrailed unconditional root carves retain their exact membership and position across every pop.
    internal val rootHoleHist: Array<RootHoleHistory?> = prepared?.rootHoleHist ?: arrayOfNulls(problem.numIntVars)
    internal var survivorRestrictionHistory: MutableMap<Int, RevRef<SurvivorRestrictionHistory?>>? = null

    // Per Boolean variable, the undo-log size when its current pin was logged, so a lazy reason can tell a pin
    // that predates its deduction from a later one (`boolPinnedAt`). Meaningful only while the variable is pinned.
    private val nativeBoolPinPositions = if (usesNativeSat && !compactRootBools) {
        PagedPropagationInts(problem.numBoolVars, promotion = nativeVariablePromotion)
    } else null
    private val boolPinPositions =
        prepared?.boolPinPos ?: if (compactRootBools || usesNativeSat) null else IntArray(problem.numBoolVars)

    internal fun boolPinPositionAt(variable: Int): Int =
        nativeBoolPinPositions?.get(variable) ?: boolPinPositions?.get(variable) ?: 0

    internal fun recordBoolPinPosition(variable: Int, position: Int) {
        nativeBoolPinPositions?.set(variable, position) ?: checkNotNull(boolPinPositions).set(variable, position)
    }

    // Index `lvl-1` holds a bool var id or `numBoolVars + intVar`.
    internal val levelToDecisionVar: IntArrayList =
        IntArrayList()

    /** Number of decisions pushed so far. Equals the maximum level. */
    val numDecisions: Int get() = levelToDecisionVar.size

    private var atomReasonScratch: ReasonScratch? = null

    /**
     * Bound-atom antecedents for a constraint-wide reason over [vars]: `¬[v ≥ d.min]` for each lower bound
     * tightened past the root, likewise for upper bounds. Per-bound atoms give 1UIP and minimization finer
     * resolution than the Boolean union they would unfold to. `null` when no bound is tightened, a level-0 leaf.
     */
    fun composeIntVarAtomAntecedents(vars: IntArray): IntArray? = composeBounds(vars.size) { vars[it] }

    internal fun composeIntVarAtomAntecedents(vars: IntArrayList): IntArray? = composeBounds(vars.size) { vars[it] }

    internal fun composeIntVarAtomAntecedents(v: Int): IntArray? {
        val d = intDomains[v]
        val root = rootDomains[v]
        val lower = d.min > root.min
        val upper = d.max < root.max
        return when {
            lower && upper -> intArrayOf(Lit.make(atomVarGe(v, d.min), false), Lit.make(atomVarLe(v, d.max), false))
            lower -> intArrayOf(Lit.make(atomVarGe(v, d.min), false))
            upper -> intArrayOf(Lit.make(atomVarLe(v, d.max), false))
            else -> null
        }
    }

    internal fun composeIntVarAtomAntecedents(first: Int, second: Int): IntArray? {
        if (first == second) return composeIntVarAtomAntecedents(first)
        val out = retainedAtomScratch().literals
        out.clear()
        appendBounds(first, out)
        appendBounds(second, out)
        return if (out.isEmpty()) null else out.toIntArray()
    }

    private fun retainedAtomScratch(): ReasonScratch =
        atomReasonScratch ?: ReasonScratch().also { atomReasonScratch = it }

    private inline fun composeBounds(count: Int, variableAt: (Int) -> Int): IntArray? {
        if (count == 0) return null
        if (count == 1) return composeIntVarAtomAntecedents(variableAt(0))
        if (count == 2) return composeIntVarAtomAntecedents(variableAt(0), variableAt(1))
        val scratch = if (count > RETAINED_REASON_TERMS) ReasonScratch() else retainedAtomScratch()
        val seen = scratch.resetSeen(count)
        val out = scratch.literals
        out.clear()
        for (index in 0 until count) appendBounds(variableAt(index), out, seen)
        // Stored explanations outlive subsequent calls on this state.
        return if (out.isEmpty()) null else out.toIntArray()
    }

    private fun appendBounds(v: Int, out: IntArrayList, seen: IntHashSet? = null) {
        val d = intDomains[v]
        val root = rootDomains[v]
        val lower = d.min > root.min
        val upper = d.max < root.max
        if (!lower && !upper) return
        // A variable contributes the same endpoints on every visit. Keep first-occurrence order.
        if (seen != null && !seen.add(v)) return
        if (lower) out.add(Lit.make(atomVarGe(v, d.min), false))
        if (upper) out.add(Lit.make(atomVarLe(v, d.max), false))
    }

    internal var currentLevel: Int = 0
        set(value) {
            field = value
            deferredLevelClause = null
        }

    // An atom-literal clause's level is a scan of its literals, and most of its fires only check or move a watch,
    // so the driver leaves it to `settleClauseLevel`: the clause calls it before it pins or fails, while the state
    // is still the one it fired on. Until then `currentLevel` holds the live decision count, an upper bound.
    private var deferredLevelClause: IntArray? = null

    internal fun forgetDeferredClause(literals: IntArray) {
        if (deferredLevelClause === literals) deferredLevelClause = null
    }

    internal fun settleClauseLevel(literals: IntArray) {
        if (deferredLevelClause === literals) currentLevel = maxLevelForClause(literals)
    }

    @Suppress("DoubleMutabilityForCollection") // lazily allocated on conflict
    internal var conflictLevels: IntArray? = null

    private val nativeBoolReasons = if (usesNativeSat && !compactRootBools) {
        PagedPropagationInts(problem.numBoolVars, -1, nativeVariablePromotion)
    } else null
    private val boolReasons = prepared?.boolReason
        ?: if (compactRootBools || usesNativeSat) null else IntArray(problem.numBoolVars) { -1 }
    private val rootBoolReasons = if (compactRootBools) RootBoolReasons(problem.numBoolVars) else null

    /** Factor that most recently forced each bool, `-1` for a decision or assumption. */
    val boolReason: IntArray get() = nativeBoolReasons?.materialize() ?: checkNotNull(boolReasons)

    internal fun boolReasonAt(variable: Int): Int =
        nativeBoolReasons?.get(variable) ?: boolReasons?.get(variable) ?: rootBoolReasons?.get(variable) ?: -1

    internal val boolReasonScanWork: Long
        get() = nativeBoolReasons?.scanWork ?: checkNotNull(boolReasons).size.toLong()

    internal fun forEachBoolReasonPage(visit: () -> Unit, action: (IntArray) -> Unit) {
        nativeBoolReasons?.forEachStoredPage(visit) { _, page -> action(page) } ?: action(checkNotNull(boolReasons))
    }

    internal fun remapNativeBoolReasons(remap: IntArray) {
        val reasons = checkNotNull(nativeBoolReasons)
        reasons.forEachStoredPage({ work++ }) { start, page ->
            for (offset in page.indices) {
                work++
                val factor = page[offset]
                if (factor >= baseFactorCount) {
                    val index = remap.getOrElse(factor - baseFactorCount) { -1 }
                    reasons[start + offset] = if (index >= 0) baseFactorCount + index else -1
                }
            }
        }
    }

    internal fun boolReasonIndexMemory(sample: SharingMemoryObservation): Long {
        nativeBoolTruth?.observeContiguous(sample)
        nativeBoolLevels?.observeContiguous(sample)
        nativeBoolReasons?.sharingMemory(sample)
        nativeBoolPinPositions?.sharingMemory(sample)
        for (array in listOfNotNull(boolReasons, boolPinPositions)) {
            sample.owned(array, array.size.toLong() * Int.SIZE_BYTES, true)
        }
        return (nativeBoolReasons?.primitiveBytes ?: (boolReasons?.size?.toLong() ?: 0L) * Int.SIZE_BYTES) +
            (nativeBoolPinPositions?.primitiveBytes ?: (boolPinPositions?.size?.toLong() ?: 0L) * Int.SIZE_BYTES)
    }

    /** Factor that most recently tightened this int var's lower bound, `-1` for a decision or the initial domain. */
    val intMinReason: IntArray = prepared?.intMinReason ?: (IntArray(problem.numIntVars) { -1 })

    /** Mirror of [intMinReason] for the upper bound. */
    val intMaxReason: IntArray = prepared?.intMaxReason ?: (IntArray(problem.numIntVars) { -1 })

    internal var integerRowLearning = false
    internal var integerRowAdmission = true
    internal var integerRowReuse = true
    internal var mixedIntegerBlockFastPath = false
    internal var integerRowsDerived = 0L
    internal var integerRowModelBlockSkips = 0L
    internal var integerRowMixedModelBlockSkips = 0L
    internal var integerRowProbeSkips = 0L
    internal var integerRowAdmissionsDeclined = 0L
    internal var integerRowAnalysisWork = 0L
    internal var integerRowMinimumRejections = 0L
    internal var integerRowRetainedSeedUses = 0L
    internal var integerRowRetainedEndpointUses = 0L
    internal var integerRowAttachmentWork = 0L
    internal var integerRowPropagationWork = 0L
    internal var integerRowPostInitialFires = 0L
    internal var integerRowPostInitialUsefulFires = 0L
    internal var integerRowFirstSubtreeExits = 0L
    internal var integerRowFirstSiblingWakeSkips = 0L
    internal val integerRowDeclines = LongArray(IntegerLearningDecline.entries.size)
    internal var integerRowsUnusable = 0L
    internal var analysisArithmeticSeeds = 0L
    internal var analysisFactorSeeds = 0L
    internal var analysisClauseSeeds = 0L
    internal var analysisDecisionSeeds = 0L
    internal var modelBlockDiscards = 0L
    internal var modelBlockBackjumpDiscards = 0L
    internal var pbDerivationsAttempted = 0L
    internal var pbDerivations = 0L
    internal var pbDeclinesFailed = 0L
    internal var pbDeclinesOverflow = 0L
    internal var pbDeclinesResource = 0L
    internal var subtreeIntegerRowIndex = -1
    internal var expiredSubtreeIntegerRowIndex = -1
    internal var arithmeticLearningLimits = ArithmeticLearningLimits()
    internal var arithmeticLearningTrace: ArithmeticLearningTrace? = null
        get() = field?.takeIf { it.accepting || it.collectDeclines }
    internal var integerLearningTrailAtLevel: ((Int) -> Int?)? = null

    // -1 between factor invocations, so decisions and seed pins record reason -1.
    internal var currentFactor: Int = -1

    // Factor-forced assignments only; decisions and seed pins do not count.
    internal var propagations: Long = 0L

    internal var work: Long = 0L
    internal var workLimit: Long = Long.MAX_VALUE
    internal var preparationIndexWork: Long = 0L
    private var borrowedNativeWatchSeed = false

    internal fun preparationStatistics(): Map<String, Long> = buildMap {
        if (preparationIndexWork != 0L) put("propagationPreparationIndexWork", preparationIndexWork)
        if (nativeBaseClauses != null) put("propagationMixedClauseSessions", 1L)
        if (borrowedNativeWatchSeed) put("propagationBorrowedWatchSeeds", 1L)
    }
    internal val finiteWork = FinitePropagationWork()
    internal var finiteMutationInterruptible = false
    internal var finiteMaintenanceActive = false
    internal var pendingFiniteMutation: FiniteDomainCompletion? = null
    internal var propagationNanos: Long = 0L

    // Sticky, since the deadline is monotone. The engine returns `BudgetCapped` rather than reading the partial
    // fixpoint as a solved leaf, which would be an unsound SAT.
    internal var runCancelled: Boolean = false

    // Overridable so a test can force the runaway-fixpoint path without a million-fire propagation.
    internal var cancelFloor: Int = PROPAGATION_CANCEL_FLOOR

    // Factors directly implicated in a contradiction; `extractConflictFactors` walks back from them. Reused and
    // primitive because the conflict path is hot.
    internal val conflictSeedFactors: IntHashSet = IntHashSet()

    internal val levelScratch: IntHashSet = IntHashSet()

    internal val conflictFactorScratch = ConflictFactorScratch()

    internal var sharedCpPremiseStack: SharedCpPremiseStack? = null

    internal var linearBoundReasonScratch: LinearBoundReasonScratch? = null

    internal var affineDistinctGraph: ReginGraphScratch? = null

    internal var affineMatchingScratch: AffineMatchingScratch? = null

    internal var reginValueRows: Array<IntArray> = emptyArray()

    internal var reginDirtyScratch: ReginDirtyScratch? = null

    internal var reginTarjanScratch: ReginTarjanScratch? = null

    internal var schedulingScratch: SchedulingScratch? = null

    private var activeIndexScratch: IntArrayList? = null

    // A single propagation pass borrows these indices. Explanations must own their witnesses.
    internal fun activeIndices(maxCount: Int): IntArrayList {
        // Retain at most 64 KiB of indices. Sparse scans grow only as positions qualify.
        if (maxCount > 16_384) return IntArrayList()
        val indices = activeIndexScratch ?: IntArrayList().also { activeIndexScratch = it }
        indices.clear()
        return indices
    }

    private var elementExclusionScratch: LongArrayList? = null

    // Only bounded domain walks borrow this list. Trail entries and lazy reasons own their arrays.
    internal fun elementExclusions(): LongArrayList {
        val values = elementExclusionScratch ?: LongArrayList().also { elementExclusionScratch = it }
        values.clear()
        return values
    }

    internal var schedulingSortScratch: SchedulingSortScratch? = null

    // Reuse scratch when building pseudo-Boolean reasons that a consumer will read.
    internal val pbAntecedentSeen: IntHashSet = IntHashSet()
    internal val pbAntecedentBuf: IntArrayList = IntArrayList()

    // Var whose pin a decision tried to contradict, -1 when none. Lets the analyzer learn from a
    // decision-vs-prior-pin conflict instead of backtracking chronologically.
    internal var lastDecisionConflictVar: Int = -1

    // Failure clauses or premise variables are private to the state and independent of incremental payloads.
    private val propagatorFailureStore = lazy(LazyThreadSafetyMode.NONE) { mutableMapOf<Propagator, IntArray?>() }
    internal val propagatorFailures: MutableMap<Propagator, IntArray?> by propagatorFailureStore

    // Retained DivMod cells have a state-wide allowance; replaced payloads reuse their reservation.
    // Tombstoning may leave unused reservation, which only weakens subsequent cache admission.
    internal var divModSupportCells: Int = 0

    internal var mddPathWeightCells: Int = 0

    internal fun clearPropagatorFailures() {
        if (propagatorFailureStore.isInitialized()) propagatorFailures.clear()
    }

    // Per-factor mutable scratch. Its drift across snapshot / restore is intentional: advisory
    // watch state self-corrects on each fire, avoiding snapshot copies of level-aware state.

    private class PayloadOwner(var values: ArrayList<Any?>)
    private val payloadOwner: PayloadOwner by lazy(LazyThreadSafetyMode.NONE) {
        PayloadOwner(prepared?.refPayloadStore ?: ArrayList<Any?>(problem.numFactors).apply {
            repeat(problem.numFactors) { add(null) }
        })
    }
    internal var refPayloadStore: ArrayList<Any?>
        get() = payloadOwner.values
        set(value) {
            payloadOwner.values = value
        }

    // Lets `mark` visit only snapshottable slots instead of every factor per pin. They belong to static factors,
    // so their ids never move under learned-clause forgetting.
    internal val snapshottableIndices: IntHashSet = IntHashSet()

    /** Per-factor mutable payload slots; writes go through this view so snapshottable payloads stay tracked. */
    val refPayload: MutableList<Any?> by lazy(LazyThreadSafetyMode.NONE) {
        object : AbstractMutableList<Any?>() {
            override val size: Int
                get() = if (!incremental && nativeEngine == null) baseFactorCount + learned.size
                else refPayloadStore.size
            override fun get(index: Int): Any? =
                if (!incremental && index >= baseFactorCount && nativeEngine == null) {
                    learned.store.payload(index - baseFactorCount)
                } else refPayloadStore[index]
            override fun add(index: Int, element: Any?) {
                refPayloadStore.add(index, element)
            }
            override fun removeAt(index: Int): Any? = refPayloadStore.removeAt(index)
            override fun set(index: Int, element: Any?): Any? {
                if (index !in 0 until size) throw IndexOutOfBoundsException("factor payload $index outside $size")
                if (element is SnapshottablePayload) {
                    snapshottableIndices.add(
                        index,
                    )
                } else {
                    snapshottableIndices.remove(index)
                }
                return if (!incremental && index >= baseFactorCount && nativeEngine == null) {
                    learned.store.setPayload(index - baseFactorCount, element)
                } else refPayloadStore.set(index, element)
            }
        }
    }

    internal val learned: LearnedClauseDb = LearnedClauseDb(
        binaryClauseCount = baseBinaryClauseCount,
        initializeRows = !usesNativeSat && !incremental,
        rowOwner = this,
    )
    internal val selectedRetirements = LearnedRetirementRequests()
    internal var nextLearnedAdmissionKey = 0L

    // The native SAT lane does not use CP propagators or occurrence indices. Keep their tables
    // deferred so a clause-only state does not retain both representations of every factor.
    internal val baseFactors: Array<out Propagator> by lazy(LazyThreadSafetyMode.NONE) { projection.enginePropagators }
    internal val baseFactorCount: Int = problem.factors.size

    private val nonBoolWatcherOcc: Array<IntArray> by lazy(LazyThreadSafetyMode.NONE) {
        projection.nonBoolWatcherBoolOccurrences
    }
    private val rootBoolWakeOccurrences = if (oneShotRoot) lazy(LazyThreadSafetyMode.NONE) {
        RootBoolWakeOccurrences(problem, baseFactors)
    } else null

    // At an all-factor root, every base factor beyond the dequeue frontier is already pending.
    private var rootWakeThrough = Int.MAX_VALUE
    private var rootWakeScan: ScanMeter? = null
    private val nonIntEventWatcherOcc: Array<IntArray> by lazy(LazyThreadSafetyMode.NONE) {
        projection.nonIntEventWatcherIntOccurrences
    }

    internal val learnedClauses: List<LearnedPropagator> get() = learned.initializedStore ?: emptyList()

    /** True iff any binary clause is known — the gate for binary-resolution minimization. */
    val hasBinaryClauses: Boolean get() = learned.binaryClauseCount > 0

    internal val midlife: MidlifeFactors = MidlifeFactors()

    /** Base, learned and mid-life factor count; size per-factor engine scratch by it, not `problem.numFactors`. */
    val totalFactorCount: Int get() = problem.numFactors + learned.size + midlife.store.size

    private val watchIndex = lazy(LazyThreadSafetyMode.NONE) {
        prepared?.watches ?: BoolWatcherIndex(
            problem.numBoolVars, baseFactorCount = baseFactorCount,
            compactRoot = oneShotRoot || projection.clausalPresolve,
            presolveSeed = if (projection.clausalPresolve) PresolveClauseWatchSeed.create(problem) else null,
        )
    }
    internal val watches: BoolWatcherIndex get() = watchIndex.value
    internal val initializedWatches: BoolWatcherIndex?
        get() = if (watchIndex.isInitialized()) watchIndex.value else null

    private val nativeBoolPremises = if (usesNativeSat && !compactRootBools) {
        NativeBoolAntecedents(problem.numBoolVars, nativeVariablePromotion)
    } else null
    private val boolPremises = prepared?.boolAntecedents
        ?: if (compactRootBools || usesNativeSat) null else arrayOfNulls<IntArray>(problem.numBoolVars)

    internal val needsBoolPinAntecedents: Boolean
        get() = nativeBoolPremises != null || boolPremises != null

    /**
     * Reasons for implied Boolean pins, as eager antecedent literals or [lazyReason] markers. Null denotes a
     * decision, assumption or deduction with no recorded reason, a leaf in conflict analysis.
     */
    val boolAntecedents: Array<IntArray?> get() = nativeBoolPremises?.materialize() ?: checkNotNull(boolPremises)

    internal fun boolAntecedentsAt(variable: Int): IntArray? =
        nativeBoolPremises?.get(variable) ?: boolPremises?.get(variable)

    internal fun forEachBoolAntecedent(visit: () -> Unit, action: (IntArray?) -> Unit) {
        nativeBoolPremises?.forEach(visit, action) ?: boolPremises?.forEach(action)
    }

    internal fun boolAntecedentMemory(sample: SharingMemoryObservation) {
        nativeBoolPremises?.sharingMemory(sample)
        boolPremises?.let { sample.ownedReferences(it, it.size.toLong(), true) }
    }

    internal fun recordBoolPinMetadata(variable: Int, level: Int, antecedents: IntArray?) {
        nativeBoolLevels?.set(variable, level) ?: boolLevels?.set(variable, level)
        nativeBoolReasons?.set(variable, currentFactor) ?: boolReasons?.set(variable, currentFactor)
        rootBoolReasons?.set(variable, currentFactor)
        nativeBoolPremises?.set(variable, antecedents) ?: boolPremises?.set(variable, antecedents)
    }

    internal fun clearBoolPinMetadata(variable: Int) {
        nativeBoolLevels?.set(variable, -1) ?: checkNotNull(boolLevels).set(variable, -1)
        nativeBoolReasons?.set(variable, -1) ?: checkNotNull(boolReasons).set(variable, -1)
        nativeBoolPinPositions?.set(variable, 0)
        nativeBoolPremises?.set(variable, null) ?: checkNotNull(boolPremises).set(variable, null)
    }

    /**
     * Literals that forced the current lower bound of `intDomains[v]`; null when none were recorded, which
     * conflict analysis treats as a leaf. The int-side mirror of [boolAntecedents].
     */
    val intMinAntecedents: Array<IntArray?> = prepared?.intMinAntecedents ?: (arrayOfNulls(problem.numIntVars))

    /** Mirror of [intMinAntecedents] for the upper-bound side. */
    val intMaxAntecedents: Array<IntArray?> = prepared?.intMaxAntecedents ?: (arrayOfNulls(problem.numIntVars))

    internal val atoms: AtomStore = prepared?.atoms ?: (AtomStore(problem.numIntVars))

    // Registered by `flushPendingChanneling` at a safe boundary, never mid-analysis where allocAtom also fires.
    internal val pendingChanneling: ArrayList<IntArray> = ArrayList()

    /** Allocate or look up the atom `[intVar ≥ threshold]` and return its virtual variable id, for [Lit.make]. */
    fun atomVarGe(intVar: Int, threshold: Long): Int = allocAtom(intVar, kind = AtomKind.GE, threshold = threshold)

    /** Allocate or look up the atom `[intVar ≤ threshold]`. */
    fun atomVarLe(intVar: Int, threshold: Long): Int = allocAtom(intVar, kind = AtomKind.LE, threshold = threshold)

    /** Allocate or look up the atom `[intVar = value]`; its negative literal encodes `[intVar ≠ value]`. */
    fun atomVarEq(intVar: Int, value: Long): Int = allocAtom(intVar, kind = AtomKind.EQ, threshold = value)

    /** True iff bool [v] is assigned; a box-free alternative to `boolValues[v]`, paired with [boolValueAt]. */
    fun boolAssignedAt(v: Int): Boolean = boolAssigned.get(v)

    /** Stored value of bool [v]; meaningful only when [boolAssignedAt] is true. */
    fun boolValueAt(v: Int): Boolean = boolValueBits.get(v)

    /** Truth of a bool or atom literal, `null` when undetermined. */
    fun litTruth(lit: Int): Boolean? = readLitTruth(lit, atomWork = 1L)

    internal fun watchedLitTruth(lit: Int): Boolean? = readLitTruth(lit, atomWork = 2L)

    private fun readLitTruth(lit: Int, atomWork: Long): Boolean? {
        val v = Lit.variable(lit)
        val numBoolVars = problem.numBoolVars
        val raw = if (v < numBoolVars) {
            work++
            boolValues[v]
        } else {
            work += atomWork
            atomCurrentTruth(v - numBoolVars)
        }
        if (raw == null) return null
        return Lit.evaluate(lit, raw)
    }

    /** True iff [lit] is currently `true`; false when undetermined. Bool literals read the packed bits unboxed. */
    fun litTrue(lit: Int): Boolean = hasLiteralTruth(lit, expected = true)

    /** True iff [lit] is currently `false`; false when undetermined. */
    fun litFalse(lit: Int): Boolean = hasLiteralTruth(lit, expected = false)

    private fun hasLiteralTruth(lit: Int, expected: Boolean): Boolean {
        val v = Lit.variable(lit)
        val numBoolVars = problem.numBoolVars
        val raw = Lit.isPositive(lit) == expected
        if (v < numBoolVars) {
            work++
            return boolAssigned.get(v) && boolValueBits.get(v) == raw
        }
        work += 2L
        return atomCurrentTruth(v - numBoolVars) == raw
    }

    /** Assign [lit] true, recording [antecedents] (the forcing clause's other literals); false on conflict. */
    fun pinLit(lit: Int, antecedents: IntArray? = null): Boolean {
        val v = Lit.variable(lit)
        val pos = Lit.isPositive(lit)
        if (v < problem.numBoolVars) return pinBoolImpl(v, pos, antecedents)
        return pinAtomLit(atomIdOf(v), pos, antecedents)
    }

    // A forcing clause records itself as the atom's reason, so conflict analysis resolves through real clauses.
    internal fun pinAtomLit(atomId: Int, newT: Boolean, antecedents: IntArray?): Boolean {
        val target = if (newT) 1 else 2
        val cur = atoms.truth[atomId]
        if (cur == target) return true // already established on this path
        val intVar = atoms.intVar[atomId]
        val k = atoms.threshold[atomId]
        val kind = atoms.kind[atomId]
        // The negation of a universal bound has no representable endpoint.
        if (!newT && ((kind == AtomKind.GE && k == Long.MIN_VALUE) || (kind == AtomKind.LE && k == Long.MAX_VALUE))) {
            recordConflictLevels(0, currentLevel)
            seedConflictFactor(currentFactor)
            return false
        }
        // The stored 0 is a cache miss, not proof of being unassigned: an entailed atom materialized after its
        // bound crossed also reads 0, and re-stamping it here would mis-date it and corrupt 1UIP's levels. Stamp
        // only when the domain does not decide the literal; otherwise the reconcile is a no-op or conflicts.
        if (cur == 0 && atomTruthOf(intVar, kind, k) == null) {
            // Recorded before the reconcile, so the narrowing's `wakeAtom` finds the truth set and keeps this
            // clause as the reason.
            recordAtomTruthChange(atomId)
            boolPinOrder.add(problem.numBoolVars + atomId)
            atoms.truth[atomId] = target
            atoms.lvl[atomId] = currentLevel
            atoms.ant[atomId] = antecedents
            // No wake here: the reconcile's own `wakeAtom` fires the watchers. Waking twice would let channeling
            // clauses re-pin adjacent same-var atoms out of order, a coupling 1UIP resolves into an unsound nogood.
        }
        return when (kind) {
            AtomKind.GE -> if (newT) {
                tightenIntMinImpl(intVar, k, antecedents) // [v ≥ k] true → v.min ≥ k
            } else {
                tightenIntMaxImpl(intVar, k - 1, antecedents) // [v ≥ k] false → v ≤ k-1
            }

            AtomKind.LE -> if (newT) {
                tightenIntMaxImpl(intVar, k, antecedents) // [v ≤ k] true → v.max ≤ k
            } else {
                tightenIntMinImpl(intVar, k + 1, antecedents) // [v ≤ k] false → v ≥ k+1
            }

            AtomKind.EQ -> if (newT) {
                tightenIntMinImpl(intVar, k, antecedents) && // [v = k] true → v = k
                    tightenIntMaxImpl(intVar, k, antecedents)
            } else {
                excludeIntValueImpl(intVar, k, antecedents) // [v = k] false → v ≠ k
            }
        }
    }

    // Bool pins and atom establishments in pin order; 1UIP resolves against the most recently pinned variable.
    internal val boolPinOrder = IntArrayList(
        initialCapacity = if (growBoolBuffers) 8 else problem.numBoolVars.coerceAtLeast(8),
    )

    /** Called with each variable [undoTo] unassigns; null when unsubscribed. */
    var unassignListener: ((Int) -> Unit)? = null
    internal var retractingListener: ((Int) -> Unit)? = null

    internal val undo: UndoLog = UndoLog(
        pagedBool = problem.numIntVars == 0 && problem.numRealVars == 0,
    )

    // Shared by marks taken with no live payload; read-only.
    internal val emptyPayloads: MutableIntObjectMap<SnapshottablePayload> = MutableIntObjectMap(1)

    // Created on the first conflict; its scratch persists across conflicts.
    internal val conflictAnalyzer: ConflictAnalyzer by lazy(LazyThreadSafetyMode.NONE) { ConflictAnalyzer(this) }

    /** When false, mutators skip undo-log recording, so one-shot propagation and the bake fixpoint pay nothing. */
    var undoLogging: Boolean = false

    // Incremental bool part of the trivial objective lower bound: `Σ_b contribution(b)` with
    // `contribution(b) = pinned ? (value ? w : 0) : min(w, 0)`. Pinning only raises it, so it lives on the
    // reversible trail instead of an O(numBoolVars) rescan per node; the integer part stays the caller's scan.
    private var objBoolWeights: LongArray? = null
    private var objBoolBaseConst: Long = 0L
    private var objBoolPenalty: RevLong? = null

    internal val objectiveBoolBoundInstalled: Boolean get() = objBoolWeights != null

    // A no-op unless no decisions are retained and it is not yet installed; the baseline sums contributions that
    // cannot be undone. Returns false when it declined (not at root, or overflow), so the caller rescans.
    internal fun installObjectiveBoolBound(weights: LongArray): Boolean {
        if (objBoolWeights != null) return true
        if (levelToDecisionVar.size != 0) return false
        var base = 0L
        val nb = minOf(problem.numBoolVars, weights.size)
        for (b in 0 until nb) {
            val w = weights[b]
            if (w == 0L) continue
            val contribution = when {
                boolValueBits.get(b) && boolAssigned.get(b) -> w
                boolAssigned.get(b) -> 0L
                w < 0L -> w
                else -> 0L
            }
            val next = base + contribution
            if (((base xor next) and (contribution xor next)) < 0L) return false // overflow ⇒ decline
            base = next
        }
        objBoolBaseConst = base
        objBoolPenalty = RevLong(this, 0L)
        objBoolWeights = weights
        return true
    }

    // The penalty `value ? max(w,0) : max(−w,0)` is never negative; the reversible cell restores it on backtrack.
    internal fun bumpObjectiveBoolBound(v: Int, value: Boolean) {
        val weights = objBoolWeights ?: return
        if (v >= weights.size) return
        val w = weights[v]
        if (w == 0L) return
        val penalty = if (value) (if (w > 0L) w else 0L) else (if (w < 0L) -w else 0L)
        if (penalty != 0L) objBoolPenalty?.let { it.set(it.value + penalty) }
    }

    // Excludes the objective constant and integer terms; valid only once installed.
    internal fun objectiveBoolLowerBound(): Long = objBoolBaseConst + (objBoolPenalty?.value ?: 0L)

    /** Current undo-log size; [PropagationSession] diffs a push by the variables mutated since a position. */
    val undoTop: Int get() = undo.size

    // Declared after `boolPinOrder`, which the native lane reads.
    internal val nativeEngine: NativeSatState? =
        if (usesNativeSat) NativeSatState(this) else null

    internal var nativeBaseClauses: NativeSatState? = null
        private set

    internal fun nativeBaseClauseAt(fid: Int): Boolean = nativeBaseClauses != null &&
        fid in 0 until baseFactorCount && baseFactors[fid] === IndexedPresolveClausePropagator

    // Seed reason stashed on a native conflict, so 1UIP needs no factor lookup.
    internal var nativeConflictReason: IntArray? = null

    // Per-session GaussianXor components attached during root inprocessing.
    internal var attachedParities: ArrayList<AttachedParity>? = null
        private set

    internal fun setAttachedParities(parities: List<GaussianXor>) {
        if (parities.isEmpty()) {
            attachedParities = null
            return
        }
        val list = ArrayList<AttachedParity>(parities.size)
        for (parity in parities) list.add(AttachedParity(parity))
        attachedParities = list
    }

    internal fun clearAttachedParities() {
        attachedParities = null
    }

    init {
        // The native lane owns its watches and skips general base-factor registration.
        if (prepared == null && nativeEngine == null) {
            val seedWork = if (projection.clausalPresolve) watches.presolveSeedWork else null
            if (seedWork != null) {
                preparationIndexWork += seedWork
            } else {
                for (fid in 0 until problem.numFactors) {
                    val propagator = if (projection.clausalPresolve) IndexedPresolveClausePropagator
                    else projection.enginePropagators[fid]
                    registerFactor(fid, propagator, preparation = true)
                }
                val reserveForAppends = !oneShotRoot && (reserveEmptyWatchPositions || baseFactorCount > 0)
                if (reserveForAppends || initializedWatches != null) reserveWatchPositions()
            }
        }
    }

    internal companion object {
        fun forSession(
            projection: PropagationProblem,
            assumptions: Assumptions,
            nativeSat: Boolean,
            pbLearning: Boolean,
            rebindable: Boolean,
        ): PropagationState = PropagationState(
            projection, assumptions, nativeSat = nativeSat, pbLearning = pbLearning,
            prepared = null, rebindable = rebindable,
        )

        fun root(projection: PropagationProblem, assumptions: Assumptions): PropagationState =
            PropagationState(projection, assumptions, nativeSat = true, prepared = null, oneShotRoot = true)

        fun pointCheck(projection: PropagationProblem, assumptions: Assumptions): PropagationState =
            PropagationState(projection, assumptions, nativeSat = true, prepared = null,
                reserveEmptyWatchPositions = false)

        fun preparation(
            projection: PropagationProblem,
            pbLearning: Boolean,
            mixedClauses: MixedClausePreparation? = null,
            nativeWatchProjection: PropagationProblem? = null,
        ): Iterator<PropagationState?> = sequence {
            var buffers: PropagationBuffers? = null
            for (next in PropagationBuffers.preparation(projection)) {
                if (next != null) buffers = next
                yield(null)
            }
            val state = PropagationState(projection, Assumptions.None, false, false, pbLearning, checkNotNull(buffers))
            yield(null)
            if (projection.mixedClauseWatches) {
                val visits = checkNotNull(mixedClauses)
                val problem = projection.problem
                val borrowed = nativeWatchProjection?.let {
                    visits.visit()
                    it.readyNativeWatchSeed(problem)
                }
                var seed = borrowed
                if (seed == null) {
                    for (next in NativeWatchSeed.prepareMixed(problem.factors, 2 * problem.numBoolVars, visits)) {
                        if (next != null) seed = next
                        yield(null)
                    }
                }
                var positions: NativeBaseWatchPositions? = null
                for (next in NativeBaseWatchPositions.prepareMixed(problem.factors, visits)) {
                    if (next != null) positions = next
                    yield(null)
                }
                state.nativeBaseClauses = NativeSatState(state, checkNotNull(positions), checkNotNull(seed))
                state.borrowedNativeWatchSeed = borrowed != null
                yield(null)
            }
            var visits = 0
            for (fid in projection.enginePropagators.indices) {
                val propagator = projection.enginePropagators[fid]
                val watchers = propagator.initialBoolWatchers
                if (watchers != null) {
                    val blockers = propagator.initialBoolWatcherBlockers
                    for (i in watchers.indices) {
                        state.installLitWatch(watchers[i], fid, blockers?.getOrNull(i) ?: NO_BLOCKER,
                            preparation = true)
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
                    }
                }
                if (state.intEvents.deltaOn && propagator.consumesIntEventDelta) {
                    state.intEvents.dirtyVars[fid] = IntArrayList()
                    state.intEvents.dirtyMark[fid] = IntHashSet()
                }
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
            }
            state.reserveWatchPositions()
            state.preparationIndexWork += mixedClauses?.work ?: 0L
            state.work += mixedClauses?.work ?: 0L
            yield(state)
        }.iterator()
    }

    private fun reserveWatchPositions() {
        if (problem.numBoolVars > 0) preparationIndexWork += watches.pos.reserve(baseFactorCount, 8)
    }

    // Shared by construction and by an incremental session registering a factor mid-run.
    private fun registerFactor(fid: Int, propagator: Propagator, preparation: Boolean = false) {
        if (propagator === IndexedPresolveClausePropagator) {
            val literals = IndexedPresolveClausePropagator.literalsAt(this, fid)
            installLitWatch(literals[0], fid, if (literals.size == 1) NO_BLOCKER else literals[1], preparation)
            if (literals.size > 1) installLitWatch(literals[1], fid, literals[0], preparation)
            return
        }
        val watchers = propagator.initialBoolWatchers
        if (watchers != null) {
            val blockers = propagator.initialBoolWatcherBlockers
            for (i in watchers.indices) {
                installLitWatch(watchers[i], fid, blockers?.getOrNull(i) ?: NO_BLOCKER, preparation)
            }
        }
        // Base factors' int-event subscriptions are prebuilt into the CSR at `IntEventMachinery`
        // construction; only mid-life factors (fid past the base count) subscribe here, into the overflow.
        if (intEvents.on && fid >= baseFactorCount) {
            propagator.initialIntEventWatches?.let { events ->
                for (packed in events) work += intEvents.subscribeMidlife(packed, fid)
            }
        }
        if (intEvents.deltaOn && propagator.consumesIntEventDelta) {
            intEvents.dirtyVars[fid] = IntArrayList()
            intEvents.dirtyMark[fid] = IntHashSet()
        }
    }

    internal fun factorAliveAt(fid: Int): Boolean = fid !in midlife.tombstoned

    // Incremental mode only. Does not fire the factor; the session drives a `runToFixpoint` afterwards.
    internal fun addMidlifeFactor(factor: Factor): Int {
        require(incremental) { "mid-life factors require an incremental PropagationState" }
        val provider = projection.selection?.providers?.propagation ?: BuiltInPropagationProjectionProvider
        val prop = if (
            projection.mutablePresolve && factor is Clause && provider === BuiltInPropagationProjectionProvider &&
            factor.boolVars.all { it in 0 until problem.numBoolVars }
        ) {
            IndexedPresolveClausePropagator
        } else {
            factor.propagatorProjection(provider = provider)
        }
        val fid = totalFactorCount
        midlife.store.add(prop)
        midlife.factors.add(factor)
        refPayloadStore.add(null)
        // Grown in lockstep so a mid-life consumer's slot exists before `registerFactor` populates it.
        if (intEvents.deltaOn) {
            intEvents.dirtyVars.add(null)
            intEvents.dirtyMark.add(null)
        }
        if ((prop is ClausePropagator && prop.literals.size == 2) ||
            (prop === IndexedPresolveClausePropagator &&
                IndexedPresolveClausePropagator.literalsAt(this, fid).size == 2)
        ) learned.binaryClauseCount++
        registerFactor(fid, prop)
        registerMidlifeOccurrences(fid, factor, prop)
        return fid
    }

    // The id is retired, never reused: a later add must not inherit a stale payload. The factor's watcher and
    // occurrence entries linger and wake a no-op `NoPropagator`.
    internal fun tombstoneFactor(fid: Int) {
        require(incremental) { "tombstoning requires an incremental PropagationState" }
        if (!midlife.tombstoned.add(fid)) return
        refPayloadStore[fid] = null
    }

    // A factor with per-literal bool watchers is excluded from every bool overlay; on the int side a var is
    // excluded only when the factor subscribes to a typed event on it.
    private fun registerMidlifeOccurrences(fid: Int, factor: Factor, prop: Propagator) {
        if (prop === NoPropagator || prop === IndexedPresolveClausePropagator) return
        if (prop.initialBoolWatchers == null) {
            val occ = midlife.boolOccurrences ?: Array(
                problem.numBoolVars,
            ) { IntArrayList() }.also { midlife.boolOccurrences = it }
            for (v in factor.boolVars) occ[v].add(fid)
        }
        val intVars = factor.intVars
        if (intVars.isNotEmpty()) {
            val watched: IntHashSet? = prop.initialIntEventWatches?.let { ws ->
                IntHashSet(ws.size).apply { for (w in ws) add(IntEvent.intVarOf(w)) }
            }
            val occ = midlife.intOccurrences ?: Array(
                problem.numIntVars,
            ) { IntArrayList() }.also { midlife.intOccurrences = it }
            for (v in intVars) if (watched?.contains(v) != true) occ[v].add(fid)
        }
    }

    init {
        if (prepared == null && seeded) seeded = seedAssumptions(assumptions)
    }

    // Installs Boolean pins carried on [BakedProblem.rootDeductions] that factor propagation alone did not derive
    // (for example failed-literal probing or conditioned roots) as level-0 root facts.
    // Returns 0 when nothing new was pinned, 1 when at least one Boolean was newly pinned, or -1 on conflict.
    internal fun installBakedRootBools(): Int {
        val deductions = bakedRoot?.settledRootDeductions as? PropagationResult.Implied ?: return 0
        val keys = deductions.boolKeys
        if (keys.isEmpty()) return 0
        val values = deductions.boolValues
        val prevLevel = currentLevel
        val prevFactor = currentFactor
        currentLevel = 0
        currentFactor = -1
        var added = false
        try {
            for (i in keys.indices) {
                val v = keys[i]
                val value = values[i]
                if (boolAssigned.get(v)) {
                    if (boolValueBits.get(v) != value) {
                        pinBoolImpl(v, value, antecedents = null)
                        return -1
                    }
                    continue
                }
                if (!pinBoolImpl(v, value, antecedents = null)) return -1
                added = true
            }
        } finally {
            currentLevel = prevLevel
            currentFactor = prevFactor
        }
        return if (added) 1 else 0
    }

    /** Force bool `v` to [value]; returns false on conflict. */
    fun pinBool(v: Int, value: Boolean): Boolean = pinBoolImpl(v, value, antecedents = null)

    /** As [pinBool], recording [antecedents]: literals, false now, that implied the pin. */
    fun pinBool(v: Int, value: Boolean, antecedents: IntArray?): Boolean = pinBoolImpl(v, value, antecedents)

    /** Raise int `v`'s lower bound to [lo]; returns false on conflict. */
    fun tightenIntMin(v: Int, lo: Long): Boolean = tightenIntMinImpl(v, lo, null)

    /** As [tightenIntMin], recording [antecedents]: literals, false now, that forced the tightening. */
    fun tightenIntMin(v: Int, lo: Long, antecedents: IntArray?): Boolean = tightenIntMinImpl(v, lo, antecedents)

    /** Lower int `v`'s upper bound to [hi]; returns false on conflict. */
    fun tightenIntMax(v: Int, hi: Long): Boolean = tightenIntMaxImpl(v, hi, null)

    /** As [tightenIntMax] with explicit conflict [antecedents]. */
    fun tightenIntMax(v: Int, hi: Long, antecedents: IntArray?): Boolean = tightenIntMaxImpl(v, hi, antecedents)

    /** Pin int `v` to [value]; returns false on conflict. */
    fun setInt(v: Int, value: Long): Boolean = setIntImpl(v, value, null)

    /** As [setInt] with explicit conflict [antecedents]. */
    fun setInt(v: Int, value: Long, antecedents: IntArray?): Boolean = setIntImpl(v, value, antecedents)

    /** Punch a hole in `v`'s domain at [value]; returns false only when that empties the domain. */
    fun excludeIntValue(v: Int, value: Long): Boolean = excludeIntValueImpl(v, value, null)

    /** Forbid [value] for int `v`; returns false on conflict. */
    fun excludeIntValue(v: Int, value: Long, antecedents: IntArray?): Boolean =
        excludeIntValueImpl(v, value, antecedents)

    /** Pop one bool var that's been dirtied since the last call, or `-1` if none. */
    fun pollDirtyBool(): Int = if (dirtyBools.isEmpty()) -1 else dirtyBools.removeFirst()

    /** Pop one int var that's been dirtied since the last call, or `-1` if none. */
    fun pollDirtyInt(): Int = if (dirtyInts.isEmpty()) -1 else dirtyInts.removeFirst()

    // Callers mark and undo only between propagation cycles, when the dirty queues are empty.

    /**
     * Opt-in for [refPayload] entries with level-sensitive incremental state, such as a table's sparse set of
     * valid tuples; other payloads drift across push and pop.
     */
    interface SnapshottablePayload {
        /** Deep-copy this payload for trail snapshotting. */
        fun snapshotCopy(): SnapshottablePayload
    }

    internal fun logReversible(cell: Trailed) {
        undo.revTrail.add(cell)
    }

    /**
     * Per-level marker: the append-only stack sizes a pop rewinds to, plus snapshot copies of any
     * [SnapshottablePayload]s. [undoTo] replays the undo log in O(changes since the mark).
     */
    class LevelMark internal constructor(
        internal val undoSize: Int,
        internal val ltdvSize: Int,
        internal val pinOrderSize: Int,
        internal val snapshottablePayloads: MutableIntObjectMap<SnapshottablePayload>,
        internal val revSize: Int,
        internal val atomUndoSize: Int,
    )

    // `allFactors` enqueues every factor; otherwise only those touching dirty variables. Returns null at a
    // fixpoint, else the conflict levels. A real `cancellation` token is polled on both paths, since a targeted
    // fixpoint can wedge on a bound crawl across a Long-wide span; without one the gate is a dead branch. A fired
    // token returns null early, and the partial fixpoint is sound because it only tightens.
    internal fun runToFixpoint(
        allFactors: Boolean,
        initialFactor: Int = -1,
        initialFactors: IntArray = emptyIntArray(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        skipExpensiveBake: Boolean = false,
    ): IntArray? {
        val start = monotonicNanos()
        finiteWork.cancellation = cancellation
        try {
            return drainFixpoint(allFactors, initialFactor, initialFactors, cancellation, skipExpensiveBake)
        } finally {
            rootWakeScan?.close()
            rootWakeScan = null
            deferUnfiredAttachments()
            propagationNanos += monotonicNanos() - start
        }
    }

    internal fun inprocessingFixpoint(initialFactor: Int, cancellation: ExecutionControl): IntArray? {
        val start = monotonicNanos()
        val previousFloor = cancelFloor
        cancelFloor = 0
        finiteWork.cancellation = cancellation
        try {
            if (initialFactor >= 0 || nativeEngine != null) {
                return drainFixpoint(false, initialFactor, emptyIntArray(), cancellation, false)
            }
            return fireSharedFixpoint(cancellation !== ExecutionControl.Never, 0, cancellation, false)
        } finally {
            cancelFloor = previousFloor
            propagationNanos += monotonicNanos() - start
        }
    }

    private var rootPreparationStarted = false
    private var mixedBaseWakes: Iterator<Unit>? = null

    internal fun beginRootFixpoint(): Iterator<Unit> = sequence {
        check(nativeEngine == null)
        check(!rootPreparationStarted)
        rootPreparationStarted = true
        if (!seeded) return@sequence
        conflictSeedFactors.clear()
        flushPendingChanneling()
        propBegin(totalFactorCount)
        for (fid in 0 until totalFactorCount) {
            propEnq(fid)
            if ((fid + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
    }.iterator()

    internal fun beginSeedFixpoint(includeLearned: Boolean = false): Iterator<Unit> =
        prepareDirtyWakes(includeLearned, resetQueue = true)

    private fun prepareDirtyWakes(includeLearned: Boolean, resetQueue: Boolean): Iterator<Unit> = sequence {
        check(nativeEngine == null)
        check(!incremental)
        if (resetQueue) {
            conflictSeedFactors.clear()
            flushPendingChanneling()
            propBegin(totalFactorCount)
        }
        var visits = 0
        while (true) {
            val v = pollDirtyBool()
            if (v < 0) break
            for (fid in nonBoolWatcherOcc[v]) {
                work++
                enqueueBoolOccurrence(fid, v)
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
            }
            val falseLit = Lit.make(v, !boolValueBits.get(v))
            for (i in 0 until watches.postingSize(falseLit)) {
                work++
                val blocker = watches.blockerAt(falseLit, i)
                if (blocker == NO_BLOCKER || !litTrue(blocker)) propEnq(watches.factorAt(falseLit, i))
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
            }
            if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        while (true) {
            val v = pollDirtyInt()
            if (v < 0) break
            for (fid in nonIntEventWatcherOcc[v]) {
                work++
                propEnq(fid)
                if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
            }
            if (intEvents.on) {
                val mask = intEvents.dirtyKinds[v]
                intEvents.dirtyKinds[v] = 0
                for (kind in 0 until IntEvent.COUNT) {
                    if (mask and (1 shl kind) == 0) continue
                    val packed = IntEvent.pack(v, kind)
                    for (k in intEvents.baseOffsets[packed] until intEvents.baseOffsets[packed + 1]) {
                        val fid = intEvents.baseFlat[k]
                        work++
                        propEnq(fid)
                        accumulateDirtyVar(fid, v)
                        if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
                    }
                }
            }
            if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        while (atoms.dirtyFactors.isNotEmpty()) {
            val fid = atoms.dirtyFactors.removeFirst()
            if (fid in 0 until totalFactorCount) propEnq(fid)
            if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (includeLearned) enqueueLearnedAttachments()
    }.iterator()

    internal val rootFixpointPending: Boolean
        get() = rootInitialPending || propQueue.isNotEmpty() || pendingFiniteMutation != null || mixedRootWakesPending

    private val mixedRootWakesPending: Boolean get() = nativeBaseClauses?.let {
        it.bcpHead < boolPinOrder.size || mixedBaseWakes != null || dirtyBools.isNotEmpty()
    } == true

    internal val rootFixpointStarted: Boolean get() = rootPreparationStarted

    internal fun advanceRootFixpoint(cancellation: ExecutionControl): IntArray? {
        check(nativeEngine == null)
        if (!seeded) return conflictLevels ?: emptyIntArray()
        val start = monotonicNanos()
        finiteWork.cancellation = cancellation
        try {
            val native = nativeBaseClauses
            if (native != null && mixedRootWakesPending) {
                val conflict = advanceMixedRootWakes(native, cancellation)
                if (conflict != null || mixedRootWakesPending) return conflict
            }
            return fireQueue(
                cancellation !== ExecutionControl.Never, 0, cancellation, false,
                maxFires = PROPAGATION_PREPARATION_BATCH_SIZE, cancelIsPause = true,
            )
        } finally {
            propagationNanos += monotonicNanos() - start
        }
    }

    private fun advanceMixedRootWakes(native: NativeSatState, cancellation: ExecutionControl): IntArray? {
        if (mixedBaseWakes == null && native.bcpHead < boolPinOrder.size) {
            val stopAt = native.bcpHead.toLong() + PROPAGATION_PREPARATION_BATCH_SIZE
            val batch = object : ExecutionControl(cancellation) {
                override val stopPolling = StopPolling(PROPAGATION_PREPARATION_BATCH_SIZE)
                override fun isCancelled(): Boolean = cancellation() || native.bcpHead >= stopAt
            }
            val conflict = fireNative(native, false, batch)
            if (conflict != null) return conflict
            runCancelled = false
        }
        if (cancellation()) return null
        if (mixedBaseWakes != null || dirtyBools.isNotEmpty()) {
            val wakes = mixedBaseWakes ?: prepareDirtyWakes(includeLearned = false, resetQueue = false).also {
                mixedBaseWakes = it
            }
            if (wakes.hasNext()) wakes.next() else mixedBaseWakes = null
        }
        return null
    }

    internal fun rewindMixedBaseClauses() {
        nativeBaseClauses?.bcpHead = boolPinOrder.size
        mixedBaseWakes = null
    }

    private fun drainFixpoint(
        allFactors: Boolean,
        initialFactor: Int,
        initialFactors: IntArray,
        cancellation: ExecutionControl,
        skipExpensiveBake: Boolean,
    ): IntArray? {
        // The atom store, channeling flush, factor queue and dirty-var drains are inert without integer
        // variables, so the native lane bypasses them.
        nativeEngine?.let { return fireNative(it, allFactors, cancellation) }
        // Old seeds would otherwise leak into a new conflict's core.
        conflictSeedFactors.clear()
        // Register channeling clauses queued since the last fixpoint, including during conflict analysis, at
        // this safe boundary before snapshotting the factor count.
        flushPendingChanneling()
        val factorCount = totalFactorCount
        propBegin(factorCount)
        val pollable = cancellation !== ExecutionControl.Never
        // Full propagation is one-shot, so it polls from the first fire. The per-node path defers the poll past
        // the fire floor, so a small fixpoint and resumable slicing are never cut mid-propagation.
        val floor = if (allFactors) 0 else cancelFloor
        if (rootBoolWakeOccurrences != null) rootWakeThrough = if (allFactors) -1 else Int.MAX_VALUE
        seedQueue(allFactors, factorCount, initialFactor, initialFactors)
        enqueueLearnedAttachments()
        return fireSharedFixpoint(pollable, floor, cancellation, skipExpensiveBake)
    }

    internal fun runAttachedParityFixpoint(cancellation: ExecutionControl): IntArray? {
        val start = monotonicNanos()
        val previousFloor = cancelFloor
        cancelFloor = 0
        finiteWork.cancellation = cancellation
        try {
            return drainFixpoint(false, -1, emptyIntArray(), cancellation, false)
        } finally {
            cancelFloor = previousFloor
            propagationNanos += monotonicNanos() - start
        }
    }

    private fun propagateAttachedParities(
        parities: ArrayList<AttachedParity>,
        cancellation: ExecutionControl,
    ): IntArray? {
        for (i in parities.indices) {
            val conflict = parities[i].propagate(this, cancellation)
            if (conflict != null || runCancelled) return conflict
        }
        return null
    }

    private fun fireNative(native: NativeSatState, allFactors: Boolean, cancellation: ExecutionControl): IntArray? {
        val parities = attachedParities ?: return native.propagate(allFactors, cancellation)
        var initial = allFactors
        while (true) {
            val conflict = native.propagate(initial, cancellation)
            if (conflict != null || runCancelled) return conflict
            initial = false
            val before = boolPinOrder.size
            val parityConflict = propagateAttachedParities(parities, cancellation)
            if (parityConflict != null || runCancelled) return parityConflict
            if (boolPinOrder.size == before) return null
        }
    }

    private fun fireSharedFixpoint(
        pollable: Boolean,
        floor: Int,
        cancellation: ExecutionControl,
        skipExpensiveBake: Boolean,
    ): IntArray? {
        val native = nativeBaseClauses
        val parities = attachedParities
        do {
            if (native != null && native.bcpHead < boolPinOrder.size && !runCancelled) {
                val conflict = native.propagate(false, cancellation)
                if (conflict != null) return conflict
                if (runCancelled) return null
                drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
            }
            val conflict = fireQueue(pollable, floor, cancellation, skipExpensiveBake)
            if (conflict != null || runCancelled) return conflict
            if (parities != null && !runCancelled) {
                val before = boolPinOrder.size
                val parityConflict = propagateAttachedParities(parities, cancellation)
                if (parityConflict != null || runCancelled) return parityConflict
                if (boolPinOrder.size > before) drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
            }
        } while ((native != null && native.bcpHead < boolPinOrder.size) ||
            (parities != null && (propQueue.isNotEmpty() || dirtyBools.isNotEmpty())))
        return null
    }

    internal fun deferUnfiredAttachments() {
        // The implicit prefix contains only base factors, which never defer learned attachments.
        rootInitialNext = rootInitialEnd
        while (propQueue.isNotEmpty()) deferLearnedAttachment(propQueue.removeFirst())
    }

    private fun enqueueLearnedAttachments() {
        for (i in 0 until learned.pendingAttach.size) {
            val fid = learned.pendingAttach[i]
            learned.store[fid - baseFactorCount, GeneralLearnedRows.STAGES] =
                learned.store[fid - baseFactorCount, GeneralLearnedRows.STAGES] and 4.inv()
            propEnq(fid)
        }
        learned.pendingAttach.clear()
        if (learned.unitsPending) {
            for (i in 0 until learned.units.size) propEnq(learned.units[i])
            learned.unitsPending = false
        }
    }

    private fun seedQueue(allFactors: Boolean, factorCount: Int, initialFactor: Int, initialFactors: IntArray) {
        if (allFactors) {
            if (rootQueued != null && propagationSchedule == null) rootInitialEnd = baseFactorCount
            for (fid in rootInitialEnd until factorCount) propEnq(fid)
            return
        }
        // Capped: a stale id from before a forget can linger in the pre-run queue.
        drainDirtyIntoQueue(atomFactorCap = factorCount)
        // A freshly added clause's watches have not been triggered, so without this seed it would sit dormant.
        if (initialFactor in 0 until factorCount) propEnq(initialFactor)
        // Seed a batch of freshly-added mid-life factors so each fires once on the next cycle;
        // like `initialFactor`, their watches haven't been triggered yet so they'd sit dormant.
        for (fid in initialFactors) if (fid in 0 until factorCount) propEnq(fid)
    }

    private fun dequeueFactor(schedule: PropagationSchedule?): Int {
        if (rootInitialPending) return rootInitialNext++
        val fid = if (schedule == null) propQueue.removeFirst() else {
            val selected = schedule.remove(propQueue) { factorAt(it).propagationFamily() }
            work += schedule.selectionWork
            selected
        }
        val queued = rootQueued
        if (queued == null) setPropStamp(fid, propGen - 1) else queued.clear(fid)
        return fid
    }

    // The fire loop is its own method so the on-stack compile a long fixpoint triggers covers it alone, not the
    // seeding passes ahead of it.
    private fun fireQueue(
        pollable: Boolean,
        floor: Int,
        cancellation: ExecutionControl,
        skipExpensiveBake: Boolean,
        maxFires: Int = Int.MAX_VALUE,
        cancelIsPause: Boolean = false,
    ): IntArray? {
        if (runCancelled) return null
        var fireCount = 0
        val completingMutation = pendingFiniteMutation != null
        try {
            completePendingFiniteMutation()
        } catch (_: FinitePropagationInterrupted) {
            runCancelled = !cancelIsPause
            return null
        }
        if (completingMutation) drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
        while (rootInitialPending || propQueue.isNotEmpty()) {
            if (runCancelled) return null
            if (maxFires != Int.MAX_VALUE && fireCount >= maxFires) return null
            // Only a runaway fixpoint (an O(span) bound crawl, millions of fires) needs the deadline inside
            // propagation; normal per-node fixpoints and resumable slicing stay below the fire floor.
            if (pollable) {
                if (fireCount >= floor && (fireCount and CANCEL_POLL_MASK) == 0 && cancellation()) {
                    if (!cancelIsPause) runCancelled = true
                    return null
                }
            }
            fireCount++
            val schedule = propagationSchedule
            val fid = dequeueFactor(schedule)
            if (fid > rootWakeThrough) rootWakeThrough = fid
            if (retiredLearnedFactor(fid)) {
                work++
                continue
            }
            val f = factorAt(fid)
            // Cheap bake: defer an expensive factor's first fire (heavy state build + sweep) to the
            // first search fire. It re-enqueues if a cheap factor later wakes it, and is skipped again.
            if (skipExpensiveBake && f.expensiveBake) continue
            if (expiredSubtreeIntegerRowIndex >= 0 && fid == baseFactorCount + expiredSubtreeIntegerRowIndex) {
                work++
                integerRowFirstSiblingWakeSkips++
                schedule?.observe(f.propagationFamily(), 1L)
                drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
                continue
            }
            val before = work
            work++
            currentLevel = effectiveLevelFor(f, fid)
            if (f is ClausePropagator && !f.allLiteralsBool(problem.numBoolVars)) deferredLevelClause = f.literals
            noteLearnedAssertion(fid)
            currentFactor = fid
            conflictLevels = null
            val propagated = try {
                finiteMutationInterruptible = f is InterruptiblePropagator
                f.propagate(this, fid)
            } catch (_: FinitePropagationInterrupted) {
                (f as? InterruptiblePropagator)?.interrupted(this, fid)
                propEnq(fid)
                if (pendingFiniteMutation != null) runCancelled = !cancelIsPause
                else if (!cancelIsPause) runCancelled = true
                conflictLevels = null
                return null
            } finally {
                finiteMutationInterruptible = false
                schedule?.observe(f.propagationFamily(), work - before)
            }
            if (runCancelled) {
                propEnq(fid)
                return null
            }
            if (!propagated) {
                // The failing factor is always in the core, even when it failed without pinning anything.
                seedConflictFactor(fid)
                return conflictLevels ?: factorVarsConflictLevels(fid)
            }
            // Post-fire wakes are always in range, so the atom-factor cap is inert here.
            drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
        }
        return null
    }

    // `atomFactorCap` bounds atom-woken ids: a stale id from before a forget can linger in the pre-run queue.
    private fun drainDirtyIntoQueue(atomFactorCap: Int) {
        while (true) {
            val v = pollDirtyBool()
            if (v < 0) break
            if (!enqueueForBoolChange(v)) return
        }
        while (true) {
            val v = pollDirtyInt()
            if (v < 0) break
            enqueueForIntChange(v)
        }
        while (atoms.dirtyFactors.isNotEmpty()) {
            val fid = atoms.dirtyFactors.removeFirst()
            if (fid in 0 until atomFactorCap) propEnq(fid)
        }
    }

    // A pure-bool clause fires only on a literal falsified at the current level, so it takes that level without a
    // scan on the BCP hot path. Atom-literal clauses defer their literal scan to `settleClauseLevel`.
    private fun effectiveLevelFor(f: Propagator, fid: Int): Int = when {
        f is ClausePropagator || f === IndexedPresolveClausePropagator -> levelToDecisionVar.size

        // A learned non-clause constraint lives in the learned store; read its footprint off the propagator.
        fid >= baseFactorCount && !incremental && f is LearnedPropagator -> maxLevelForVars(f.boolVars, f.intVars)

        fid < baseFactorCount && !incremental && f is CrossFactorPropagator ->
            maxLevelForVars(problem.factors[fid].boolVars, f.premiseIntVars)

        else -> {
            // A mid-life presolve factor reads its vars from `MidlifeFactors.factors`.
            val factor = if (fid < baseFactorCount) problem.factors[fid] else midlife.factors[fid - baseFactorCount]
            maxLevelForVars(factor.boolVars, factor.intVars)
        }
    }

    private fun enqueueForBoolChange(v: Int): Boolean {
        val rootOccurrences = rootBoolWakeOccurrences
        if (rootOccurrences == null) {
            val occurrences = nonBoolWatcherOcc[v]
            work += occurrences.size
            for (fid in occurrences) enqueueBoolOccurrence(fid, v)
        } else {
            try {
                val occurrences = rootOccurrences.value
                // Every source occurrence is charged, including repeated mentions and already queued factors.
                work += occurrences.count(v)
                val scan = rootWakeScan ?: ScanMeter(finiteWork.cancellation).also { rootWakeScan = it }
                occurrences.forEachWake(v, rootWakeThrough, scan, { factorQueued(it) }) { propEnq(it) }
            } catch (_: FinitePropagationInterrupted) {
                runCancelled = true
                return false
            }
        }
        // Mid-life presolve factors waking via occurrence lists; null (no overlay) otherwise.
        midlife.boolOccurrences?.let {
            val list = it[v]
            work += list.size
            for (i in 0 until list.size) propEnq(list[i])
        }
        // The literal opposing the pin just became false; the var is assigned, so read the packed bit unboxed.
        val index = initializedWatches ?: return true
        val falseLit = Lit.make(v, !boolValueBits.get(v))
        index.forEach(falseLit, { work += it }) { factor, blocker ->
            // A true blocker means the factor is satisfied: skip the wake and the clause dereference.
            if (blocker == NO_BLOCKER || !litTrue(blocker)) propEnq(factor)
        }
        return true
    }

    private fun enqueueBoolOccurrence(fid: Int, variable: Int) {
        if (nativeBaseClauses != null) {
            val cardinality = baseFactors[fid] as? ReifiedCardinalityPropagator
            if (cardinality?.wakesOnBoolPin(this, variable) == false) return
        }
        propEnq(fid)
    }

    // `IntEvent.FIXED_BIT` is added for a singleton result, so a mutator passes only the kind it caused.
    internal fun markIntDirty(v: Int, kindMask: Int) {
        dirtyInts.addLast(v)
        if (intEvents.dirtyKinds.isEmpty()) return
        val d = intDomains[v]
        val mask = if (d.min == d.max) kindMask or IntEvent.FIXED_BIT else kindMask
        intEvents.dirtyKinds[v] = intEvents.dirtyKinds[v] or mask
    }

    // The kind mask is cleared after dispatch so it does not leak into a later change to the same variable.
    private fun enqueueForIntChange(v: Int) {
        work += nonIntEventWatcherOcc[v].size
        for (fid in nonIntEventWatcherOcc[v]) propEnq(fid)
        // Mid-life presolve factors waking via occurrence lists; null (no overlay) otherwise.
        midlife.intOccurrences?.let {
            val list = it[v]
            work += list.size
            for (i in 0 until list.size) propEnq(list[i])
        }
        if (intEvents.dirtyKinds.isEmpty()) return
        val mask = intEvents.dirtyKinds[v]
        if (mask == 0) return
        intEvents.dirtyKinds[v] = 0
        var kind = 0
        while (kind < IntEvent.COUNT) {
            if (mask and (1 shl kind) != 0) {
                intEvents.forEachWatcher(IntEvent.pack(v, kind), { work += it }) { fid ->
                    work++
                    propEnq(fid)
                    accumulateDirtyVar(fid, v)
                }
            }
            kind++
        }
    }

    private fun accumulateDirtyVar(fid: Int, v: Int) {
        if (fid >= intEvents.dirtyMark.size) return
        val mark = intEvents.dirtyMark[fid] ?: return
        val vars = intEvents.dirtyVars[fid] ?: return
        if (mark.add(v)) vars.add(v)
    }

    internal fun hasIntEventDirtyVars(factorId: Int): Boolean =
        (intEvents.dirtyVars.getOrNull(factorId)?.size ?: 0) > 0

    /**
     * Drain the dirty-variable delta for [factorId]: a superset of the variables changed since its last drain,
     * which a [Propagator.consumesIntEventDelta] consumer diffs against its own reversible baseline. Call exactly
     * when that baseline advances. Empty for a non-consumer.
     */
    fun drainIntEventDirtyVars(factorId: Int): IntArray {
        if (intEvents.dirtyVars.isEmpty()) return emptyIntArray()
        val list = intEvents.dirtyVars[factorId] ?: return emptyIntArray()
        if (list.size == 0) return emptyIntArray()
        val out = list.toIntArray()
        list.clear()
        intEvents.dirtyMark[factorId]?.clear()
        return out
    }
}
