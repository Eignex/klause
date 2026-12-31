package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.factor.arithmetic.ReifiedSumPropagator
import com.eignex.klause.propagation.factor.bool.ClausePropagator
import com.eignex.klause.propagation.factor.bool.IndexedPresolveClausePropagator
import com.eignex.klause.propagation.factor.global.AffineMatchingScratch
import com.eignex.klause.propagation.factor.global.internals.HallReasonScratch
import com.eignex.klause.propagation.factor.global.internals.ReginDirtyScratch
import com.eignex.klause.propagation.factor.global.internals.ReginGraphScratch
import com.eignex.klause.propagation.factor.global.internals.ReginTarjanScratch
import com.eignex.klause.propagation.factor.scheduling.internals.SchedulingScratch
import com.eignex.klause.propagation.factor.scheduling.internals.SchedulingSortScratch
import com.eignex.klause.propagation.factor.table.TablePropagator
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.search.LearnedRowStage
import com.eignex.klause.util.COLUMN_PROMOTION_MAX_BYTES
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.klause.util.StopPolling
import com.eignex.klause.util.monotonicNanos
import com.eignex.klause.util.prepared
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.ContiguousColumnPromotion
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.addExactOrNull
import kotlin.math.abs

internal const val NO_CARVE: Long = Long.MIN_VALUE

// Lit ids are non-negative, so -1 is a safe sentinel; the watcher always fires.
internal const val NO_BLOCKER: Int = -1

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
        nativeSat: Boolean = false,
        pbLearning: Boolean = false,
    ) : this(projection, assumptions, nativeSat, pbLearning, null)
    constructor(
        problem: Problem,
        assumptions: Assumptions,
        nativeSat: Boolean = false,
        pbLearning: Boolean = false,
    ) : this(PropagationProblem(problem), assumptions, nativeSat, pbLearning)

    /** Immutable model data addressed by this state. */
    val problem: Problem get() = projection.problem

    // Live Boolean variable count; equals `problem.numBoolVars` unless extended incrementally on a native SAT session.
    internal var numBoolVars: Int = problem.numBoolVars
        private set

    internal fun growBoolVars(newCount: Int) {
        if (newCount <= numBoolVars) return
        check(usesNativeSat && problem.numIntVars == 0 && problem.numRealVars == 0 && atoms.intVar.isEmpty())
        assignments.grow(newCount)
        booleanReasons.grow(newCount)
        nativeEngine?.growBoolVars(newCount)
        numBoolVars = newCount
    }

    internal fun addIncrementalClause(lits: IntArray): Int =
        checkNotNull(nativeEngine) { "incremental root clauses require native SAT" }.addIncrementalClause(lits)

    internal var cumulativeUnarySubsets: Boolean = false

    private val usesNativeSat = nativeSat && projection.isNativeSatEligible
    private val nativeVariablePromotion = if (usesNativeSat && !oneShotRoot) {
        ContiguousColumnPromotion(COLUMN_PROMOTION_MAX_BYTES) { copyWork ->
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
    internal val factorQueue: PropagationQueue

    init {
        val provider = projection.selection?.providers?.propagation ?: BuiltInPropagationProjectionProvider
        var compact = oneShotRoot && provider === BuiltInPropagationProjectionProvider
        var binaries = 0
        if (prepared == null) {
            for (factor in problem.factors) {
                if (factor is Clause && factor.literals.size == 2) binaries++
                // Custom propagators can read or mutate the public metadata arrays during a fire.
                if (compact && factor is Propagator) compact = false
            }
        }
        compactRootBools = compact
        val compactQueue = compact && !usesNativeSat && problem.numIntVars == 0 && problem.numRealVars == 0 &&
            projection.basePbCatalog == null
        factorQueue = prepared?.factorQueue ?: PropagationQueue.create(projection, usesNativeSat, compactQueue)
        keepsBoolPinOrder = !compactQueue
        baseBinaryClauseCount = prepared?.binaryClauseCount ?: binaries
    }

    internal val assignments = prepared?.assignments ?: BooleanAssignments(
        problem.numBoolVars,
        usesNativeSat || projection.mixedClauseWatches,
        nativeVariablePromotion,
    )

    /** Indexable view of the Boolean assignment: reads `null` when unassigned, and writing `null` unassigns. */
    inner class BoolView {
        /** Number of Boolean variables. */
        val size: Int get() = numBoolVars

        /** Valid Boolean variable id range. */
        val indices: IntRange get() = 0 until numBoolVars

        /** Current value of bool `v`, or null if unassigned. */
        operator fun get(v: Int): Boolean? = assignments[v]

        /** Assign bool `v` to [value], or null to unassign. */
        operator fun set(v: Int, value: Boolean?) = assignments.writeDirect(v, value)
    }

    /** Read/write view over the current Boolean assignment. */
    val boolValues: BoolView = BoolView()

    private val bakedRoot = problem as? BakedProblem

    internal val bakedRootUnsat: PropagationResult.Unsat? =
        bakedRoot?.settledRootDeductions as? PropagationResult.Unsat

    /** Whether the root declarations and the initial assumptions could both be installed. */
    var seeded: Boolean =
        !(prepared?.rootDomainsRefuted ?: bakedRoot?.rootDomainsRefuted ?: problem.hasEmptyRealDomain()) &&
            bakedRootUnsat == null
        private set

    /**
     * The root domains this state was seeded from, read by propagators for a variable's original bounds. A
     * [BakedProblem] hands over its folded array, so seeding a state per probe costs no copy.
     */
    val rootDomains: Array<IntDomain> =
        prepared?.rootDomains ?: bakedRoot?.foldedIntDomains ?: RootIntDomainReader(problem).let { reader ->
            Array(problem.numIntVars, reader::domain).also { if (reader.refuted) seeded = false }
        }

    /** Per-int current domain (copy of [rootDomains], narrowed as propagation proceeds). */
    val intDomains: Array<IntDomain> = prepared?.intDomains ?: (Array(problem.numIntVars) { rootDomains[it] })

    // Primitive ring buffers avoid autoboxing on every push and poll.
    private val growBoolBuffers = compactRootBools || usesNativeSat
    internal val dirtyBools: IntArrayDeque =
        prepared?.dirtyBools ?: propagationDeque(problem.numBoolVars, growBoolBuffers)
    internal val dirtyInts: IntArrayDeque =
        prepared?.dirtyInts ?: propagationDeque(problem.numIntVars)

    internal val intEvents: IntEventMachinery = prepared?.intEvents ?: IntEventMachinery.create(projection)

    // Learned rows with Boolean terms subscribe by falsified literal so [advise] updates activity without queuing.
    internal var boolRowAdvisors: IntEventOverflow? = null

    internal fun subscribeBoolLearnedRow(falseLit: Int, fid: Int, row: LearnedIntegerPropagator, term: Int): Long {
        var added = 0L
        val index = boolRowAdvisors ?: IntEventOverflow().also {
            boolRowAdvisors = it
            added += 12L
        }
        return added + index.subscribe(falseLit, fid, row, term)
    }

    internal fun remapBoolLearnedRows(remap: IntArray, base: Int): Long {
        val previous = boolRowAdvisors ?: return 0L
        val (replacement, cost) = previous.remap(remap, base)
        boolRowAdvisors = replacement
        return cost
    }

    internal fun propEnq(fid: Int) = enqueue(factorQueue, fid)

    private fun enqueue(queue: PropagationQueue, fid: Int, atCurrentLevel: Boolean = false) {
        if (fid < baseFactorCount) {
            if (nativeBaseClauseAt(fid) || basePbManagedAt(fid)) return
        } else if (isFlatLearnedClause(fid)) {
            generalLearnedClauses?.enqueueRecheck(fid - baseFactorCount)
            return
        } else if (retiredLearnedFactor(fid)) {
            work++
            return
        }
        queue.enqueue(fid, atCurrentLevel)
    }

    internal val booleanReasons = prepared?.booleanReasons ?: BooleanReasons.create(
        assignments, problem.numBoolVars, compactRootBools, assumptions, usesNativeSat, nativeVariablePromotion,
        trackPositions = !usesNativeSat || pbLearning,
    )

    internal fun enableBoolPositionTracking() {
        if (booleanReasons.tracksPositions) return
        booleanReasons.enablePositions()
        for (i in 0 until undo.size) {
            if (undo.tagAt(i) == 0) booleanReasons.recordPosition(undo.variableAt(i), i)
        }
    }

    /** Deepest decision level contributing to this int var's current domain (-1 = untouched). */
    val intLevel: IntArray = prepared?.intLevel ?: (IntArray(problem.numIntVars) { -1 })

    // Level at which the current lower (resp. upper) bound was established; `intLevel` is the max of the two.
    // -1 means the bound is still at its root value.
    internal val intMinLevel: IntArray = prepared?.intMinLevel ?: (IntArray(problem.numIntVars) { -1 })
    internal val intMaxLevel: IntArray = prepared?.intMaxLevel ?: (IntArray(problem.numIntVars) { -1 })

    internal val boundHistory = prepared?.boundHistory ?: BoundHistory(problem.numIntVars)

    // Built lazy reasons, keyed by their marker array (identity); see `reasonOf`.
    // Diagnostic iteration must visit entries without scanning spare hash-table capacity.
    internal val lazyReasonMemo = LinkedHashMap<IntArray, IntArray?>()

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

    // Under a binding every deduction is stamped at least at its top, so no fact that holds only under the binding
    // reads as a root fact; analysis treats either stamp as a binding fact. Outside a binding the top is 0.
    internal var currentLevel: Int = 0
        set(value) {
            field = if (value < bindingTop) bindingTop else value
        }

    @Suppress("DoubleMutabilityForCollection") // lazily allocated on conflict
    internal var conflictLevels: IntArray? = null

    /** Factor that most recently forced each bool, `-1` for a decision or assumption. */
    val boolReason: IntArray get() = booleanReasons.materializeFactors()

    /** Factor that most recently tightened this int var's lower bound, `-1` for a decision or the initial domain. */
    val intMinReason: IntArray = prepared?.intMinReason ?: (IntArray(problem.numIntVars) { -1 })

    /** Mirror of [intMinReason] for the upper bound. */
    val intMaxReason: IntArray = prepared?.intMaxReason ?: (IntArray(problem.numIntVars) { -1 })

    internal var integerRowLearning = false
    internal var integerRowsDerived = 0L
    internal var integerRowProbeSkips = 0L
    internal var integerRowAnalysisWork = 0L
    internal var integerRowMinimumRejections = 0L
    internal var integerRowRetainedSeedUses = 0L
    internal var integerRowRetainedEndpointUses = 0L
    internal var integerRowAttachmentWork = 0L
    internal var integerRowPropagationWork = 0L
    internal var integerRowWidePropagationWork = 0L
    internal var integerRowDividedReasons = 0L
    internal var integerRowPostInitialFires = 0L
    internal var integerRowPostInitialUsefulFires = 0L
    internal val integerRowDeclines = LongArray(IntegerLearningDecline.entries.size)
    internal val integerEndpointDeclines = LongArray(IntegerEndpointDecline.entries.size)
    internal val integerEndpointPresent = LongArray(IntegerEndpointDecline.entries.size)
    internal var integerEndpointDeclinesAfterPivot = 0L
    internal var integerEndpointDeclinesAfterUnasserted = 0L
    internal var integerEndpointDeclinesAfterDuplicate = 0L
    internal var integerRowsUnusable = 0L
    internal val integerRowsUnusableBy = LongArray(IntegerRowUnusable.entries.size)
    internal var analysisArithmeticSeeds = 0L
    internal var analysisFactorSeeds = 0L
    internal var analysisClauseSeeds = 0L
    internal var pbDerivationsAttempted = 0L
    internal var pbDerivations = 0L
    internal var pbDeclinesFailed = 0L
    internal var pbDeclinesOverflow = 0L
    internal var pbDeclinesResource = 0L

    // While a repair binding is in force, the level of its top: every fact at or below it holds for the whole
    // binding, so conflict analysis neither cites nor resolves through one, and whatever is learned holds only
    // under the binding. Zero outside a binding, where the root alone plays that part.
    internal var bindingTop = 0

    // Lowest native decision level the active search can backjump to (such as conditioned assumptions or a
    // rebased seed root). Unlike [bindingTop], facts in `(bindingTop, assertionFloor]` remain as premises in
    // learned constraints so they stay valid after the scope ends, while PB assertion requires forcing or
    // conflicting at or above `maxOf(bindingTop, assertionFloor)`.
    internal var assertionFloor = 0

    // General-store index of the first row admitted under the binding in force, or -1 outside one. Compaction is the
    // only renumbering, and it keeps the index on the first surviving row admitted under the binding.
    internal var bindingLearnedFloor = -1

    // Set when a retraction removes a binding level while the scope is still open. Analysis would then drop literals
    // that are not binding facts, so nothing may propagate, assert or learn until the scope ends.
    internal var bindingStale = false

    internal fun checkBindingCurrent() {
        check(!bindingStale) { "a retraction removed the binding while its scope was open" }
    }

    // Learned index of the session's objective cutoff row, or -1. Every index up to it survives compaction.
    internal var objectiveCutoffIndex = -1
    internal var arithmeticLearningLimits = ArithmeticLearningLimits()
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

    internal fun checkFiniteWork() {
        if (work >= workLimit) throw FinitePropagationInterrupted()
        finiteWork.check()
        work += 1L
    }

    internal var finiteMutationInterruptible = false
    internal var finiteMaintenanceActive = false
    internal var pendingFiniteMutation: FiniteDomainCompletion? = null
    internal var propagationNanos: Long = 0L
    private var nonRootFixpointCount: Int = 0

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

    internal var holeReasonScratch: ReasonScratch? = null
    internal var divModReasonScratch: ReasonScratch? = null
    internal var linearBoundReasonScratch: LinearBoundReasonScratch? = null

    // Count of parked compact linear scans so completed fires skip factor and payload lookups.
    internal var pausedCompactScans: Int = 0
    internal var compactScanAllocations: Long = 0L

    internal var affineDistinctGraph: ReginGraphScratch? = null

    internal var affineMatchingScratch: AffineMatchingScratch? = null

    internal var tableBitsetScratch: TablePropagator.BitsetScratch? = null
    internal var hallReasonScratch: HallReasonScratch? = null
    internal var reginDirtyScratch: ReginDirtyScratch? = null

    internal var reginTarjanScratch: ReginTarjanScratch? = null

    internal var schedulingScratch: SchedulingScratch? = null

    private var reasonBuffer: IntArrayList? = null

    // Nested explanations need their own buffer. Only the returned array survives on the trail.
    internal inline fun withReasonBuffer(build: (IntArrayList) -> IntArray): IntArray {
        val buffer = reasonBuffer ?: IntArrayList()
        reasonBuffer = null
        try {
            return build(buffer)
        } finally {
            if (buffer.size <= RETAINED_REASON_TERMS) {
                buffer.clear()
                reasonBuffer = buffer
            }
        }
    }

    private var activeIndexScratch: IntArrayList? = null

    // A paused scan owns its indices until it finishes. Another factor can run between visits.
    internal inline fun <T> withActiveIndices(maxCount: Int, scan: (IntArrayList) -> T): T {
        if (maxCount > RETAINED_ACTIVE_INDEX_SCRATCH) return scan(IntArrayList())
        val indices = activeIndexScratch ?: IntArrayList()
        activeIndexScratch = null
        indices.clear()
        return scan(indices).also { activeIndexScratch = indices }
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

    // What a propagator records as it fails: a clause, or the variables that its conflict reason cites. Reset before
    // every fire, so a propagator reads only its own record.
    internal var failureReason: IntArray? = null

    // Retained DivMod cells have a state-wide allowance; replaced payloads reuse their reservation.
    internal var divModSupportCells: Int = 0
    internal var divModSupportScratch: Array<LongHashSet>? = null

    internal var mddPathWeightCells: Int = 0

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
                get() = if (nativeEngine == null) baseFactorCount + learned.size
                else refPayloadStore.size
            override fun get(index: Int): Any? =
                if (index >= baseFactorCount && nativeEngine == null) {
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
                return if (index >= baseFactorCount && nativeEngine == null) {
                    learned.store.setPayload(index - baseFactorCount, element)
                } else refPayloadStore.set(index, element)
            }
        }
    }

    internal val learned: LearnedClauseDb = LearnedClauseDb(
        binaryClauseCount = baseBinaryClauseCount,
        reserveRows = !usesNativeSat,
        rowOwner = this,
    )
    internal val selectedRetirements = LearnedRetirementRequests()
    internal var nextLearnedAdmissionKey = 0L

    // Admissions when the last cap pass over the learned store finished, or -1 before the first.
    internal var learnedCapPassAdmissions = -1L
    internal var exportedLearnedAdmissions = 0L
    internal val lbdImprovedAdmissions = LongArrayList()

    // The native SAT lane does not use CP propagators or occurrence indices. Keep their tables
    // deferred so a clause-only state does not retain both representations of every factor.
    internal val baseFactors: Array<out Propagator> by lazy(LazyThreadSafetyMode.NONE) { projection.enginePropagators }
    internal val baseFactorCount: Int = problem.factors.size

    // Whether the PB resolvent can load some factor as a row ([PbConflictResolvent.loadsAsRow]); without one,
    // cutting-planes resolution only rebuilds a clause. A native base, and a natively watched base clause, is only
    // a clause; the rest of a general base is scanned once, on the first conflict that asks. Learned rows
    // count from their admission and stay counted after retirement, so the answer only turns true within a session.
    private val basePbRowSource: Boolean by lazy(LazyThreadSafetyMode.NONE) {
        !usesNativeSat && (0 until baseFactorCount).any {
            !nativeBaseClauseAt(it) && PbConflictResolvent.loadsAsRow(problem, it, factorAt(it))
        }
    }
    internal var admittedPbRows = 0L
    private val hasBooleanObjectiveCutoff: Boolean
        get() = nativeEngine?.objectiveCutoff?.bound != null ||
            (objectiveCutoffIndex >= 0 &&
                (learned.store[objectiveCutoffIndex] as? ObjectiveCutoffPropagator)?.let {
                    it.booleanOnly && it.bound != null
                } == true)
    internal val hasPbRowSource: Boolean get() = admittedPbRows > 0L || basePbRowSource || hasBooleanObjectiveCutoff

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

    internal val learnedClauses: List<LearnedPropagator> get() = learned.store

    /** True iff any binary clause is known — the gate for binary-resolution minimization. */
    val hasBinaryClauses: Boolean get() = learned.binaryClauseCount > 0

    /** Base and learned factor count; size per-factor engine scratch by it, not `problem.numFactors`. */
    val totalFactorCount: Int get() = problem.numFactors + learned.size

    private val watchIndex = lazy(LazyThreadSafetyMode.NONE) {
        prepared?.watches ?: BoolWatcherIndex(
            problem.numBoolVars, baseFactorCount = baseFactorCount,
            compactRoot = oneShotRoot,
        )
    }
    internal val watches: BoolWatcherIndex get() = watchIndex.value
    internal val initializedWatches: BoolWatcherIndex?
        get() = if (watchIndex.isInitialized()) watchIndex.value else null

    /**
     * Literals that forced the current lower bound of `intDomains[v]`; null when none were recorded, which
     * conflict analysis treats as a leaf.
     */
    val intMinAntecedents: Array<IntArray?> = prepared?.intMinAntecedents ?: (arrayOfNulls(problem.numIntVars))

    /** Mirror of [intMinAntecedents] for the upper-bound side. */
    val intMaxAntecedents: Array<IntArray?> = prepared?.intMaxAntecedents ?: (arrayOfNulls(problem.numIntVars))

    internal val atoms: AtomStore = prepared?.atoms ?: (AtomStore(problem.numIntVars))

    /** Allocate or look up the atom `[intVar ≥ threshold]` and return its virtual variable id, for [Lit.make]. */
    fun atomVarGe(intVar: Int, threshold: Long): Int = allocAtom(intVar, kind = AtomKind.GE, threshold = threshold)

    /** Allocate or look up the atom `[intVar ≤ threshold]`. */
    fun atomVarLe(intVar: Int, threshold: Long): Int = allocAtom(intVar, kind = AtomKind.LE, threshold = threshold)

    /** Allocate or look up the atom `[intVar = value]`; its negative literal encodes `[intVar ≠ value]`. */
    fun atomVarEq(intVar: Int, value: Long): Int = allocAtom(intVar, kind = AtomKind.EQ, threshold = value)

    /** True iff bool [v] is assigned; a box-free alternative to `boolValues[v]`, paired with [boolValueAt]. */
    fun boolAssignedAt(v: Int): Boolean = assignments.assignedAt(v)

    /** Stored value of bool [v]; meaningful only when [boolAssignedAt] is true. */
    fun boolValueAt(v: Int): Boolean = assignments.valueAt(v)

    /** Truth of a bool or atom literal, `null` when undetermined. */
    fun litTruth(lit: Int): Boolean? {
        val v = Lit.variable(lit)
        val boolCount = numBoolVars
        work++
        val raw = (if (v < boolCount) boolValues[v] else atomCurrentTruth(v - boolCount)) ?: return null
        return Lit.evaluate(lit, raw)
    }

    /** True iff [lit] is currently `true`; false when undetermined. Bool literals read the packed bits unboxed. */
    fun litTrue(lit: Int): Boolean = hasLiteralTruth(lit, expected = true)

    /** True iff [lit] is currently `false`; false when undetermined. */
    fun litFalse(lit: Int): Boolean = hasLiteralTruth(lit, expected = false)

    private fun hasLiteralTruth(lit: Int, expected: Boolean): Boolean {
        val v = Lit.variable(lit)
        val boolCount = numBoolVars
        val raw = Lit.isPositive(lit) == expected
        if (v < boolCount) {
            work++
            return assignments.assignedAt(v) && assignments.valueAt(v) == raw
        }
        work += 2L
        return atomCurrentTruth(v - boolCount) == raw
    }

    /** Assign [lit] true, recording [antecedents] (the forcing clause's other literals); false on conflict. */
    fun pinLit(lit: Int, antecedents: IntArray? = null): Boolean {
        val v = Lit.variable(lit)
        val pos = Lit.isPositive(lit)
        if (v < numBoolVars) return pinBoolImpl(v, pos, antecedents)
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
        var moveAnt = antecedents
        if (cur == 0 && atomTruthOf(intVar, kind, k) == null) {
            // Recorded before the reconcile, so the narrowing's `wakeAtom` finds the truth set and keeps this
            // clause as the reason.
            recordAtomTruthChange(atomId)
            boolPinOrder.add(problem.numBoolVars + atomId)
            atoms.truth[atomId] = target
            atoms.lvl[atomId] = currentLevel
            atoms.ant[atomId] = antecedents
            if (antecedents == null && currentLevel > 0) {
                val d = intDomains[intVar]
                // Cite the stamped atom on the bound move so the level keeps one unexplained literal for 1UIP.
                if (kind != AtomKind.EQ || newT || k == d.min || k == d.max) {
                    moveAnt = intArrayOf(Lit.make(problem.numBoolVars + atomId, !newT))
                }
            }
            // No wake here: the reconcile's own `wakeAtom` fires the watchers. Waking twice would let channeling
            // clauses re-pin adjacent same-var atoms out of order, a coupling 1UIP resolves into an unsound nogood.
        }
        return moveToAtom(atomId, newT, moveAnt)
    }

    // Narrows the atom's variable until the atom's truth is [holds]. The caller rules out the negation of a universal
    // bound, which has no endpoint.
    internal fun moveToAtom(atomId: Int, holds: Boolean, antecedents: IntArray?): Boolean {
        val intVar = atoms.intVar[atomId]
        val k = atoms.threshold[atomId]
        return when (atoms.kind[atomId]) {
            AtomKind.GE -> if (holds) {
                tightenIntMinImpl(intVar, k, antecedents) // [v ≥ k] true → v.min ≥ k
            } else {
                tightenIntMaxImpl(intVar, k - 1, antecedents) // [v ≥ k] false → v ≤ k-1
            }

            AtomKind.LE -> if (holds) {
                tightenIntMaxImpl(intVar, k, antecedents) // [v ≤ k] true → v.max ≤ k
            } else {
                tightenIntMinImpl(intVar, k + 1, antecedents) // [v ≤ k] false → v ≥ k+1
            }

            AtomKind.EQ -> if (holds) {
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
        set(value) {
            field = value
            primitiveUnassignListener = value?.let { VariableUndoListener(it::invoke) }
        }
    internal var primitiveUnassignListener: VariableUndoListener? = null
    internal var retractingListener: VariableUndoListener? = null
    internal var flatBoolPhaseSink: ByteArray? = null

    internal val undo: UndoLog = UndoLog(
        pagedBool = problem.numIntVars == 0 && problem.numRealVars == 0,
    )

    // Shared by marks taken with no live payload; read-only.
    internal val emptyPayloads: MutableIntObjectMap<SnapshottablePayload> = MutableIntObjectMap(1)

    // Created on the first conflict; its scratch persists across conflicts.
    internal val conflictAnalyzer: ConflictAnalyzer by lazy(LazyThreadSafetyMode.NONE) { ConflictAnalyzer(this) }

    /** When false, mutators skip undo-log recording, so one-shot propagation and the bake fixpoint pay nothing. */
    var undoLogging: Boolean = false

    // When false (e.g. probing without conflict analysis), mutators skip explanation reasons and unwatched atom
    // materialization/wakes while keeping reversible domain/hole history and watched-atom wakes intact.
    internal var trackExplanations: Boolean = true
    internal var collectConflictFactors: Boolean = true

    // Incremental bool part of the trivial objective lower bound: `Σ_b contribution(b)` with
    // `contribution(b) = pinned ? (value ? w : 0) : min(w, 0)`. Pinning only raises it, so it lives on the
    // reversible trail instead of an O(numBoolVars) rescan per node; the integer part stays the caller's scan.
    private var objBoolWeights: LongArray? = null
    private var objBoolBaseConst: Long = 0L
    private var objBoolPenalty: RevLong? = null

    // A no-op unless no decisions are retained and it is not yet installed; the baseline sums contributions that
    // cannot be undone. Returns false when it declined (not at root, or overflow), so the caller rescans.
    internal fun installObjectiveBoolBound(weights: LongArray): Boolean {
        if (objBoolWeights != null) return true
        if (levelToDecisionVar.size != 0) return false
        var base = 0L
        var maxPenalty = 0L
        val nb = minOf(problem.numBoolVars, weights.size)
        for (b in 0 until nb) {
            val w = weights[b]
            if (w == 0L) continue
            val assigned = assignments.assignedAt(b)
            val contribution = when {
                assigned && assignments.valueAt(b) -> w
                assigned -> 0L
                w < 0L -> w
                else -> 0L
            }
            base = addExactOrNull(base, contribution) ?: return false
            if (!assigned) {
                if (w == Long.MIN_VALUE) return false
                maxPenalty = addExactOrNull(maxPenalty, abs(w)) ?: return false
            }
        }
        if (addExactOrNull(base, maxPenalty) == null) return false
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

    // Whether the installed counter sums the terms of [weights], so its reading bounds that objective.
    internal fun objectiveBoolBoundTracks(weights: LongArray): Boolean {
        val installed = objBoolWeights ?: return false
        return installed === weights || installed.contentEquals(weights)
    }

    /** Current undo-log size; [PropagationSession] diffs a push by the variables mutated since a position. */
    val undoTop: Int get() = undo.size

    // Declared after `boolPinOrder`, which the native lane reads.
    internal val nativeEngine: NativeSatState? =
        if (usesNativeSat) NativeSatState(this) else null

    internal val learnedPolicy: LearnedRowPolicy get() = nativeEngine?.policy ?: learned

    internal var nativeBaseClauses: NativeSatState? = null
        private set

    // Counter-based trailed-slack store for base long-word PB rows; null when the model has none.
    internal val basePbRows: BasePbRows? =
        if (nativeEngine == null && keepsBoolPinOrder) projection.basePbCatalog?.let { BasePbRows(this, it) } else null

    // Counter-based trailed-slack store for general-lane learned compact PB rows; null until one is admitted.
    internal var generalPbRows: GeneralPbRows? = null

    // Flat two-watched-literal BCP engine for general-lane learned clauses over Booleans and integer atoms.
    internal var generalLearnedClauses: GeneralLearnedClauses? = null

    internal fun isFlatLearnedClause(fid: Int): Boolean {
        val clauses = generalLearnedClauses ?: return false
        return fid >= baseFactorCount && clauses.isFlatClause(fid - baseFactorCount)
    }

    internal fun nativeBaseClauseAt(fid: Int): Boolean = nativeBaseClauses != null &&
        fid in 0 until baseFactorCount && baseFactors[fid] === IndexedPresolveClausePropagator

    internal fun basePbManagedAt(fid: Int): Boolean = basePbRows != null &&
        fid in 0 until baseFactorCount && isBasePbManaged(baseFactors[fid])

    // Seed reason stashed on a native conflict, so 1UIP needs no factor lookup.
    internal var nativeConflictReason: IntArray? = null

    // Clause handle stashed on a native-SAT clause conflict so analysis reads its backing slice without copying.
    internal var nativeConflictClause: Int = -1

    // Learned index stashed on a flat general-lane clause conflict so analysis reads its slab slice without copying.
    internal var generalConflictClause: Int = -1

    // Whether the pending native conflict came from the objective cutoff.
    internal var nativeCutoffConflict = false

    // Row id of a pending conflict from `NativePbRows`, or -1.
    internal var nativeConflictPbRow = -1

    // Set during conflict analysis under a repair binding so cutoff reasons are never expanded.
    internal var declineCutoffReasons = false
    internal var cutoffReasonDeclined = false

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

    init {
        // The native lane owns its watches and skips general base-factor registration.
        if (prepared == null && nativeEngine == null) {
            for (fid in 0 until problem.numFactors) {
                registerFactor(fid, projection.enginePropagators[fid])
            }
            val reserveForAppends = !oneShotRoot && (reserveEmptyWatchPositions || baseFactorCount > 0)
            if (reserveForAppends || initializedWatches != null) reserveWatchPositions()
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
            val buffers = prepared(PropagationBuffers.preparation(projection))
            val state = PropagationState(projection, Assumptions.None, false, pbLearning, buffers)
            yield(null)
            if (projection.mixedClauseWatches) {
                val visits = checkNotNull(mixedClauses)
                val problem = projection.problem
                val borrowed = nativeWatchProjection?.let {
                    visits.visit()
                    it.readyNativeWatchSeed(problem)
                }
                val seed = borrowed
                    ?: prepared(NativeWatchSeed.prepareMixed(problem.factors, 2 * problem.numBoolVars, visits))
                val positions = prepared(NativeBaseWatchPositions.prepareMixed(problem.factors, visits))
                state.nativeBaseClauses = NativeSatState(state, positions, seed)
                state.borrowedNativeWatchSeed = borrowed != null
                yield(null)
            }
            var visits = 0
            for (fid in projection.enginePropagators.indices) {
                state.registerFactor(fid, projection.enginePropagators[fid]) {
                    if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(null)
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

    // The int-event subscriptions are prebuilt into the CSR at `IntEventMachinery` construction.
    private inline fun registerFactor(fid: Int, propagator: Propagator, visit: () -> Unit = {}) {
        if (basePbManagedAt(fid)) return
        if (propagator === IndexedPresolveClausePropagator) {
            val literals = IndexedPresolveClausePropagator.literalsAt(this, fid)
            installLitWatch(literals[0], fid, if (literals.size == 1) NO_BLOCKER else literals[1], preparation = true)
            if (literals.size > 1) installLitWatch(literals[1], fid, literals[0], preparation = true)
            return
        }
        val watchers = propagator.initialBoolWatchers
        if (watchers != null) {
            val blockers = propagator.initialBoolWatcherBlockers
            for (i in watchers.indices) {
                installLitWatch(watchers[i], fid, blockers?.getOrNull(i) ?: NO_BLOCKER, preparation = true)
                visit()
            }
        }
        if (intEvents.deltaOn && propagator.consumesIntEventDelta) {
            intEvents.dirtyVars[fid] = IntArrayList()
            intEvents.dirtyMark[fid] = IntHashSet()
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
                if (assignments.assignedAt(v)) {
                    if (assignments.valueAt(v) != value) {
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
        cancellation: ExecutionControl = ExecutionControl.Never,
        skipExpensiveBake: Boolean = false,
    ): IntArray? {
        checkBindingCurrent()
        val sampleTime = allFactors || ((++nonRootFixpointCount and PROPAGATION_TIMING_SAMPLE_MASK) == 0)
        val start = if (sampleTime) monotonicNanos() else 0L
        finiteWork.cancellation = cancellation
        try {
            return drainFixpoint(allFactors, initialFactor, cancellation, skipExpensiveBake)
        } finally {
            rootWakeScan?.close()
            rootWakeScan = null
            deferUnfiredAttachments()
            if (sampleTime) {
                val elapsed = monotonicNanos() - start
                propagationNanos += if (allFactors) elapsed else (elapsed shl PROPAGATION_TIMING_SAMPLE_SHIFT)
            }
        }
    }

    internal fun inprocessingFixpoint(initialFactor: Int, cancellation: ExecutionControl): IntArray? {
        checkBindingCurrent()
        val start = monotonicNanos()
        val previousFloor = cancelFloor
        cancelFloor = 0
        finiteWork.cancellation = cancellation
        try {
            if (initialFactor >= 0 || nativeEngine != null) {
                return drainFixpoint(false, initialFactor, cancellation, false)
            }
            return fireSharedFixpoint(cancellation !== ExecutionControl.Never, 0, cancellation, false)
        } finally {
            cancelFloor = previousFloor
            propagationNanos += monotonicNanos() - start
        }
    }

    private var rootPreparationStarted = false
    private var mixedBaseWakes: Iterator<Unit>? = null
    private var nativeRootFixpointPending = false

    internal fun beginRootFixpoint(): Iterator<Unit> = sequence {
        check(nativeEngine == null)
        check(!rootPreparationStarted)
        rootPreparationStarted = true
        if (!seeded) return@sequence
        conflictSeedFactors.clear()
        val queue = factorQueue
        queue.begin(totalFactorCount)
        for (fid in 0 until totalFactorCount) {
            enqueue(queue, fid)
            if ((fid + 1) % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
    }.iterator()

    internal fun beginSeedFixpoint(includeLearned: Boolean = false): Iterator<Unit> =
        if (nativeEngine != null) emptyList<Unit>().iterator()
        else prepareDirtyWakes(includeLearned, resetQueue = true)

    private fun prepareDirtyWakes(includeLearned: Boolean, resetQueue: Boolean): Iterator<Unit> = sequence {
        check(nativeEngine == null)
        if (resetQueue) {
            conflictSeedFactors.clear()
            factorQueue.begin(totalFactorCount)
        }
        var visits = 0
        drainDirty(totalFactorCount, staged = true) {
            if (++visits % PROPAGATION_PREPARATION_BATCH_SIZE == 0) yield(Unit)
        }
        if (includeLearned) enqueueLearnedAttachments()
    }.iterator()

    internal val rootFixpointPending: Boolean
        get() = if (nativeEngine != null) nativeRootFixpointPending else (
            factorQueue.pending || pendingFiniteMutation != null || mixedRootWakesPending ||
                generalLearnedClauses?.hasRootFixpointWork == true ||
                basePbRows?.hasWork == true ||
                generalPbRows?.let { it.hasPending || it.bcpHead < boolPinOrder.size } == true
            )

    private val mixedRootWakesPending: Boolean get() = nativeBaseClauses?.let {
        it.bcpHead < boolPinOrder.size || mixedBaseWakes != null || dirtyBools.isNotEmpty()
    } == true

    internal val rootFixpointStarted: Boolean get() = rootPreparationStarted

    internal fun advanceRootFixpoint(cancellation: ExecutionControl): IntArray? {
        nativeEngine?.let { return advanceNativeRootFixpoint(it, cancellation) }
        if (!seeded) return conflictLevels ?: emptyIntArray()
        val start = monotonicNanos()
        finiteWork.cancellation = cancellation
        try {
            val basePb = basePbRows
            if (basePb != null && basePb.hasPendingConflict && !runCancelled) {
                return basePb.propagate(
                    cancellation, 0, cancelIsPause = true, maxSteps = PROPAGATION_PREPARATION_BATCH_SIZE,
                )
            }
            if (pendingFiniteMutation != null) {
                try {
                    completePendingFiniteMutation()
                } catch (_: FinitePropagationInterrupted) {
                    return null
                }
                drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
            }
            val flatClauses = generalLearnedClauses
            if (flatClauses != null && flatClauses.hasRootFixpointWork && !runCancelled) {
                val conflict = flatClauses.propagate(
                    cancellation, 0, cancelIsPause = true, maxSteps = PROPAGATION_PREPARATION_BATCH_SIZE,
                )
                if (conflict != null) return conflict
                drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
                if (flatClauses.hasRootFixpointWork) return null
            }
            val native = nativeBaseClauses
            if (native != null && mixedRootWakesPending) {
                val conflict = advanceMixedRootWakes(native, cancellation)
                if (conflict != null || mixedRootWakesPending) return conflict
            }
            if (basePb != null && basePb.hasWork && !runCancelled) {
                val conflict = basePb.propagate(
                    cancellation, 0, cancelIsPause = true, maxSteps = PROPAGATION_PREPARATION_BATCH_SIZE,
                )
                if (conflict != null) return conflict
                if (basePb.hasWork) return null
                drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
            }
            val pbRows = generalPbRows
            if (pbRows != null && (pbRows.hasPending || pbRows.bcpHead < boolPinOrder.size) && !runCancelled) {
                val conflict = pbRows.propagate(cancellation, 0)
                if (conflict != null) return conflict
                if (runCancelled) return null
                drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
            }
            return fireQueue(
                cancellation !== ExecutionControl.Never, 0, cancellation, false,
                maxFires = PROPAGATION_PREPARATION_BATCH_SIZE, cancelIsPause = true,
            )
        } finally {
            propagationNanos += monotonicNanos() - start
        }
    }

    private fun advanceNativeRootFixpoint(native: NativeSatState, cancellation: ExecutionControl): IntArray? {
        if (!seeded) return conflictLevels ?: emptyIntArray()
        val start = monotonicNanos()
        finiteWork.cancellation = cancellation
        try {
            val stopAt = native.bcpHead.toLong() + PROPAGATION_PREPARATION_BATCH_SIZE
            val batchQuantum = minOf(
                cancellation.stopPolling?.quantum ?: PROPAGATION_PREPARATION_BATCH_SIZE,
                PROPAGATION_PREPARATION_BATCH_SIZE,
            )
            var paused = false
            val batch = object : ExecutionControl(cancellation) {
                override val stopPolling = StopPolling(batchQuantum)
                override fun isCancelled(): Boolean {
                    if (cancellation() || native.bcpHead >= stopAt) {
                        paused = true
                        return true
                    }
                    return false
                }
            }
            val conflict = fireNative(native, false, batch)
            if (conflict != null) {
                nativeRootFixpointPending = false
                return conflict
            }
            if (paused) {
                runCancelled = false
                nativeRootFixpointPending = true
            } else {
                nativeRootFixpointPending = false
            }
            return null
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
        cancellation: ExecutionControl,
        skipExpensiveBake: Boolean,
    ): IntArray? {
        // The atom store, channeling flush, factor queue and dirty-var drains are inert without integer
        // variables, so the native lane bypasses them.
        nativeEngine?.let { return fireNative(it, allFactors, cancellation) }
        // Old seeds would otherwise leak into a new conflict's core.
        conflictSeedFactors.clear()
        val factorCount = totalFactorCount
        factorQueue.begin(factorCount)
        val pollable = cancellation !== ExecutionControl.Never
        // Full propagation is one-shot, so it polls from the first fire. The per-node path defers the poll past
        // the fire floor, so a small fixpoint and resumable slicing are never cut mid-propagation.
        val floor = if (allFactors) 0 else cancelFloor
        if (rootBoolWakeOccurrences != null) rootWakeThrough = if (allFactors) -1 else Int.MAX_VALUE
        seedQueue(allFactors, factorCount, initialFactor)
        enqueueLearnedAttachments()
        return fireSharedFixpoint(pollable, floor, cancellation, skipExpensiveBake)
    }

    internal fun runAttachedParityFixpoint(cancellation: ExecutionControl): IntArray? {
        val start = monotonicNanos()
        val previousFloor = cancelFloor
        cancelFloor = 0
        finiteWork.cancellation = cancellation
        try {
            return drainFixpoint(false, -1, cancellation, false)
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
        val basePb = basePbRows
        val pbRows = generalPbRows
        val parities = attachedParities
        do {
            if (basePb != null && basePb.hasPendingConflict && !runCancelled) {
                val conflict = basePb.propagate(cancellation, floor)
                if (conflict != null) return conflict
                if (runCancelled) return null
            }
            if (pendingFiniteMutation != null && !runCancelled) {
                try {
                    completePendingFiniteMutation()
                } catch (_: FinitePropagationInterrupted) {
                    runCancelled = true
                    return null
                }
                drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
            }
            val flatClauses = generalLearnedClauses
            if (flatClauses != null && flatClauses.hasWork && !runCancelled) {
                val conflict = flatClauses.propagate(cancellation, floor)
                if (conflict != null) return conflict
                if (runCancelled) return null
                drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
            }
            if (native != null && native.bcpHead < boolPinOrder.size && !runCancelled) {
                val conflict = native.propagate(false, cancellation)
                if (conflict != null) return conflict
                if (runCancelled) return null
                drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
            }
            if (basePb != null && basePb.hasWork && !runCancelled) {
                val conflict = basePb.propagate(cancellation, floor)
                if (conflict != null) return conflict
                if (runCancelled) return null
                drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
            }
            if (pbRows != null && (pbRows.hasPending || pbRows.bcpHead < boolPinOrder.size) && !runCancelled) {
                val conflict = pbRows.propagate(cancellation, floor)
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
        } while ((generalLearnedClauses?.hasWork == true) ||
            (native != null && native.bcpHead < boolPinOrder.size) ||
            (basePb != null && basePb.hasWork) ||
            (pbRows != null && (pbRows.hasPending || pbRows.bcpHead < boolPinOrder.size)) ||
            (parities != null && (factorQueue.pending || dirtyBools.isNotEmpty())))
        return null
    }

    internal fun deferUnfiredAttachments() {
        nativeRootFixpointPending = false
        // The implicit prefix contains only base factors, which never defer learned attachments.
        factorQueue.drainExplicit { deferLearnedAttachment(it) }
        generalLearnedClauses?.deferUnfired()
    }

    private fun enqueueLearnedAttachments() {
        generalLearnedClauses?.activatePending()
        for (i in 0 until learned.pendingAttach.size) {
            val fid = learned.pendingAttach[i]
            val index = fid - baseFactorCount
            if (index !in 0 until learned.size || learned.retiredOf(index)) continue
            learned.clearStage(index, LearnedRowStage.PENDING_ATTACH)
            propEnq(fid)
        }
        learned.pendingAttach.clear()
    }

    private fun seedQueue(allFactors: Boolean, factorCount: Int, initialFactor: Int) {
        if (allFactors) {
            val queue = factorQueue
            for (fid in queue.seedPrefix(baseFactorCount) until factorCount) enqueue(queue, fid)
            return
        }
        // Capped: a stale id from before a forget can linger in the pre-run queue.
        drainDirtyIntoQueue(atomFactorCap = factorCount)
        // A freshly added clause's watches have not been triggered, so without this seed it would sit dormant.
        if (initialFactor in 0 until factorCount) propEnq(initialFactor)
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
        val queue = factorQueue
        while (queue.pending) {
            if (runCancelled) return null
            if (maxFires != Int.MAX_VALUE && fireCount >= maxFires) return null
            // Only a runaway fixpoint (an O(span) bound crawl, millions of fires) needs the deadline inside
            // propagation; normal per-node fixpoints and resumable slicing stay below the fire floor.
            if (pollable) {
                if (fireCount >= floor && (fireCount and PROPAGATION_CANCEL_POLL_MASK) == 0 && cancellation()) {
                    if (!cancelIsPause) runCancelled = true
                    return null
                }
            }
            fireCount++
            val schedule = queue.schedule
            val fid = queue.remove({ work += it }) { factorAt(it).propagationFamily() }
            if (fid > rootWakeThrough) rootWakeThrough = fid
            val f = liveFactorAt(fid)
            if (f == null) {
                work++
                continue
            }
            // Cheap bake: defer an expensive factor's first fire (heavy state build + sweep) to the
            // first search fire. It re-enqueues if a cheap factor later wakes it, and is skipped again.
            if (skipExpensiveBake && f.expensiveBake) continue
            val before = work
            work++
            currentLevel = if (queue.lastRemovedAtCurrentLevel) levelToDecisionVar.size else effectiveLevelFor(f, fid)
            if (fid >= baseFactorCount) noteLearnedAssertion(fid)
            currentFactor = fid
            conflictLevels = null
            failureReason = null
            val propagated = try {
                finiteMutationInterruptible = f is InterruptiblePropagator
                f.propagate(this, fid)
            } catch (_: FinitePropagationInterrupted) {
                (f as? InterruptiblePropagator)?.interrupted(this, fid)
                enqueue(queue, fid)
                if (pendingFiniteMutation != null) runCancelled = !cancelIsPause
                else if (!cancelIsPause) runCancelled = true
                conflictLevels = null
                return null
            } finally {
                finiteMutationInterruptible = false
                schedule?.observe(f.propagationFamily(), work - before)
            }
            if (runCancelled) {
                enqueue(queue, fid)
                return null
            }
            if (!propagated) {
                // The failing factor is always in the core, even when it failed without pinning anything.
                seedConflictFactor(fid)
                return conflictLevels ?: factorVarsConflictLevels(fid)
            }
            // Post-fire wakes are always in range, so the atom-factor cap is inert here.
            drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
            if (!cancelIsPause) {
                val flatClauses = generalLearnedClauses
                if (flatClauses != null && flatClauses.hasWork) {
                    val flatConflict = flatClauses.propagate(cancellation, floor)
                    if (flatConflict != null) return flatConflict
                    if (runCancelled) return null
                    drainDirtyIntoQueue(atomFactorCap = Int.MAX_VALUE)
                }
            }
        }
        return null
    }

    // `atomFactorCap` bounds atom-woken ids: a stale id from before a forget can linger in the pre-run queue.
    private fun drainDirtyIntoQueue(atomFactorCap: Int) {
        drainDirty(atomFactorCap, staged = false) {}
    }

    // Staged work yields between postings. A synchronous drain charges whole occurrence lists at once.
    private inline fun drainDirty(atomFactorCap: Int, staged: Boolean, visit: () -> Unit) {
        val queue = factorQueue
        val pins = assignments
        while (true) {
            val v = pollDirtyBool()
            if (v < 0) break
            if (!enqueueForBoolChange(queue, pins, v, staged, visit)) return
            visit()
        }
        while (true) {
            val v = pollDirtyInt()
            if (v < 0) break
            enqueueForIntChange(queue, v, staged, visit)
            visit()
        }
        val dirty = atoms.dirtyFactors
        while (dirty.isNotEmpty()) {
            val fid = dirty.removeFirst()
            if (fid in 0 until atomFactorCap) enqueue(queue, fid)
            visit()
        }
    }

    // A clause fires only on a literal falsified at the current level, so it takes that level without a scan on the
    // BCP hot path.
    private fun effectiveLevelFor(f: Propagator, fid: Int): Int {
        val cap = levelToDecisionVar.size
        if (cap == 0) return 0
        return when {
            f is ClausePropagator || f === IndexedPresolveClausePropagator || f is ObjectiveCutoffPropagator -> cap

            // A learned non-clause constraint lives in the learned store; read its footprint off the propagator.
            fid >= baseFactorCount && f is LearnedPropagator -> maxLevelForVars(f.boolVars, f.intVars)

            fid < baseFactorCount && f is CrossFactorPropagator ->
                maxLevelForVars(problem.factors[fid].boolVars, f.premiseIntVars)

            else -> {
                val factor = problem.factors[fid]
                maxLevelForVars(factor.boolVars, factor.intVars)
            }
        }
    }

    private inline fun enqueueForBoolChange(
        queue: PropagationQueue,
        pins: BooleanAssignments,
        v: Int,
        staged: Boolean,
        visit: () -> Unit,
    ): Boolean {
        val cap = levelToDecisionVar.size
        val atCurrentLevel = cap > 0 && booleanReasons.levelAt(v) >= cap
        if (rootBoolWakeOccurrences == null) {
            val occurrences = nonBoolWatcherOcc[v]
            if (!staged) work += occurrences.size
            for (fid in occurrences) {
                if (staged) work++
                enqueueBoolOccurrence(queue, fid, v, atCurrentLevel)
                visit()
            }
        } else if (!enqueueRootOccurrences(queue, v)) return false
        val falseLit = Lit.make(v, !pins.valueAt(v))
        boolRowAdvisors?.let { advisors ->
            val posting = advisors[falseLit]
            work += advisors.lookupWork
            if (posting != null) {
                for (i in 0 until posting.size) {
                    work++
                    val row = posting.advisor(i) ?: continue
                    if (row.advise(this, posting.term(i))) enqueue(queue, posting.factor(i), atCurrentLevel)
                    visit()
                }
            }
        }
        val index = if (staged) watches else initializedWatches ?: return true
        index.forEach(falseLit, { if (!staged) work += it }) { factor, blocker ->
            if (staged) work++
            // A true blocker proves the clause satisfied without dereferencing it.
            if (blocker == NO_BLOCKER || !litTrue(blocker)) enqueue(queue, factor, atCurrentLevel)
            visit()
        }
        return true
    }

    private fun enqueueRootOccurrences(queue: PropagationQueue, v: Int): Boolean {
        try {
            val occurrences = checkNotNull(rootBoolWakeOccurrences).value
            // Every source occurrence is charged, including repeated mentions and already queued factors.
            work += occurrences.count(v)
            val scan = rootWakeScan ?: ScanMeter(finiteWork.cancellation).also { rootWakeScan = it }
            occurrences.forEachWake(v, rootWakeThrough, scan, { queue.contains(it) }) { enqueue(queue, it) }
        } catch (_: FinitePropagationInterrupted) {
            runCancelled = true
            return false
        }
        return true
    }

    private fun enqueueBoolOccurrence(queue: PropagationQueue, fid: Int, variable: Int, atCurrentLevel: Boolean) {
        if (nativeBaseClauses != null) {
            val sum = baseFactors[fid] as? ReifiedSumPropagator
            if (sum?.wakesOnBoolPin(this, variable) == false) return
        }
        enqueue(queue, fid, atCurrentLevel)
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
    private inline fun enqueueForIntChange(queue: PropagationQueue, v: Int, staged: Boolean, visit: () -> Unit) {
        val cap = levelToDecisionVar.size
        val atCurrentLevel = cap > 0 && intLevel[v] >= cap
        val occurrences = nonIntEventWatcherOcc[v]
        if (!staged) work += occurrences.size
        for (fid in occurrences) {
            if (staged) work++
            enqueue(queue, fid, atCurrentLevel)
            visit()
        }
        val events = intEvents
        if (events.dirtyKinds.isEmpty()) return
        val mask = events.dirtyKinds[v]
        if (mask == 0) return
        events.dirtyKinds[v] = 0
        for (kind in 0 until IntEvent.COUNT) {
            if (mask and (1 shl kind) == 0) continue
            if (staged) adviseLearnedRows(v, kind)
            events.forEachWatcher(IntEvent.pack(v, kind), !staged, { work += it }, { fid, row, term ->
                work++
                if (row.advise(this, term)) enqueue(queue, fid, atCurrentLevel)
            }) { fid ->
                work++
                enqueue(queue, fid, atCurrentLevel)
                accumulateDirtyVar(fid, v)
                visit()
            }
        }
    }

    // The seed fixpoint wakes base subscribers only, but every bound move must reach a summed activity.
    private fun adviseLearnedRows(v: Int, kind: Int) {
        val overflow = intEvents.overflow ?: return
        if (overflow.subscribedKinds and (1 shl kind) == 0) return
        val posting = overflow[IntEvent.pack(v, kind)] ?: return
        for (i in 0 until posting.size) {
            work++
            val row = posting.advisor(i) ?: continue
            if (row.advise(this, posting.term(i))) propEnq(posting.factor(i))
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

    internal fun clearIntEventDirtyVars(factorId: Int) {
        if (intEvents.dirtyVars.isEmpty()) return
        val list = intEvents.dirtyVars[factorId] ?: return
        if (list.size == 0) return
        list.clear()
        intEvents.dirtyMark[factorId]?.clear()
    }

    internal inline fun anyIntEventDirtyVar(factorId: Int, predicate: (Int) -> Boolean): Boolean {
        if (intEvents.dirtyVars.isEmpty()) return false
        val list = intEvents.dirtyVars[factorId] ?: return false
        val size = list.size
        if (size == 0) return false
        var matched = false
        try {
            for (i in 0 until size) {
                if (predicate(list[i])) {
                    matched = true
                    break
                }
            }
        } finally {
            list.clear()
            intEvents.dirtyMark[factorId]?.clear()
        }
        return matched
    }
}
