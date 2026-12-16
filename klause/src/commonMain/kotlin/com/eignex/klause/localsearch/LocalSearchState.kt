package com.eignex.klause.localsearch

import com.eignex.klause.factor.DEFAULT_VIOLATION_SOFT_CAP
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.randomValue
import com.eignex.klause.localsearch.movesource.ViolatedRepairs
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.AssignmentCheckCapability
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.executionCapabilities
import com.eignex.klause.solver.objective.BooleanObjectiveDelta
import com.eignex.klause.solver.objective.FunctionalObjective
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntSwapSet
import com.eignex.util.collections.MutableIntIntMap
import kotlin.random.Random

// Hundreds of implied rows then weigh about as much as a handful of structural ones, so early descent follows
// the real feasible region.
internal const val IMPLIED_FACTOR_INITIAL_WEIGHT: Double = 0.1

// Real-set moves between scheduled re-summations of the rows over continuous columns.
private const val REAL_REFRESH_INTERVAL: Int = 4096

// Bits of the widest anchored draw: values within about a million of the anchor.
private const val ANCHOR_BITS: Int = 20

/**
 * Mutable state of an ongoing solve. Owns the [Assignment], the violated-factor set, the
 * per-factor scratch arrays ([intPayload], [refPayload]), and the aggregated hard cost.
 */
class LocalSearchState private constructor(
    /** The model being searched. */
    val model: LocalSearchModel,
    /** Search RNG. */
    val rng: Random,
    /** Variables pinned for this search. */
    var assumptions: Assumptions,
    /** Local-search projection for this state. */
    val projection: LocalSearchProblem,
    buffers: LocalSearchBuffers,
) {
    constructor(
        model: LocalSearchModel,
        rng: Random,
        assumptions: Assumptions = Assumptions.None,
        projection: LocalSearchProblem = model.openProjection(),
    ) : this(model, rng, assumptions, projection, LocalSearchBuffers.preparation(projection).filterNotNull().first())

    internal companion object {
        fun preparation(
            model: LocalSearchModel,
            rng: Random,
            assumptions: Assumptions,
            projection: LocalSearchProblem,
        ): Sequence<LocalSearchState?> = sequence {
            for (buffers in LocalSearchBuffers.preparation(projection)) {
                yield(buffers?.let { LocalSearchState(model, rng, assumptions, projection, it) })
            }
        }
    }

    /** A search over the finite model [problem]. */
    constructor(
        problem: BakedProblem,
        rng: Random,
        assumptions: Assumptions = Assumptions.None,
    ) : this(LocalSearchModel.of(problem), rng, assumptions)

    /** The problem being searched. */
    val problem: Problem get() = model.problem

    /** Domains this search moves over, aliased from the model and never narrowed. */
    val rootDomains: Array<IntDomain> = model.domains

    /** The current variable assignment. */
    val assignment: Assignment = buffers.assignment

    /** Invariant ids currently violated (degree > 0). */
    val violated: IntSwapSet = buffers.violated

    /** Per-invariant graded violation degree, the source of [violated] membership (`degree > 0`) and [cost]. */
    val factorDegree: IntArray
        get() = denseDegree ?: IntArray(problem.numFactors).also { values ->
            clauseDegrees?.forEachSet { values[it] = 1 }
            denseDegree = values
            clauseDegrees = null
        }

    private var denseDegree = buffers.factorDegree
    private var clauseDegrees = if (denseDegree == null) Bits(problem.numFactors) else null

    internal fun degree(id: Int): Int = denseDegree?.get(id) ?: if (checkNotNull(clauseDegrees)[id]) 1 else 0

    private fun setDegree(id: Int, degree: Int) {
        val dense = denseDegree
        if (dense != null) dense[id] = degree
        else if (degree == 0) checkNotNull(clauseDegrees).clear(id) else checkNotNull(clauseDegrees).set(id)
    }

    private var denseIntPayload = buffers.intPayload
    private var clauseCounts = if (denseIntPayload == null) MutableIntIntMap() else null
    val intPayload: IntArray
        get() = denseIntPayload ?: IntArray(problem.numFactors).also { values ->
            clauseCounts?.forEach { id, count -> values[id] = count }
            denseIntPayload = values
            clauseCounts = null
        }

    internal fun clauseCount(id: Int): Int = denseIntPayload?.get(id) ?: checkNotNull(clauseCounts).getOrDefault(id, 0)

    internal fun setClauseCount(id: Int, count: Int) {
        val dense = denseIntPayload
        if (dense != null) dense[id] = count
        else if (count != 0) checkNotNull(clauseCounts).put(id, count) else checkNotNull(clauseCounts).remove(id)
    }

    /** Per-factor `Long` scratch for weighted sums that can exceed the range of a 32-bit accumulator. */
    val longPayload: LongArray by lazy(LazyThreadSafetyMode.NONE) {
        buffers.longPayload ?: LongArray(problem.numFactors)
    }
    val refPayload: Array<Any?> by lazy(LazyThreadSafetyMode.NONE) {
        buffers.refPayload ?: arrayOfNulls(problem.numFactors)
    }

    /** Per-factor `Double` scratch for rows over continuous columns, which keep their running sum in
     *  floating point; empty for a model with no continuous column. */
    val doublePayload: DoubleArray = buffers.doublePayload

    // Factors that read a continuous column; their floating-point sums drift and are refreshed from scratch.
    private val realFactors: IntArray by lazy(LazyThreadSafetyMode.NONE) {
        if (problem.numRealVars == 0) emptyIntArray() else realFactorIds()
    }

    // Real-set moves applied since the real rows were last re-summed from scratch.
    private var realMovesSinceRefresh = 0

    /** Buffer that strategies push candidate moves into. */
    val moveSink: MoveSink = MoveSink(assumptions)

    internal val repairChainDegrees: RepairChainDegrees by lazy(LazyThreadSafetyMode.NONE) { RepairChainDegrees() }
    internal val repairChainFirsts: MoveSink by lazy(LazyThreadSafetyMode.NONE) { MoveSink() }
    internal val repairChainProposals: MoveSink by lazy(LazyThreadSafetyMode.NONE) { MoveSink() }

    // Clause degrees are binary, so their maintained break/make counts sum the exact raw delta.
    internal val repairChainClauseOnly: Boolean by lazy(LazyThreadSafetyMode.NONE) {
        if (projection.clauseScoring != null) return@lazy true
        projection.selection?.builtInScoring != false && problem.factors.all { it is Clause }
    }

    /** The problem's scoring invariants in factor order. */
    val factors: Array<out Invariant> get() = projection.invariants
    internal fun invariant(id: Int): Invariant = projection.invariant(id)
    internal val hasSteppedInvariants: Boolean = projection.hasSteppedInvariants

    internal var phaseTimer: LocalSearchPhaseTimer? = null
    internal var inspectionWork: WorkMeter? = null
    internal var repairWork: WorkMeter? = null
    internal var circuitCompletion: CircuitMoveCompletion? = null

    /** Per-invariant dynamic constraint weights and their class-normalised baseline. */
    val weights: FactorWeightBook = FactorWeightBook(problem, compact = projection.clauseScoring != null)

    /** Optimize-phase objective view: the injected objective, shaping lambda, and objective-hot-spot
     *  int-var bias. */
    val shaping: ObjectiveShaping = ObjectiveShaping()

    /** Tabu / activity bookkeeping: the accepted-move clock, last-touched stamps, and touch counts. */
    val tabu: TabuBook = buffers.tabu

    /** Implicit-solving setup: elected globals, disjoint seed set, owner map, implication graph. */
    val seeding: ImplicitSeeding = ImplicitSeeding(problem, projection)

    /** Seeds every [ImplicitSeeding.implicitSeedFactors] global feasibly, skipping vars frozen by [assumptions];
     *  the caller must [recompute] afterwards. */
    fun seedImplicitFeasible() = seeding.seedImplicitFeasible(this)

    /** Accepted-move step counter (the search clock); see [TabuBook.step]. */
    val step: Long get() = tabu.step

    // Walks that never query Boolean break/make scores avoid their initialization and maintenance cost.
    private val cachedBoolBreakCount: IntArray by lazy(LazyThreadSafetyMode.NONE) { IntArray(problem.numBoolVars) }
    private val cachedBoolMakeCount: IntArray by lazy(LazyThreadSafetyMode.NONE) { IntArray(problem.numBoolVars) }
    private var boolScoresInitialized = false
    internal val boolBreakCount: IntArray
        get() {
            initializeBoolScores()
            return cachedBoolBreakCount
        }
    internal val boolMakeCount: IntArray
        get() {
            initializeBoolScores()
            return cachedBoolMakeCount
        }

    private fun initializeBoolScores() {
        if (boolScoresInitialized) return
        boolScoresInitialized = true
        addAllBreakMake()
    }

    /** Aggregated hard cost `Σ factorDegree`, zero iff feasible; a `Long` so many large residuals cannot overflow. */
    var cost: Long = 0L
        internal set

    /** Lowest [cost] this state has seen, kept across [restart] so aspiration can use the all-time minimum. */
    var bestCostSeen: Long = Long.MAX_VALUE
        internal set

    internal var booleanRepairs: BooleanRepairClosure? = null
    internal var compoundTally: CompoundTally? = null

    /** Soft cap for `compressViolation` shared by every graded factor; set once per solve before [recompute]. */
    var violationSoftCap: Int = DEFAULT_VIOLATION_SOFT_CAP
        internal set

    /** Configuration-checking flag per Boolean variable: true when a neighbour changed since its last flip, so
     *  re-flipping it is no cycle. S. Cai, K. Su, "Local search for Boolean Satisfiability with configuration
     *  checking and subscore", Artificial Intelligence 204, 2013, https://doi.org/10.1016/j.artint.2013.09.001. */
    val boolConfChange: BooleanArray
        get() = denseBoolConfChange ?: BooleanArray(problem.numBoolVars) { boolConfigurationChanged(it) }.also {
            denseBoolConfChange = it
            unchangedBools = null
        }

    private var denseBoolConfChange = buffers.boolConfChange
    private var unchangedBools = if (denseBoolConfChange == null) Bits(problem.numBoolVars) else null

    internal fun boolConfigurationChanged(id: Int): Boolean =
        denseBoolConfChange?.get(id) ?: !checkNotNull(unchangedBools)[id]

    private var configurationJournal: MutableIntIntMap? = null

    internal fun <T> withTemporaryConfiguration(block: () -> T): T {
        check(configurationJournal == null)
        val journal = MutableIntIntMap()
        configurationJournal = journal
        return try {
            block()
        } finally {
            configurationJournal = null
            journal.forEach { slot, previous ->
                if (slot < problem.numBoolVars) markBoolConfiguration(slot, previous != 0)
                else intConfChange[slot - problem.numBoolVars] = previous != 0
            }
        }
    }

    private fun rememberConfiguration(slot: Int, current: Boolean, changed: Boolean) {
        val journal = configurationJournal ?: return
        if (current != changed && !journal.containsKey(slot)) journal.put(slot, if (current) 1 else 0)
    }

    private fun markIntConfiguration(id: Int, changed: Boolean) {
        if (configurationJournal != null) rememberConfiguration(problem.numBoolVars + id, intConfChange[id], changed)
        intConfChange[id] = changed
    }

    private fun markBoolConfiguration(id: Int, changed: Boolean) {
        if (configurationJournal != null) rememberConfiguration(id, boolConfigurationChanged(id), changed)
        val dense = denseBoolConfChange
        if (dense != null) dense[id] = changed
        else if (changed) checkNotNull(unchangedBools).clear(id) else checkNotNull(unchangedBools).set(id)
    }

    /** Configuration-Checking flag per integer variable. See [boolConfChange]. */
    val intConfChange: BooleanArray = buffers.intConfChange

    private val probe = LocalSearchProbe(this)
    private val moveIntSeeds = IntArrayList(2)
    private val moveBoolSeeds = IntArrayList(2)
    private var definitionTraversal: DefinitionTraversal? = null
    private var definitionValues: DefinitionValues? = null
    private var moveActive = false
    private var repairInitializing = false
    private var trackedMoveStarted = false

    internal fun scoringPick(cancellation: ExecutionControl, pick: () -> Move?): Move? =
        probe.scoringPick(cancellation, pick)

    internal fun checkScoringWork() {
        if (!moveActive && !probe.active) probe.checkScoringWork()
    }

    // Repair keeps payloads and scores current, but its transient activity epoch is discarded.
    internal fun repairInitialization(repair: () -> Unit) {
        val wasInitializing = repairInitializing
        repairInitializing = true
        try {
            repair()
        } finally {
            repairInitializing = wasInitializing
            resetStepCounters()
        }
    }

    /** Reset to a fresh random assignment and reinitialise all factors. */
    fun restart() {
        randomizeAssignment()
        recompute()
    }

    internal fun randomizeAssignment() {
        assignment.randomize(rng, rootDomains)
        if (model.anchoredSampling) {
            for (v in rootDomains.indices) assignment.setInt(v, anchoredValue(rootDomains[v], rootDomains[v].clamp(0L)))
        }
        // Overwrite the assumed slots so the assignment starts consistent with the caller's pins.
        assumptions.forEachBool { id, value ->
            if (assignment.boolValue(id) != value) assignment.flipBool(id)
        }
        assumptions.forEachInt { id, value -> assignment.setInt(id, value) }
        for (r in 0 until problem.numRealVars) assignment.setReal(r, startingReal(r))
        resetStepCounters()
    }

    internal fun initialAssignmentSteps(sample: Sample?): Sequence<Unit> = sequence {
        val carried = sample != null && sample.numBoolVars == problem.numBoolVars &&
            sample.numIntVars == problem.numIntVars
        if (carried) {
            for (b in 0 until problem.numBoolVars) {
                assignment.setBool(b, checkNotNull(sample).boolValue(b))
                if ((b + 1) % INITIALIZATION_BATCH == 0) yield(Unit)
            }
            for (v in rootDomains.indices) {
                assignment.setInt(v, checkNotNull(sample).intValue(v))
                if ((v + 1) % INITIALIZATION_BATCH == 0) yield(Unit)
            }
        } else {
            for (from in 0 until assignment.boolWordCount step INITIALIZATION_BATCH) {
                assignment.randomizeBoolWords(rng, from, minOf(from + INITIALIZATION_BATCH, assignment.boolWordCount))
                yield(Unit)
            }
            for (v in rootDomains.indices) {
                assignment.setInt(v, rootDomains[v].randomValue(rng))
                if ((v + 1) % INITIALIZATION_BATCH == 0) yield(Unit)
            }
            if (model.anchoredSampling) {
                for (v in rootDomains.indices) {
                    assignment.setInt(v, anchoredValue(rootDomains[v], rootDomains[v].clamp(0L)))
                    if ((v + 1) % INITIALIZATION_BATCH == 0) yield(Unit)
                }
            }
        }
        yield(Unit)
        // Pins are applied after every random draw, including the anchored pass.
        for (i in assumptions.boolKeys.indices) {
            assignment.setBool(assumptions.boolKeys[i], assumptions.boolValues[i])
            if ((i + 1) % INITIALIZATION_BATCH == 0) yield(Unit)
        }
        for (i in assumptions.intKeys.indices) {
            assignment.setInt(assumptions.intKeys[i], assumptions.intValues[i])
            if ((i + 1) % INITIALIZATION_BATCH == 0) yield(Unit)
        }
        val carriedReals = carried && checkNotNull(sample).numRealVars == problem.numRealVars
        for (r in 0 until problem.numRealVars) {
            assignment.setReal(r, if (carriedReals) checkNotNull(sample).approximateRealValue(r) else startingReal(r))
            if ((r + 1) % INITIALIZATION_BATCH == 0) yield(Unit)
        }
        // A fresh state has an empty activity epoch and configuration flags already set.
    }

    internal fun seedReals(sample: Sample) {
        val carried = sample.numRealVars == problem.numRealVars
        for (r in 0 until problem.numRealVars) {
            assignment.setReal(r, if (carried) sample.approximateRealValue(r) else startingReal(r))
        }
    }

    private fun startingReal(r: Int): Double = 0.0.coerceIn(problem.realLower[r], problem.realUpper[r])

    private fun realFactorIds(): IntArray {
        val ids = IntArrayList()
        for (fid in 0 until problem.numFactors) {
            if (invariant(fid) !== NoInvariant && problem.factors[fid].variables.reals.isNotEmpty()) ids.add(fid)
        }
        return ids.toIntArray()
    }

    /** Re-sums every row over a continuous column and reconciles its degree, bounding floating-point drift so a
     *  drifted row cannot read as satisfied when a candidate is reported. */
    fun refreshRealRows() {
        realMovesSinceRefresh = 0
        for (fid in realFactors) {
            adjustBoolBreakMake(fid, -1)
            invariant(fid).initialize(this, fid)
            updateViolation(fid)
            adjustBoolBreakMake(fid, +1)
        }
    }

    /** A random value of int var [v]'s domain: uniform, or near its current value under
     *  [LocalSearchModel.anchoredSampling]. */
    fun randomIntValue(v: Int): Long {
        val d = rootDomains[v]
        return if (model.anchoredSampling) anchoredValue(d, assignment.intValue(v)) else d.randomValue(rng)
    }

    // A value at a log-uniform distance below 2^ANCHOR_BITS from [near], so small steps and long jumps are both
    // drawn while the search starts and moves near the values it already holds.
    private fun anchoredValue(d: IntDomain, near: Long): Long {
        val magnitude = rng.nextLong(1L shl rng.nextInt(ANCHOR_BITS + 1))
        val target = if (rng.nextBoolean()) near + magnitude else near - magnitude
        return d.clamp(target)
    }

    /** Clear tabu / configuration-checking bookkeeping without touching the assignment, for warm-up
     *  passes that mutate the assignment via [apply] but should leave the search a fresh tabu epoch. */
    fun resetStepCounters() {
        tabu.reset()
        denseBoolConfChange?.fill(true)
        unchangedBools?.clear()
        for (i in intConfChange.indices) intConfChange[i] = true
    }

    /** Recompute cost and per-factor degrees from scratch. */
    fun recompute() {
        clearViolationState()
        initializeFactors()
        finishRecompute()
    }

    internal fun finishRecompute() {
        boardCoverage.invalidate()
        assignmentRevision++
        definitionValues?.clear()
        // Initialize break/make vectors from factor deltas (payloads are current after initialize()).
        if (boolScoresInitialized) addAllBreakMake()
        if (cost < bestCostSeen) bestCostSeen = cost
    }

    // The passes of [recompute] are separate methods: each loops over every factor or variable, and one body
    // holding them all is compiled again on-stack for each loop it enters.
    internal fun clearViolationState() {
        violated.clear()
        cost = 0L
        if (boolScoresInitialized) {
            cachedBoolBreakCount.fill(0)
            cachedBoolMakeCount.fill(0)
        }
    }

    internal fun initializeFactors(from: Int = 0, end: Int = problem.numFactors) {
        for (id in from until end) {
            val factor = invariant(id)
            factor.initialize(this, id)
            val deg = factor.violationDegree(this, id)
            setDegree(id, deg)
            if (deg > 0) {
                violated.add(id)
                cost += deg
            }
        }
    }

    private fun addAllBreakMake() {
        for (id in 0 until problem.numFactors) adjustBoolBreakMake(id, +1)
    }

    /** Definitional cone index; when set, [apply] re-evaluates the affected cone after every move. */
    var invariants: InvariantNetwork? = null
        set(value) {
            check(!probe.active && !moveActive) { "cannot replace definitions during a move" }
            field = value
            definitionTraversal = null
            definitionValues = null
            moveSink.setInvariants(value)
            boardCoverage.invalidate()
        }

    /** Apply [move], updating cost and payloads incrementally; when [invariants] is set, the
     *  affected definitional cone is propagated afterwards through the same primitives. */
    fun apply(move: Move) = commitMove { applyWithDefinitions(move, null) }

    internal fun greedyBoolFlip(variable: Int) {
        val scoring = projection.clauseScoring
        val before = cost
        if (scoring == null || invariants != null || boolScoresInitialized) {
            val move = Move.BoolFlip(variable)
            apply(move)
            if (cost > before) apply(move)
            return
        }
        check(repairInitializing)
        commitMove {
            applyGreedyClauseFlip(scoring, variable)
            if (cost > before) applyGreedyClauseFlip(scoring, variable)
        }
    }

    private fun applyGreedyClauseFlip(scoring: ClauseScoring, variable: Int) {
        assignmentRevision++
        assignment.flipBool(variable)
        projection.booleanOccurrences.forEach(variable) { id ->
            updateViolation(id, scoring[id].applyBoolFlipDegree(this, id, variable))
        }
    }

    private inline fun commitMove(apply: () -> Unit) {
        check(!probe.active && !moveActive) { "local-search moves cannot be nested" }
        val revisionBefore = assignmentRevision
        moveActive = true
        trackedMoveStarted = false
        try {
            apply()
            if (cost < bestCostSeen) bestCostSeen = cost
        } finally {
            if (assignmentRevision != revisionBefore) boardCoverage.invalidate()
            moveActive = false
        }
    }

    internal fun applyWithDefinitions(move: Move, affected: IntArrayList?) {
        applyCore(move)
        val net = invariants ?: return
        propagateInvariants(net, move, affected)
    }

    internal fun applySteps(move: Move): Sequence<Unit> = sequence {
        check(!probe.active && !moveActive) { "local-search moves cannot be nested" }
        val revisionBefore = assignmentRevision
        moveActive = true
        trackedMoveStarted = false
        try {
            applyCoreSteps(move)
            val net = invariants
            if (net != null) {
                collectMoveSeeds(move)
                val nodes = affectedDefinitions(net)
                val values = definitionValues ?: DefinitionValues(net).also { definitionValues = it }
                val traversal = checkNotNull(definitionTraversal)
                if (traversal.prefersNodeScan()) {
                    for (position in 0 until nodes.size) {
                        val idx = nodes[position]
                        if (values.pending.get(idx)) propagateDefinitionSteps(net, values, idx)
                        if (position % LOCAL_SEARCH_OPERATION_BATCH == 0) yield(Unit)
                    }
                } else {
                    var next = traversal.nextPending(values.pending, 0)
                    while (next >= 0) {
                        val idx = next
                        propagateDefinitionSteps(net, values, idx)
                        next = traversal.nextPending(values.pending, idx + 1)
                        yield(Unit)
                    }
                }
            }
            if (cost < bestCostSeen) bestCostSeen = cost
        } finally {
            if (assignmentRevision != revisionBefore) boardCoverage.invalidate()
            moveActive = false
        }
    }

    private suspend fun SequenceScope<Unit>.applyCoreSteps(move: Move) {
        when (move) {
            is Move.IntSet -> yieldAll(applyIntSetSteps(move.varId, move.newValue))
            is Move.Compound -> for (part in move.parts) applyCoreSteps(part)
            else -> applyCore(move)
        }
    }

    private suspend fun SequenceScope<Unit>.propagateDefinitionSteps(
        net: InvariantNetwork,
        values: DefinitionValues,
        idx: Int,
    ) {
        val node = net.node(idx)
        if (if (node.outIsBool) assumptions.isFrozenBool(node.out) else !moveSink.allowsDefinedInt(node.out)) return
        val value = values.eval(idx, assignment, rootDomains)
        if (value != DefinitionalSweep.SweepNode.NO_WRITE) {
            if (node.outIsBool) {
                if (assignment.boolValue(node.out) != (value != 0L)) applyBoolFlip(node.out)
            } else if (assignment.intValue(node.out) != value) {
                yieldAll(applyIntSetSteps(node.out, value))
            }
        }
        values.pending.clear(idx)
    }

    private fun applyIntSetSteps(intVar: Int, newValue: Long): Sequence<Unit> = sequence {
        val old = assignment.intValue(intVar)
        if (old == newValue) return@sequence
        definitionValues?.intChanged(intVar)
        val ids = projection.intOccurrences[intVar]
        val touched = FactorOccurrences(ids)
        retractForIntSet(touched)
        assignmentRevision++
        assignment.setInt(intVar, newValue)
        for (factorId in ids) {
            val factor = invariant(factorId)
            if (factor is SteppedIntInvariant) {
                yieldAll(factor.applyIntSetSteps(this@LocalSearchState, factorId, intVar, old))
                updateViolation(factorId, factor.violationDegree(this@LocalSearchState, factorId))
            } else {
                updateViolation(factorId, refreshIntFactor(factorId, intVar, old))
            }
            yield(Unit)
        }
        settleForIntSet(touched, intVar, old)
        trackMove(touched, problem.numBoolVars + intVar) { markIntConfiguration(intVar, changed = false) }
    }

    private fun applyCore(move: Move): Unit = when (move) {
        is Move.BoolFlip -> applyBoolFlip(move.varId)

        is Move.IntSet -> applyIntSet(move.varId, move.newValue)

        is Move.RealSet -> applyRealSet(move.varId, move.newValue)

        is Move.Compound -> {
            for (p in move.parts) {
                applyCore(p)
                probe.checkWork()
            }
        }
    }

    private fun affectedDefinitions(net: InvariantNetwork): IntArrayList {
        val traversal = definitionTraversal ?: DefinitionTraversal(net).also { definitionTraversal = it }
        return net.affectedNodes(moveIntSeeds, moveBoolSeeds, assignment, traversal)
    }

    private fun collectMoveSeeds(move: Move) {
        moveIntSeeds.clear()
        moveBoolSeeds.clear()
        fun collect(part: Move) {
            when (part) {
                is Move.BoolFlip -> moveBoolSeeds.add(part.varId)
                is Move.IntSet -> moveIntSeeds.add(part.varId)
                is Move.RealSet -> {}
                is Move.Compound -> for (p in part.parts) collect(p)
            }
        }
        collect(move)
    }

    private fun propagateInvariants(net: InvariantNetwork, move: Move, affected: IntArrayList?) {
        val nodes = affected ?: run {
            collectMoveSeeds(move)
            affectedDefinitions(net)
        }
        if (nodes.size == 0) return
        val values = definitionValues ?: DefinitionValues(net).also { definitionValues = it }
        val traversal = checkNotNull(definitionTraversal)
        if (traversal.prefersNodeScan()) {
            for (position in 0 until nodes.size) {
                val idx = nodes[position]
                if (values.pending.get(idx)) propagateDefinition(net, values, idx)
            }
            return
        }
        var next = traversal.nextPending(values.pending, 0)
        while (next >= 0) {
            val idx = next
            propagateDefinition(net, values, idx)
            next = traversal.nextPending(values.pending, idx + 1)
        }
    }

    private fun propagateDefinition(net: InvariantNetwork, values: DefinitionValues, idx: Int) {
        val n = net.node(idx)
        if (if (n.outIsBool) assumptions.isFrozenBool(n.out) else !moveSink.allowsDefinedInt(n.out)) return
        val v = values.eval(idx, assignment, rootDomains)
        if (v != DefinitionalSweep.SweepNode.NO_WRITE) {
            if (n.outIsBool) {
                if (assignment.boolValue(n.out) != (v != 0L)) applyBoolFlip(n.out)
            } else {
                if (assignment.intValue(n.out) != v) applyIntSet(n.out, v)
            }
        }
        values.pending.clear(idx)
        probe.checkWork()
    }

    /**
     * Count of factors whose violation degree increases under a primitive [move]. Compound moves
     * count factors becoming violated. Definition inputs use a reversible propagated probe;
     * other primitives read occurrence deltas or maintained Boolean scores.
     */
    fun breakScore(move: Move): Int {
        if (feedsDefinitions(move)) return evaluateMove(move).breakScore
        return when (move) {
            is Move.BoolFlip -> if (projection.clauseScoring == null) boolBreakCount[move.varId]
            else countClauseFlips(move.varId, 1)

            is Move.IntSet -> {
                var count = 0
                forEachIntFactorDelta(move.varId, move.newValue) { _, d -> if (d > 0) count++ }
                count
            }

            is Move.RealSet -> {
                var count = 0
                forEachRealFactorDelta(move.varId, move.newValue) { _, d -> if (d > 0) count++ }
                count
            }

            is Move.Compound -> evaluateMove(move).breakScore
        }
    }

    /** Count of factors whose violation degree decreases under a primitive [move]. Definition
     *  inputs use a reversible propagated probe; other primitives use occurrence deltas or
     *  maintained Boolean scores. Compound moves return zero. */
    fun makeScore(move: Move): Int {
        if (move !is Move.Compound && feedsDefinitions(move)) return evaluateMove(move).makeScore
        return when (move) {
            is Move.BoolFlip -> if (projection.clauseScoring == null) boolMakeCount[move.varId]
            else countClauseFlips(move.varId, -1)

            is Move.IntSet -> {
                var count = 0
                forEachIntFactorDelta(move.varId, move.newValue) { _, d -> if (d < 0) count++ }
                count
            }

            is Move.RealSet -> {
                var count = 0
                forEachRealFactorDelta(move.varId, move.newValue) { _, d -> if (d < 0) count++ }
                count
            }

            is Move.Compound -> 0 // Compound make rarely useful; skip the apply-revert dance.
        }
    }

    /** `breakScore(move) + shapingLambda · objectiveDelta(move)`; just the break score when shaping is off or the
     *  objective has no incremental delta, whether [LinearObjective] or [IncrementalObjective]. */
    fun shapedBreakScore(move: Move): Double = breakScore(move).toDouble() + shapedObjectiveDelta(move)

    /** `shapingLambda · objectiveDelta(move)`, or `0.0` when shaping is off or the delta is not incremental. */
    fun shapedObjectiveDelta(move: Move): Double {
        val obj = shaping.objective ?: return 0.0
        val lambda = shaping.shapingLambda
        if (lambda == 0.0 || (obj !is LinearObjective && obj !is IncrementalObjective)) return 0.0
        return lambda * checkNotNull(objectiveDelta(obj, move))
    }

    /** Unscaled objective change of [move] without committing it, or null when [obj] has no incremental path and the
     *  caller must apply and [Objective.evaluate]. */
    fun objectiveDelta(obj: Objective, move: Move): Double? {
        check(!probe.active && !moveActive) { "local-search scoring cannot be nested in a move" }
        val scored = scoringView(obj)
        if (feedsDefinitions(move)) return evaluateMove(move, scored).objectiveDelta
        return when (scored) {
            is LinearObjective -> probe.linearObjectiveDelta(move, scored)
            is FunctionalObjective -> {
                val indexed = booleanDelta.takeIf { booleanDeltaOf === scored }
                if (indexed != null) {
                    indexed.delta(assignment, move, ::checkScoringWork).also {
                        phaseTimer?.recordObjectiveScoring("indexed")
                    }
                } else scored.deltaIfApplied(assignment, move).also {
                    phaseTimer?.recordObjectiveScoring("generic")
                }
            }
            is IncrementalObjective -> scored.deltaIfApplied(assignment, move)
            else -> null
        }
    }

    private var booleanDeltaOf: FunctionalObjective? = null
    private var booleanDelta: BooleanObjectiveDelta? = null

    internal fun prepareObjectiveDelta(objective: Objective): Sequence<Unit> = sequence {
        val functional = objective as? FunctionalObjective ?: return@sequence
        val net = invariants
        val linear = functional.termForm
        if (net != null && linear != null) {
            for (maintained in functional.coneMaintenanceSteps(net::maintains)) {
                if (maintained != null) {
                    termViewOf = functional
                    termViewNetwork = net
                    termView = if (maintained) linear else null
                }
                yield(Unit)
            }
            if (termView != null) {
                phaseTimer?.recordObjectiveScoring("maintained")
                return@sequence
            }
        }
        for (prepared in functional.prepareBooleanDelta(problem.numBoolVars)) {
            if (prepared != null) {
                booleanDeltaOf = functional
                booleanDelta = prepared.evaluator
                phaseTimer?.recordObjectiveScoring(if (prepared.evaluator == null) "declined" else "prepared")
            }
            yield(Unit)
        }
    }

    internal fun feasibleObjectiveDelta(obj: Objective?, move: Move): Double {
        if (feedsDefinitions(move) && (obj is LinearObjective || obj is FunctionalObjective)) {
            return evaluateMove(move, scoringView(obj), feasibleObjective = true).objectiveDelta
        }
        if (netDelta(move) > 0L) return Double.POSITIVE_INFINITY
        return obj?.let { objectiveDelta(it, move) } ?: 0.0
    }

    // A functional objective whose every cone definition is a live network node reads its cone variables off the
    // propagated assignment, so it scores as the linear form of its terms: only probed terms change.
    private fun scoringView(objective: Objective): Objective {
        if (objective !is FunctionalObjective) return objective
        val net = invariants ?: return objective
        if (termViewOf !== objective || termViewNetwork !== net) {
            termViewOf = objective
            termViewNetwork = net
            termView = objective.termForm?.takeIf { objective.conesMaintained(net::maintains) }
        }
        return termView ?: objective
    }

    private var termViewOf: FunctionalObjective? = null
    private var termViewNetwork: InvariantNetwork? = null
    private var termView: LinearObjective? = null

    // Counts assignment changes through this state and recomputes after external writes.
    internal var assignmentRevision = 0L
        private set

    internal val boardCoverage = BoardSwapCoverage()
    internal val boardRestartInputs: BoardRestartInputs by lazy(LazyThreadSafetyMode.NONE) {
        BoardRestartInputs.capture(this)
    }

    /**
     * Sets [intVar] to [newValue] together with the sibling updates each factor on it contributes, such as the
     * indicator flips of reified single-var equalities, so the change is one move instead of a cascade of
     * violations. Returns a plain [Move.IntSet] when no sibling needs updating.
     */
    fun synthesizeChannelingMove(intVar: Int, newValue: Long): Move {
        val cur = assignment.intValue(intVar)
        if (cur == newValue) return Move.IntSet(intVar, newValue)
        val sink = ChannelingSink(intVar, newValue)
        for (fid in projection.intOccurrences[intVar]) {
            invariant(fid).contributeChanneling(this, fid, intVar, cur, newValue, sink)
        }
        sink.carryBinaryChannels(this, moveSink)
        return sink.toMove()
    }

    /** Net cost change if [move] were applied, without mutating state. */
    fun netDelta(move: Move): Long {
        if (feedsDefinitions(move)) return evaluateMove(move).netDelta
        return when (move) {
            is Move.BoolFlip -> {
                var sum = 0L
                forEachBoolFactorDelta(move.varId) { _, d -> sum += d }
                sum
            }

            is Move.IntSet -> {
                var sum = 0L
                forEachIntFactorDelta(move.varId, move.newValue) { _, d -> sum += d }
                sum
            }

            is Move.RealSet -> {
                var sum = 0L
                forEachRealFactorDelta(move.varId, move.newValue) { _, d -> sum += d }
                sum
            }

            is Move.Compound -> evaluateMove(move).netDelta
        }
    }

    /**
     * Capture a candidate's assignment through the ordinary reversible probe.
     * This explicit diagnostic performs one probe, copies the assignment and violated order, and
     * consumes no random values. It supplies heuristic grades, not source validation or a proof.
     */
    fun inspectMove(move: Move, objective: Objective? = null): LocalSearchMoveInspection {
        var sample: Sample? = null
        val violatedOrder = violated.toIntArray()
        val evaluation = try {
            evaluateMove(move, objective, capture = {
                sample = assignment.snapshot()
            })
        } finally {
            // Dense-set order determines which factor a later random index selects.
            violated.clear()
            for (id in violatedOrder) violated.add(id)
        }
        return LocalSearchMoveInspection(
            checkNotNull(sample), evaluation.netDelta,
            evaluation.weightedNetDelta, evaluation.objectiveDelta,
        )
    }

    /** `Σ factorWeights(f) · Δviolated(f)` for [move]. Allocates [FactorWeightBook.factorWeights] when untouched, so
     *  a probe checks [FactorWeightBook.allocated] first. */
    fun weightedNetDelta(move: Move): Double {
        weights.ensureInitialized()
        if (feedsDefinitions(move)) return evaluateMove(move).weightedNetDelta
        return when (move) {
            is Move.BoolFlip -> {
                var sum = 0.0
                forEachBoolFactorDelta(move.varId) { fid, d ->
                    if (d != 0) sum += weights.weight(fid) * d
                }
                sum
            }

            is Move.IntSet -> {
                var sum = 0.0
                forEachIntFactorDelta(move.varId, move.newValue) { fid, d ->
                    if (d != 0) sum += weights.weight(fid) * d
                }
                sum
            }

            is Move.RealSet -> {
                var sum = 0.0
                forEachRealFactorDelta(move.varId, move.newValue) { fid, d ->
                    if (d != 0) sum += weights.weight(fid) * d
                }
                sum
            }

            // Compound: exact, via the same apply-evaluate-revert raw netDelta uses, diffing
            // per-factor degrees against the weight vector. A per-part approximation against the
            // initial state would double-count intermediate breaks on strongly-coupled chains.
            is Move.Compound -> evaluateMove(move).weightedNetDelta
        }
    }

    internal fun repairNetDelta(move: Move, weighted: Boolean): Double {
        if (cost == 0L || !probe.hasCumulativeFactors) {
            return if (weighted) weightedNetDelta(move) else netDelta(move).toDouble()
        }
        if (canScoreWithoutCumulativeProbe(move)) {
            return if (weighted && weights.allocated) weightedNetDelta(move) else netDelta(move).toDouble()
        }
        val result = evaluateMove(move, refineCumulative = true, weightedResidual = weighted)
        val primary = if (weighted) result.weightedNetDelta else result.netDelta.toDouble()
        return primary + result.cumulativeDelta
    }

    private fun canScoreWithoutCumulativeProbe(move: Move): Boolean {
        val occurrences = when (move) {
            is Move.BoolFlip -> projection.booleanOccurrences[move.varId]
            is Move.IntSet -> FactorOccurrences(projection.intOccurrences[move.varId])
            is Move.RealSet -> FactorOccurrences(projection.realOccurrences[move.varId])
            is Move.Compound -> return false
        }
        if (feedsDefinitions(move)) return false
        return !occurrences.any { problem.factors[it] is Cumulative }
    }

    internal fun cumulativeRepairFraction(): Double = probe.cumulativeRepairFraction()

    internal fun elementPreservingMove(move: Move, eligibility: MoveSink): Move? {
        if (cost == 0L || probe.active || !probe.hasVariableElements) return null
        val repairs = evaluateMove(move, elementEligibility = eligibility).elementRepairs ?: return null
        if (repairs.isEmpty()) return null
        val parts = if (move is Move.Compound) move.parts else listOf(move)
        return Move.Compound(parts + repairs)
    }

    // sign -1 retracts the factor's pre-move contribution, +1 re-adds it post-move.
    @Suppress("NOTHING_TO_INLINE")
    private inline fun adjustBoolBreakMake(factorId: Int, sign: Int) {
        if (!boolScoresInitialized) return
        val f = invariant(factorId)
        for (w in problem.factors[factorId].boolVars) {
            val d = f.deltaIfBoolFlipped(this, factorId, w)
            if (d > 0) {
                cachedBoolBreakCount[w] += sign
            } else if (d < 0) {
                cachedBoolMakeCount[w] += sign
            }
        }
    }

    // Each phase is a per-move-type method holding one loop, so C2 compiles them apart instead of recompiling the
    // whole move on-stack for each loop it enters.
    @Suppress("LongParameterList")
    private inline fun applyMove(
        touchedFactors: FactorOccurrences,
        slot: Int,
        retract: () -> Unit,
        commit: () -> Unit,
        refresh: () -> Unit,
        settle: () -> Unit,
        markMovedVar: () -> Unit,
    ) {
        retract()
        assignmentRevision++
        commit()
        refresh()
        settle()
        trackMove(touchedFactors, slot, markMovedVar)
    }

    private inline fun trackMove(touchedFactors: FactorOccurrences, slot: Int, markMovedVar: () -> Unit) {
        if (!repairInitializing && !probe.active) {
            if (!trackedMoveStarted) {
                tabu.step++
                trackedMoveStarted = true
            }
            markNeighborConfChange(touchedFactors)
            markMovedVar()
            tabu.setStamp(slot, tabu.step)
            val touches = tabu.touches(slot)
            if (touches < Int.MAX_VALUE) tabu.setTouches(slot, touches + 1)
        }
    }

    // Brute-force factors subtract their pre-move break/make contributions; incremental factors fold the whole
    // delta into their own update once the move is committed.
    private inline fun retractBruteForce(
        touchedFactors: FactorOccurrences,
        maintainsIncrementally: (Invariant) -> Boolean,
    ) {
        if (!boolScoresInitialized) return
        touchedFactors.forEach { factorId ->
            if (!maintainsIncrementally(invariant(factorId))) adjustBoolBreakMake(factorId, -1)
        }
    }

    // Each factor updates its own payload and supplies an exact degree; apply* status deltas are not cost inputs.
    private inline fun refreshFactors(touchedFactors: FactorOccurrences, applyToFactor: (factorId: Int) -> Int) {
        touchedFactors.forEach { factorId ->
            updateViolation(factorId, applyToFactor(factorId))
        }
    }

    // Incremental factors apply their O(1) / O(arity) update; brute-force factors add post-move contributions.
    private inline fun settleBreakMake(
        touchedFactors: FactorOccurrences,
        maintainsIncrementally: (Invariant) -> Boolean,
        updateIncremental: (factorId: Int) -> Unit,
    ) {
        if (!boolScoresInitialized) return
        touchedFactors.forEach { factorId ->
            if (maintainsIncrementally(invariant(factorId))) {
                updateIncremental(factorId)
            } else {
                adjustBoolBreakMake(factorId, +1)
            }
        }
    }

    private fun applyBoolFlip(boolVar: Int) {
        definitionValues?.boolChanged(boolVar)
        val touched = projection.booleanOccurrences[boolVar]
        applyMove(
            touchedFactors = touched,
            slot = boolVar,
            retract = { retractForBoolFlip(touched) },
            commit = { assignment.flipBool(boolVar) },
            refresh = { refreshForBoolFlip(touched, boolVar) },
            settle = { settleForBoolFlip(touched, boolVar) },
            markMovedVar = { markBoolConfiguration(boolVar, changed = false) },
        )
    }

    private fun retractForBoolFlip(touched: FactorOccurrences) =
        retractBruteForce(touched) { it.maintainsBreakMakeIncrementally }

    private fun refreshForBoolFlip(touched: FactorOccurrences, boolVar: Int) = refreshFactors(touched) {
        val factor = invariant(it)
        if (factor is DegreeUpdatingInvariant) {
            factor.applyBoolFlipDegree(this, it, boolVar)
        } else {
            factor.applyBoolFlip(this, it, boolVar)
            factor.violationDegree(this, it)
        }
    }

    private fun settleForBoolFlip(touched: FactorOccurrences, boolVar: Int) = settleBreakMake(
        touched,
        { it.maintainsBreakMakeIncrementally },
        { invariant(it).updateBoolBreakMakeForFlip(this, it, boolVar) },
    )

    private fun applyIntSet(intVar: Int, newValue: Long) {
        val old = assignment.intValue(intVar)
        if (old == newValue) return
        definitionValues?.intChanged(intVar)
        val touched = FactorOccurrences(projection.intOccurrences[intVar])
        applyMove(
            touchedFactors = touched,
            slot = problem.numBoolVars + intVar,
            retract = { retractForIntSet(touched) },
            commit = { assignment.setInt(intVar, newValue) },
            refresh = { refreshForIntSet(touched, intVar, old) },
            settle = { settleForIntSet(touched, intVar, old) },
            markMovedVar = { markIntConfiguration(intVar, changed = false) },
        )
    }

    private fun retractForIntSet(touched: FactorOccurrences) =
        retractBruteForce(touched) { it.maintainsIntBreakMakeIncrementallyForIntSet }

    private fun refreshForIntSet(touched: FactorOccurrences, intVar: Int, old: Long) = refreshFactors(touched) {
        refreshIntFactor(it, intVar, old)
    }

    private fun refreshIntFactor(factorId: Int, intVar: Int, old: Long): Int {
        val factor = invariant(factorId)
        return if (factor is DegreeUpdatingInvariant) {
            factor.applyIntSetDegree(this, factorId, intVar, old)
        } else {
            factor.applyIntSet(this, factorId, intVar, old)
            factor.violationDegree(this, factorId)
        }
    }

    private fun settleForIntSet(touched: FactorOccurrences, intVar: Int, old: Long) = settleBreakMake(
        touched,
        { it.maintainsIntBreakMakeIncrementallyForIntSet },
        { invariant(it).updateIntBreakMakeForIntSet(this, it, intVar, old) },
    )

    private fun applyRealSet(realVar: Int, newValue: Double) {
        val old = assignment.realValue(realVar)
        if (old.toRawBits() == newValue.toRawBits()) return
        val touched = FactorOccurrences(projection.realOccurrences[realVar])
        applyMove(
            touchedFactors = touched,
            slot = problem.numBoolVars + problem.numIntVars + realVar,
            retract = { retractBruteForce(touched) { false } },
            commit = { assignment.setReal(realVar, newValue) },
            refresh = {
                refreshFactors(touched) {
                    invariant(it).applyRealSet(this, it, realVar, old)
                    invariant(it).violationDegree(this, it)
                }
            },
            settle = { settleBreakMake(touched, { false }, {}) },
            markMovedVar = {},
        )
        if (!probe.active && ++realMovesSinceRefresh >= REAL_REFRESH_INTERVAL) refreshRealRows()
    }

    // An objective-bound overlay would make every objective variable a neighbour of every other.
    private fun markNeighborConfChange(factorIds: FactorOccurrences) {
        factorIds.forEach { factorId ->
            if (problem.factors[factorId] is ObjectiveBoundFactor) return@forEach
            for (v in problem.factors[factorId].boolVars) markBoolConfiguration(v, changed = true)
            for (v in problem.factors[factorId].intVars) markIntConfiguration(v, changed = true)
        }
    }

    private fun countClauseFlips(variable: Int, sign: Int): Int {
        var count = 0
        forEachBoolFactorDelta(variable) { _, delta -> if (delta == sign) count++ }
        return count
    }

    internal inline fun forEachBoolFactorDelta(v: Int, action: (factorId: Int, delta: Int) -> Unit) {
        projection.booleanOccurrences.forEach(v) { factorId ->
            checkScoringWork()
            action(factorId, invariant(factorId).deltaIfBoolFlipped(this, factorId, v))
        }
    }

    internal inline fun forEachIntFactorDelta(v: Int, newValue: Long, action: (factorId: Int, delta: Int) -> Unit) {
        for (factorId in projection.intOccurrences[v]) {
            checkScoringWork()
            action(factorId, invariant(factorId).deltaIfIntSet(this, factorId, v, newValue))
        }
    }

    internal inline fun forEachRealFactorDelta(v: Int, newValue: Double, action: (factorId: Int, delta: Int) -> Unit) {
        for (factorId in projection.realOccurrences[v]) {
            checkScoringWork()
            action(factorId, invariant(factorId).deltaIfRealSet(this, factorId, v, newValue))
        }
    }

    /** Repair moves of a uniformly random violated factor, or null when none is violated or it proposed none. */
    fun proposeMovesFromRandomViolated(): List<Move>? {
        if (violated.isEmpty()) return null
        moveSink.clear()
        ViolatedRepairs.SINGLE.generate(this, moveSink)
        val raw = moveSink.list
        return if (raw.isEmpty()) null else raw
    }

    /** Greedy reservoir-sampled pick: the move with the smallest [shapedBreakScore]
     *  (ties broken uniformly at random). Returns `null` on an empty input. */
    fun greedyPickByShapedBreak(moves: List<Move>): Move? {
        if (moves.isEmpty()) return null
        var bestBreak = Double.POSITIVE_INFINITY
        var bestCount = 0
        var pick: Move? = null
        for (m in moves) {
            val brk = shapedBreakScore(m)
            if (brk < bestBreak) {
                bestBreak = brk
                bestCount = 1
                pick = m
            } else if (brk == bestBreak) {
                bestCount++
                if (rng.nextInt(bestCount) == 0) pick = m
            }
        }
        return pick
    }

    private fun feedsDefinitions(move: Move): Boolean {
        val net = invariants ?: return false
        return when (move) {
            is Move.BoolFlip -> net.readsBool(move.varId)
            is Move.IntSet -> net.readsInt(move.varId)
            is Move.RealSet -> false
            is Move.Compound -> move.parts.any { feedsDefinitions(it) }
        }
    }

    internal fun probeDefinitions(move: Move): IntArrayList? {
        collectMoveSeeds(move)
        return invariants?.let { affectedDefinitions(it) }
    }

    internal fun restoreProbeCoordinate(slot: Int, value: Long) {
        when {
            slot < problem.numBoolVars -> applyBoolFlip(slot)
            slot < problem.numBoolVars + problem.numIntVars -> applyIntSet(slot - problem.numBoolVars, value)
            else -> applyRealSet(slot - problem.numBoolVars - problem.numIntVars, Double.fromBits(value))
        }
    }

    internal fun completionCandidate(move: Move): Sample? {
        var sample: Sample? = null
        evaluateMove(move, capture = { sample = completionCandidate() })
        return sample
    }

    internal fun completionCandidate(work: WorkMeter? = null): Sample? {
        for (index in 0 until violated.size) {
            work?.charge(1L)
            val id = violated[index]
            val factor = problem.factors[id]
            if (factor.variables.reals.isEmpty() &&
                (projection.selection?.capabilities(id) ?: factor.executionCapabilities()).assignmentCheck ==
                AssignmentCheckCapability.EXACT
            ) return null
        }
        work?.charge(problem.numBoolVars.toLong() + problem.numIntVars + problem.numRealVars)
        return assignment.snapshot()
    }

    // Use the committed move's single propagation pass and restore saved outputs without replaying definitions.
    private fun evaluateMove(
        move: Move,
        objective: Objective? = null,
        refineCumulative: Boolean = false,
        weightedResidual: Boolean = false,
        elementEligibility: MoveSink? = null,
        feasibleObjective: Boolean = false,
        capture: (() -> Unit)? = null,
    ): LocalSearchProbe.Evaluation {
        check(!probe.active && !moveActive) { "local-search probes cannot be nested" }
        return probe.evaluate(
            move, objective, booleanDelta.takeIf { booleanDeltaOf === objective },
            refineCumulative, weightedResidual, elementEligibility, feasibleObjective, capture,
        )
    }

    // Reconcile exact degrees independently of apply status deltas; fused updates avoid a second degree read.
    private fun updateViolation(factorId: Int, newDegree: Int = invariant(factorId).violationDegree(this, factorId)) {
        val oldDegree = degree(factorId)
        val delta = newDegree - oldDegree
        if (delta == 0) return
        probe.recordDegreeChange(factorId, oldDegree)
        setDegree(factorId, newDegree)
        cost += delta
        if (newDegree > 0) violated.add(factorId) else violated.remove(factorId)
    }

    // Reconciles one factor after an external change that left its payload untouched, such as the ratchet tightening
    // its bound. No flip drives an incremental update, so the factor must maintain break/make brute-force.
    internal fun reevaluateFactor(factorId: Int) {
        require(!invariant(factorId).maintainsBreakMakeIncrementally) {
            "reevaluateFactor expects a brute-force break/make factor (no flip to drive an incremental update)"
        }
        adjustBoolBreakMake(factorId, -1)
        updateViolation(factorId)
        adjustBoolBreakMake(factorId, +1)
    }

    // Domain membership is not a cost term; holes need an explicit check before completion or publication.
    internal fun intValuesInDomain(work: WorkMeter? = null): Boolean {
        for (v in rootDomains.indices) {
            work?.charge(1L)
            if (assignment.intValue(v) !in rootDomains[v]) return false
        }
        return true
    }
}
