package com.eignex.klause.localsearch

import com.eignex.klause.factor.DEFAULT_VIOLATION_SOFT_CAP
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.table.SparseRegularInvariant
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.randomValue
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.Move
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
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntSwapSet
import kotlin.random.Random

// Hundreds of implied rows then weigh about as much as a handful of structural ones, so early descent follows
// the real feasible region.
internal const val IMPLIED_FACTOR_INITIAL_WEIGHT: Double = 0.1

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
    ) : this(model, rng, assumptions, projection, LocalSearchBuffers.preparation(model.problem).filterNotNull().first())

    internal companion object {
        fun preparation(
            model: LocalSearchModel,
            rng: Random,
            assumptions: Assumptions,
            projection: LocalSearchProblem,
        ): Sequence<LocalSearchState?> = sequence {
            for (buffers in LocalSearchBuffers.preparation(model.problem)) {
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
    val factorDegree: IntArray = buffers.factorDegree
    val intPayload: IntArray = buffers.intPayload

    /** Per-factor `Long` scratch: running sums of weighted-sum [Linear] rows that a 32-bit
     *  accumulator could wrap, and the two watched-literal indices of a clause. */
    val longPayload: LongArray = buffers.longPayload
    val refPayload: Array<Any?> = buffers.refPayload

    /** Per-factor `Double` scratch for rows over continuous columns, which keep their running sum in
     *  floating point; empty for a model with no continuous column. */
    val doublePayload: DoubleArray = buffers.doublePayload

    internal var sparseRegularScratch: SparseRegularInvariant.Scratch? = null

    // Factors that read a continuous column; their floating-point sums drift and are refreshed from scratch.
    private val realFactors: IntArray by lazy(LazyThreadSafetyMode.NONE) {
        if (problem.numRealVars == 0) emptyIntArray() else realFactorIds()
    }

    // Real-set moves applied since the real rows were last re-summed from scratch.
    internal var realMovesSinceRefresh = 0

    /** Buffer that strategies push candidate moves into. */
    val moveSink: MoveSink = MoveSink(assumptions)
    internal val jumpSink: MoveSink by lazy(LazyThreadSafetyMode.NONE) { MoveSink() }

    internal val repairChainDegrees: RepairChainDegrees by lazy(LazyThreadSafetyMode.NONE) { RepairChainDegrees() }
    internal val repairChainFirsts: MoveSink by lazy(LazyThreadSafetyMode.NONE) { MoveSink() }
    internal val repairChainProposals: MoveSink by lazy(LazyThreadSafetyMode.NONE) { MoveSink() }

    // Clause degrees are binary, so their maintained break/make counts sum the exact raw delta.
    internal val repairChainClauseOnly: Boolean by lazy(LazyThreadSafetyMode.NONE) {
        (projection.selection == null ||
            projection.selection.builtInScoring) &&
            problem.factors.all { it is Clause }
    }

    /** The problem's invariants, aliased so the hot LS loops read `factors` directly. */
    val factors: Array<out Invariant> = projection.invariants
    internal val hasSteppedInvariants: Boolean = factors.any { it is SteppedIntInvariant }
    internal val realDefinitions: RealLinearDefinitions? =
        RealLinearDefinitions.detect(problem, projection, factors)

    // The factor whose maintained definition computes real column `r`, or -1 when the walk moves it.
    internal fun realDefiningFactor(r: Int): Int = realDefinitions?.definingFactor(r) ?: -1

    internal var phaseTimer: LocalSearchPhaseTimer? = null
    internal var inspectionWork: WorkMeter? = null
    internal var chargeFactorRefreshes: Boolean = false
    internal var repairWork: WorkMeter? = null

    /** Per-invariant dynamic constraint weights and their class-normalised baseline. */
    val weights: FactorWeightBook = FactorWeightBook(problem)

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
    internal val cachedBoolBreakCount: IntArray = buffers.cachedBoolBreakCount
    internal val cachedBoolMakeCount: IntArray = buffers.cachedBoolMakeCount
    internal var boolScoresInitialized = false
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
    val boolConfChange: BooleanArray = buffers.boolConfChange

    /** Configuration-Checking flag per integer variable. See [boolConfChange]. */
    val intConfChange: BooleanArray = buffers.intConfChange

    // Only the model's own factors make neighbours: the objective-bound overlay spans every objective variable, so
    // it would make them all neighbours of each other and cost a pass over the objective per flip.
    internal val confNeighbours = buffers.confNeighbours

    internal val probe = LocalSearchProbe(this, buffers.probeTouched, buffers.probeWasViolated)
    internal val moveIntSeeds = IntArrayList(2)
    internal val moveBoolSeeds = IntArrayList(2)
    internal var definitionTraversal: DefinitionTraversal? = null
    internal var definitionValues: DefinitionValues? = null
    internal var moveActive = false
    internal var repairInitializing = false
    internal var trackedMoveStarted = false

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
        for (r in 0 until problem.numRealVars) assignment.setReal(r, restartingReal(r))
        resetStepCounters()
    }

    internal fun initialAssignmentSteps(sample: Sample?): Sequence<Unit> = sequence {
        weightedScoring?.invalidate()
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
            assignment.setReal(r, if (carriedReals) checkNotNull(sample).approximateRealValue(r) else restartingReal(r))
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

    internal fun startingReal(r: Int): Double = 0.0.coerceIn(problem.realLower[r], problem.realUpper[r])

    // Only a walk that grades real coordinates itself needs varied ones, and any other walk keeps its random sequence.
    private fun restartingReal(r: Int): Double =
        if (scoredGuide == null || realDefiningFactor(r) >= 0) startingReal(r) else randomRealValue(r)

    // Redraws real column `r` unless a definition computes it.
    internal fun kickReal(r: Int) {
        if (realDefiningFactor(r) < 0) assignment.setReal(r, randomRealValue(r))
    }

    // Uniform between finite bounds, and at a log-uniform distance into an open range, as open integer columns are.
    private fun randomRealValue(r: Int): Double {
        val lower = problem.realLower[r]
        val upper = problem.realUpper[r]
        val width = upper - lower
        if (width.isFinite()) return (lower + rng.nextDouble() * width).coerceIn(lower, upper)
        val near = startingReal(r)
        val distance = rng.nextDouble() * (1L shl rng.nextInt(ANCHOR_BITS + 1))
        val above = near == lower || (near != upper && rng.nextBoolean())
        return (if (above) near + distance else near - distance).coerceIn(lower, upper)
    }

    private fun realFactorIds(): IntArray {
        val ids = IntArrayList()
        for (fid in 0 until problem.numFactors) {
            if (factors[fid] !== NoInvariant && problem.factors[fid].variables.reals.isNotEmpty()) ids.add(fid)
        }
        return ids.toIntArray()
    }

    /** Re-sums every row over a continuous column and reconciles its degree, bounding floating-point drift so a
     *  drifted row cannot read as satisfied when a candidate is reported. */
    fun refreshRealRows() {
        realMovesSinceRefresh = 0
        for (fid in realFactors) {
            adjustBoolBreakMake(fid, -1)
            factors[fid].initialize(this, fid)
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

    // A value at a log-uniform distance below 2^ANCHOR_BITS from `near`, so small steps and long jumps are both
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
        for (i in boolConfChange.indices) boolConfChange[i] = true
        for (i in intConfChange.indices) intConfChange[i] = true
    }

    /** Recompute cost and per-factor degrees from scratch. */
    fun recompute() {
        clearViolationState()
        initializeFactors()
        finishRecompute()
    }

    internal fun finishRecompute() {
        assignmentRevision++
        weightedScoring?.invalidate()
        definitionValues?.clear()
        // Initialize break/make vectors from factor deltas (payloads are current after initialize()).
        if (boolScoresInitialized) addAllBreakMake()
        if (cost < bestCostSeen) bestCostSeen = cost
    }

    // The passes of `recompute` are separate methods: each loops over every factor or variable, and one body
    // holding them all is compiled again on-stack for each loop it enters.
    internal fun clearViolationState() {
        for (i in 0 until problem.numFactors) violated.remove(i)
        cost = 0L
        for (v in cachedBoolBreakCount.indices) {
            cachedBoolBreakCount[v] = 0
            cachedBoolMakeCount[v] = 0
        }
    }

    internal fun initializeFactors(from: Int = 0, end: Int = problem.numFactors) {
        for (id in from until end) {
            val factor = factors[id]
            factor.initialize(this, id)
            val deg = factor.violationDegree(this, id)
            factorDegree[id] = deg
            if (deg > 0) {
                violated.add(id)
                cost += deg
            }
        }
    }

    /** Definitional cone index; when set, [apply] re-evaluates the affected cone after every move. */
    var invariants: InvariantNetwork? = null
        set(value) {
            check(!probe.active && !moveActive) { "cannot replace definitions during a move" }
            field = value
            definitionTraversal = null
            definitionValues = null
            moveSink.setInvariants(value)
        }

    /** Apply [move], updating cost and payloads incrementally; when [invariants] is set, the
     *  affected definitional cone is propagated afterwards through the same primitives. */
    fun apply(move: Move) {
        check(!probe.active && !moveActive) { "local-search moves cannot be nested" }
        moveActive = true
        trackedMoveStarted = false
        try {
            applyWithDefinitions(move, null)
            if (cost < bestCostSeen) bestCostSeen = cost
        } finally {
            moveActive = false
        }
    }

    internal fun applySteps(move: Move): Sequence<Unit> = applyStepsImpl(move)

    /**
     * Count of factors whose violation degree increases under a primitive [move]. Compound moves
     * count factors becoming violated. Definition inputs use a reversible propagated probe;
     * other primitives read occurrence deltas or maintained Boolean scores.
     */
    fun breakScore(move: Move): Int {
        if (feedsDefinitions(move)) return evaluateMove(move).breakScore
        return when (move) {
            is Move.BoolFlip -> boolBreakCount[move.varId]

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
            is Move.BoolFlip -> boolMakeCount[move.varId]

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
            is WeightedClauseScoring -> scored.delta(assignment, move, ::checkScoringWork)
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

    internal var booleanDeltaOf: FunctionalObjective? = null
    internal var booleanDelta: BooleanObjectiveDelta? = null
    internal var weightedScoring: WeightedClauseScoring? = null
    internal var scoredGuide: ScoredObjectiveGuide? = null

    // Moves' worth of LP work that proposals spent since the walk last counted it.
    internal var proposalWork = 0L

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
    internal fun scoringView(objective: Objective): Objective {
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

    // Identifies the committed assignment: counts its changes and recomputes after external writes. A probe restores
    // the value it found.
    internal var assignmentRevision = 0L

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
            factors[fid].contributeChanneling(this, fid, intVar, cur, newValue, sink)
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
        val w = weights.factorWeights
        if (feedsDefinitions(move)) return evaluateMove(move).weightedNetDelta
        return when (move) {
            is Move.BoolFlip -> {
                var sum = 0.0
                forEachBoolFactorDelta(move.varId) { fid, d ->
                    if (d != 0) sum += w[fid] * d
                }
                sum
            }

            is Move.IntSet -> {
                var sum = 0.0
                forEachIntFactorDelta(move.varId, move.newValue) { fid, d ->
                    if (d != 0) sum += w[fid] * d
                }
                sum
            }

            is Move.RealSet -> {
                var sum = 0.0
                forEachRealFactorDelta(move.varId, move.newValue) { fid, d ->
                    if (d != 0) sum += w[fid] * d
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
            is Move.BoolFlip -> projection.boolOccurrences[move.varId]
            is Move.IntSet -> projection.intOccurrences[move.varId]
            is Move.RealSet -> projection.realOccurrences[move.varId]
            is Move.Compound -> return false
        }
        if (feedsDefinitions(move)) return false
        return occurrences.none { problem.factors[it] is Cumulative }
    }

    internal fun cumulativeRepairFraction(): Double = probe.cumulativeRepairFraction()

    internal fun elementPreservingMove(move: Move, eligibility: MoveSink): Move? {
        if (cost == 0L || probe.active || !probe.hasVariableElements) return null
        val repairs = evaluateMove(move, elementEligibility = eligibility).elementRepairs ?: return null
        if (repairs.isEmpty()) return null
        val parts = if (move is Move.Compound) move.parts else listOf(move)
        return Move.Compound(parts + repairs)
    }

    internal inline fun forEachBoolFactorDelta(v: Int, action: (factorId: Int, delta: Int) -> Unit) {
        for (factorId in projection.boolOccurrences[v]) {
            checkScoringWork()
            action(factorId, factors[factorId].deltaIfBoolFlipped(this, factorId, v))
        }
    }

    internal inline fun forEachIntFactorDelta(v: Int, newValue: Long, action: (factorId: Int, delta: Int) -> Unit) {
        for (factorId in projection.intOccurrences[v]) {
            checkScoringWork()
            action(factorId, factors[factorId].deltaIfIntSet(this, factorId, v, newValue))
        }
    }

    internal inline fun forEachRealFactorDelta(v: Int, newValue: Double, action: (factorId: Int, delta: Int) -> Unit) {
        for (factorId in projection.realOccurrences[v]) {
            checkScoringWork()
            action(factorId, factors[factorId].deltaIfRealSet(this, factorId, v, newValue))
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

    internal fun restoreProbeCoordinate(slot: Int, value: Long) {
        when {
            slot < problem.numBoolVars -> applyBoolFlip(slot)
            slot < problem.numBoolVars + problem.numIntVars -> applyIntSet(slot - problem.numBoolVars, value)
            else -> applyRealSet(slot - problem.numBoolVars - problem.numIntVars, Double.fromBits(value))
        }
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
    internal fun evaluateMove(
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

    // Reconciles one factor after an external change that left its payload untouched, such as the ratchet tightening
    // its bound. No flip drives an incremental update, so the factor must maintain break/make brute-force.
    internal fun reevaluateFactor(factorId: Int) {
        require(!factors[factorId].maintainsBreakMakeIncrementally) {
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
