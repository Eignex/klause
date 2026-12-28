package com.eignex.klause.localsearch

import com.eignex.klause.factor.DEFAULT_VIOLATION_SOFT_CAP
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.realResidualSolveTolerance
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.SparseRegularInvariant
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.ir.randomValue
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.projection.executionCapabilities
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.DeducedRestrictions
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntSwapSet
import com.eignex.util.collections.LongArrayList
import kotlin.random.Random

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
    internal val tuning: LocalSearchTuning,
) {
    internal val realSolveTolerance: Double =
        realResidualSolveTolerance(model.problem.semantics.effective.feasibilityTolerance)
    constructor(
        model: LocalSearchModel,
        rng: Random,
        assumptions: Assumptions = Assumptions.None,
        projection: LocalSearchProblem = model.openProjection(),
    ) : this(
        model,
        rng,
        assumptions,
        projection,
        LocalSearchBuffers.preparation(model.problem).filterNotNull().first(),
        LocalSearchTuning.DEFAULT,
    )

    internal constructor(
        model: LocalSearchModel,
        rng: Random,
        tuning: LocalSearchTuning,
        assumptions: Assumptions = Assumptions.None,
    ) : this(
        model,
        rng,
        assumptions,
        model.openProjection(),
        LocalSearchBuffers.preparation(model.problem).filterNotNull().first(),
        tuning,
    )

    internal constructor(
        problem: BakedProblem,
        rng: Random,
        tuning: LocalSearchTuning,
        assumptions: Assumptions = Assumptions.None,
    ) : this(LocalSearchModel.of(problem, tuning.scheduleWindow), rng, tuning, assumptions)

    internal companion object {
        fun preparation(
            model: LocalSearchModel,
            rng: Random,
            assumptions: Assumptions,
            projection: LocalSearchProblem,
            tuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
        ): Sequence<LocalSearchState?> = sequence {
            for (buffers in LocalSearchBuffers.preparation(model.problem)) {
                yield(buffers?.let { LocalSearchState(model, rng, assumptions, projection, it, tuning) })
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

    /** Domains this search moves over, narrowed by active scoped restrictions and fixed for the search. */
    val rootDomains: Array<IntDomain> =
        narrowDomains(model.domains, assumptions.deductions, model.problem.settings.storage)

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
    val weights: FactorWeightBook = FactorWeightBook(problem, tuning.impliedFactorInitialWeight)

    /** Optimize-phase objective view: the injected objective, shaping lambda, and objective-hot-spot
     *  int-var bias. */
    val shaping: ObjectiveShaping = ObjectiveShaping()

    /** Tabu / activity bookkeeping: the accepted-move clock, last-touched stamps, and touch counts. */
    val tabu: TabuBook = buffers.tabu

    /** Implicit-solving setup: elected globals, disjoint seed set, owner map, implication graph. */
    val seeding: ImplicitSeeding = ImplicitSeeding(problem, projection)

    /** Seeds disjoint [ImplicitSeeding.electedImplicit] globals feasibly, skipping vars frozen by [assumptions];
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

    internal var booleanRepairs: BooleanRepairClosure? = null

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

    // Skips neighbour configuration-change updates on every move when the active strategies do not use CC.
    internal var trackConfChange: Boolean = true

    internal val probe = LocalSearchProbe(this, buffers.probeTouched, buffers.probeWasViolated)
    internal val moveIntSeeds = IntArrayList(2)
    internal val moveBoolSeeds = IntArrayList(2)
    internal var definitionTraversal: DefinitionTraversal? = null
    internal var extremumEvaluation: ExtremumEvaluation? = null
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
                assignment.setInt(v, rootDomains[v].clamp(checkNotNull(sample).intValue(v)))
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
        val distance = rng.nextDouble() * (1L shl rng.nextInt(tuning.anchoredDrawBits + 1))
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

    // A value at a log-uniform distance below 2^anchoredDrawBits from `near`, so small steps and long jumps are both
    // drawn while the search starts and moves near the values it already holds.
    private fun anchoredValue(d: IntDomain, near: Long): Long {
        val magnitude = rng.nextLong(1L shl rng.nextInt(tuning.anchoredDrawBits + 1))
        val target = if (rng.nextBoolean()) {
            if (near > Long.MAX_VALUE - magnitude) Long.MAX_VALUE else near + magnitude
        } else {
            if (near < Long.MIN_VALUE + magnitude) Long.MIN_VALUE else near - magnitude
        }
        return d.clamp(target)
    }

    /** Clear tabu / configuration-checking bookkeeping without touching the assignment, for warm-up
     *  passes that mutate the assignment via [apply] but should leave the search a fresh tabu epoch. */
    fun resetStepCounters() {
        tabu.reset()
        if (trackConfChange) {
            for (i in boolConfChange.indices) boolConfChange[i] = true
            for (i in intConfChange.indices) intConfChange[i] = true
        }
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

    internal fun initializeFactorSteps(from: Int, end: Int): Sequence<Unit> = sequence {
        for (id in from until end) {
            val factor = factors[id]
            if (factor is SteppedIntInvariant) {
                yieldAll(factor.initializeSteps(this@LocalSearchState, id))
            } else {
                factor.initialize(this@LocalSearchState, id)
            }
            val deg = factor.violationDegree(this@LocalSearchState, id)
            factorDegree[id] = deg
            if (deg > 0) {
                violated.add(id)
                cost += deg
            }
            yield(Unit)
        }
    }

    /** Definitional cone index; when set, [apply] re-evaluates the affected cone after every move. */
    var invariants: InvariantNetwork? = null
        set(value) {
            check(!probe.active && !moveActive) { "cannot replace definitions during a move" }
            field = value
            definitionTraversal = null
            extremumEvaluation = null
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
        if (move is Move.Compound || feedsDefinitions(move)) return evaluateMove(move).breakScore
        if (move is Move.BoolFlip) return boolBreakCount[move.varId]
        var count = 0
        forEachFactorDelta(move) { _, d -> if (d > 0) count++ }
        return count
    }

    /** Count of factors whose violation degree decreases under a primitive [move]. Definition
     *  inputs use a reversible propagated probe; other primitives use occurrence deltas or
     *  maintained Boolean scores. Compound moves return zero. */
    fun makeScore(move: Move): Int {
        if (move is Move.Compound) return 0 // Compound make rarely useful; skip the apply-revert dance.
        if (feedsDefinitions(move)) return evaluateMove(move).makeScore
        if (move is Move.BoolFlip) return boolMakeCount[move.varId]
        var count = 0
        forEachFactorDelta(move) { _, d -> if (d < 0) count++ }
        return count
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
        if (move is Move.Compound || feedsDefinitions(move)) return evaluateMove(move).netDelta
        var sum = 0L
        forEachFactorDelta(move) { _, d -> sum += d }
        return sum
    }

    /** `Σ factorWeights(f) · Δviolated(f)` for [move]. Allocates [FactorWeightBook.factorWeights] when untouched, so
     *  a probe checks [FactorWeightBook.allocated] first. */
    fun weightedNetDelta(move: Move): Double {
        val w = weights.factorWeights
        // Compound: exact, via the same apply-evaluate-revert raw netDelta uses, diffing
        // per-factor degrees against the weight vector. A per-part approximation against the
        // initial state would double-count intermediate breaks on strongly-coupled chains.
        if (move is Move.Compound || feedsDefinitions(move)) return evaluateMove(move).weightedNetDelta
        var sum = 0.0
        forEachFactorDelta(move) { fid, d -> if (d != 0) sum += w[fid] * d }
        return sum
    }

    internal fun repairNetDelta(move: Move, weighted: Boolean): Double {
        if (cost == 0L || !probe.hasCumulativeFactors) {
            return if (weighted) weightedNetDelta(move) else netDelta(move).toDouble()
        }
        if (move !is Move.Compound && !feedsDefinitions(move)) {
            return refinedPrimitiveNetDelta(move, weighted && weights.allocated)
        }
        val result = evaluateMove(move, refineCumulative = true, weightedResidual = weighted)
        val primary = if (weighted) result.weightedNetDelta else result.netDelta.toDouble()
        return primary + result.cumulativeDelta
    }

    private fun refinedPrimitiveNetDelta(move: Move, useWeights: Boolean): Double {
        val w = if (useWeights) weights.factorWeights else null
        var sum = 0.0
        when (move) {
            is Move.IntSet -> for (fid in projection.intOccurrences[move.varId]) {
                checkScoringWork()
                val f = factors[fid]
                val d = if (f is RefinedViolationInvariant) {
                    f.refinedDeltaIfIntSet(this, fid, move.varId, move.newValue)
                } else {
                    f.deltaIfIntSet(this, fid, move.varId, move.newValue).toDouble()
                }
                if (d != 0.0) sum += if (w != null) w[fid] * d else d
            }
            is Move.BoolFlip -> for (fid in projection.boolOccurrences[move.varId]) {
                checkScoringWork()
                val f = factors[fid]
                val d = if (f is RefinedViolationInvariant) {
                    f.refinedDeltaIfBoolFlipped(this, fid, move.varId)
                } else {
                    f.deltaIfBoolFlipped(this, fid, move.varId).toDouble()
                }
                if (d != 0.0) sum += if (w != null) w[fid] * d else d
            }
            is Move.RealSet -> for (fid in projection.realOccurrences[move.varId]) {
                checkScoringWork()
                val d = factors[fid].deltaIfRealSet(this, fid, move.varId, move.newValue).toDouble()
                if (d != 0.0) sum += if (w != null) w[fid] * d else d
            }
            is Move.Compound -> error("compound moves use probe evaluation")
        }
        return sum
    }

    internal fun cumulativeRepairFraction(): Double = probe.cumulativeRepairFraction()

    internal fun elementPreservingMove(move: Move, eligibility: MoveSink): Move? {
        if (cost == 0L || probe.active || !probe.hasVariableElements) return null
        val repairs = evaluateMove(move, elementEligibility = eligibility).elementRepairs ?: return null
        if (repairs.isEmpty()) return null
        val parts = if (move is Move.Compound) move.parts else listOf(move)
        return Move.Compound(parts + repairs)
    }

    private inline fun forEachFactorDelta(move: Move, action: (factorId: Int, delta: Int) -> Unit) = when (move) {
        is Move.BoolFlip -> forEachBoolFactorDelta(move.varId, action)
        is Move.IntSet -> forEachIntFactorDelta(move.varId, move.newValue, action)
        is Move.RealSet -> forEachRealFactorDelta(move.varId, move.newValue, action)
        is Move.Compound -> error("a compound move is graded by a probe")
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

    // Domain membership is not a cost term; holes and scoped restrictions need an explicit check before completion
    // or publication.
    internal fun intValuesInDomain(work: WorkMeter? = null): Boolean {
        val deductions = assumptions.deductions
        val checkDeductions = !deductions.isEmpty
        for (v in rootDomains.indices) {
            work?.charge(1L)
            val value = assignment.intValue(v)
            if (value !in rootDomains[v] || (checkDeductions && !deductions.admitsInt(v, value))) return false
        }
        return true
    }
}

private fun narrowDomains(
    domains: Array<IntDomain>,
    deductions: DeducedRestrictions,
    storage: DomainStorageSettings,
): Array<IntDomain> {
    if (deductions.isEmpty || domains.isEmpty()) return domains
    val narrowed = domains.copyOf()
    deductions.forEachIntMin { v, lo ->
        if (v in narrowed.indices && lo <= narrowed[v].max) {
            narrowed[v] = narrowed[v].withMinAtLeast(lo)
        }
    }
    deductions.forEachIntMax { v, hi ->
        if (v in narrowed.indices && hi >= narrowed[v].min) {
            narrowed[v] = narrowed[v].withMaxAtMost(hi)
        }
    }
    val holeIds = deductions.intHoleVarIds
    val holeVals = deductions.intHoleValues
    var h = 0
    while (h < holeIds.size) {
        val v = holeIds[h]
        var end = h + 1
        while (end < holeIds.size && holeIds[end] == v) end++
        if (v in narrowed.indices) {
            narrowed[v].excludeValues(holeVals.copyOfRange(h, end))?.let { narrowed[v] = it }
        }
        h = end
    }
    deductions.forEachIntSet { v, survivors ->
        if (v in narrowed.indices) {
            val current = narrowed[v]
            val kept = LongArrayList(survivors.size)
            for (value in survivors) if (value in current) kept.add(value)
            if (kept.size > 0) narrowed[v] = intDomainFromSurvivors(kept.toLongArray(), storage)
        }
    }
    return narrowed
}
