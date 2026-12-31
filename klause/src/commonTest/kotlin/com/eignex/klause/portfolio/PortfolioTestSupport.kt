package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.UnresolvedRealLeafFixture
import com.eignex.klause.boolProblem
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.ResumableSolver
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.engine.SlicePausableSearch
import com.eignex.klause.engine.Solver
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.bandit.UnivariateBandit
import com.eignex.kumulant.core.StatState
import com.eignex.kumulant.core.StateList
import kotlin.random.Random
import kotlin.time.AbstractLongTimeSource
import kotlin.time.Duration
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.DurationUnit
import kotlin.time.TestTimeSource
import kotlin.time.TimeSource

internal class Slice(
    val global: ExecutionControl,
    val millis: Long,
    val work: Long,
    val pause: Cancellation,
    val onIncumbent: (MinimizeResult.WithSample) -> Unit,
) {
    fun publish(objective: Double, sample: Sample = Sample(BooleanArray(0), LongArray(0))) =
        onIncumbent(MinimizeResult.BestFound(sample, objective, TerminationReason.BudgetExhausted))
}

// A search that a test scripts slice by slice. It is done once a slice returns a verdict.
internal abstract class SlicedSearch : ResumableSearch {
    var sliceCount = 0
        private set
    var closes = 0
        private set
    private var done = false

    protected abstract fun advance(slice: Slice): MinimizeResult?

    protected fun count(slice: Slice): MinimizeResult? {
        sliceCount++
        return advance(slice).also { done = it != null }
    }

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = count(Slice(global, sliceMillis, sliceNodes, Cancellation.Never, onIncumbent))

    override val isDone: Boolean get() = done
    override val stats: SolveStats get() = SolveStats.EMPTY

    override fun close() {
        closes++
    }
}

internal abstract class PausableSlicedSearch : SlicedSearch(), SlicePausableSearch {
    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = super<SlicedSearch>.runSlice(global, sliceMillis, sliceNodes, onIncumbent)

    override fun runSlice(
        allowance: SliceAllowance,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = count(Slice(allowance.global, allowance.millis, allowance.nodes, allowance.pause, onIncumbent))
}

// Accepts only instruction slices. The work of a slice is then its instruction allowance.
internal abstract class InstructionOnlySearch : SlicedSearch(), InstructionSlicedSearch {
    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = error("instruction slice required")

    override fun runSlice(
        allowance: SliceAllowance,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        val instructions = checkNotNull(allowance.instructions) { "instruction slice required" }
        return count(Slice(allowance.global, allowance.millis, instructions, Cancellation.Never, onIncumbent))
    }
}

internal class TrackingResumableSearch(
    private val result: MinimizeResult?,
    private val incumbent: MinimizeResult.WithSample? = null,
    private val onRun: () -> Unit = {},
    private val closeFailure: String? = null,
    override val preparationPending: Boolean = false,
) : SlicedSearch() {
    override fun advance(slice: Slice): MinimizeResult? {
        onRun()
        incumbent?.let(slice.onIncumbent)
        return result
    }

    override fun close() {
        super.close()
        closeFailure?.let(::error)
    }
}

internal class TrackingResumableOptimizer(private val handle: ResumableSearch) :
    ResumableOptimizer<BacktrackParams> {
    override val problem = Problem(0, 0, emptyArray(), emptyArray()).bake()

    override fun solve(params: BacktrackParams): SolveResult = SolveResult.Unknown(TerminationReason.BudgetExhausted)

    override fun samples(params: BacktrackParams): Sequence<Sample> = emptySequence()
    override fun enumerate(params: BacktrackParams): Sequence<Sample> = emptySequence()

    override fun minimize(objective: Objective, params: BacktrackParams): MinimizeResult = error("not used")

    override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch = handle
}

internal class CountingResumableSolve(
    private val slicesToVerdict: Int,
    private val model: Sample = Sample(BooleanArray(0), LongArray(0)),
) : ResumableSolve {
    var slices = 0

    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        if (++slices < slicesToVerdict) null else SolveResult.Sat(model)

    override val isDone: Boolean get() = slices >= slicesToVerdict
    override val stats: SolveStats get() = SolveStats.EMPTY
}

internal class CountingResumableSolver(
    private val slicesToVerdict: Int,
    private val model: Sample = Sample(BooleanArray(0), LongArray(0)),
) : ResumableSolver<BacktrackParams> {
    override val problem = Problem(0, 0, emptyArray(), emptyArray()).bake()
    val opened = ArrayList<CountingResumableSolve>()

    override fun solve(params: BacktrackParams): SolveResult = error("a resumable arm is never solved one-shot")

    override fun samples(params: BacktrackParams): Sequence<Sample> = emptySequence()
    override fun enumerate(params: BacktrackParams): Sequence<Sample> = emptySequence()

    override fun resumableSolve(params: BacktrackParams): ResumableSolve =
        CountingResumableSolve(slicesToVerdict, model).also(opened::add)
}

internal class ScriptedSearch(
    private val offers: (slice: Int) -> Boolean,
    start: Double = 1_000.0,
    private val perSlice: Int = 1,
    private val onSlice: () -> Unit,
) : PausableSlicedSearch() {
    private var slices = 0
    private var objective = start
    override var work = 0L
        private set

    override fun advance(slice: Slice): MinimizeResult? {
        if (slice.pause.isCancelled()) return null
        onSlice()
        work += if (slice.work < 0L) 1L else slice.work
        if (offers(slices++)) {
            repeat(perSlice) {
                objective -= 1.0
                slice.publish(objective)
            }
        }
        return null
    }
}

// A scripted search without pausable slices. `onOffer` reads each slice's allowance before it runs, and `verdict`
// decides afterwards whether that slice ends the search.
internal open class ObservedSearch(
    private val base: ScriptedSearch,
    private val onOffer: (sliceMillis: Long, sliceNodes: Long) -> Unit = { _, _ -> },
    private val verdict: () -> MinimizeResult? = { null },
) : ResumableSearch by base {
    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        onOffer(sliceMillis, sliceNodes)
        base.runSlice(global, sliceMillis, sliceNodes, onIncumbent)
        return verdict()
    }
}

// A search that never finishes. `spend` maps a slice's node allowance to the work charged for it.
internal open class ChargedSearch(private val spend: (sliceNodes: Long) -> Long) : SlicedSearch() {
    override var work = 0L
        protected set

    override fun advance(slice: Slice): MinimizeResult? {
        work += spend(slice.work)
        return null
    }
}

internal class ThrowingSolver : Solver<BacktrackParams> {
    override val problem = Problem(0, 0, emptyArray(), emptyArray()).bake()
    var solves = 0

    override fun solve(params: BacktrackParams): SolveResult {
        solves++
        error("solve failure")
    }

    override fun samples(params: BacktrackParams): Sequence<Sample> = emptySequence()
    override fun enumerate(params: BacktrackParams): Sequence<Sample> = emptySequence()
}

internal fun fixedBandit(arms: Int, arm: Int): UnivariateBandit = object : UnivariateBandit {
    override val nbrArms = arms
    override val random = Random(0)
    override fun choose() = arm
    override fun update(armIndex: Int, value: Double, weight: Double) = Unit
    override fun reset() = Unit
    override fun exportState(): StatState = StateList(emptyList())
    override fun validateState(state: StatState) = Unit
    override fun restoreState(state: StatState) = Unit
}

internal fun trackingWorker(label: String, armId: Int, handle: ResumableSearch): PortfolioWorker = PortfolioWorker.of(
    label,
    armId,
    TrackingResumableOptimizer(handle).session(),
    BacktrackParams(randomSeed = 0L),
    objective = LinearObjective(),
)

internal fun proofWorker(
    label: String,
    armId: Int,
    handle: ResumableSearch,
    retainCoverage: Boolean = false,
): PortfolioWorker = trackingWorker(label, armId, handle).also {
    it.auxiliaryProof = true
    it.improvementOnly = true
    it.retainInitialProofCoverage = retainCoverage
}

// Runs `block` and closes every worker afterwards.
internal inline fun List<PortfolioWorker>.useAll(block: () -> Unit) {
    try {
        block()
    } finally {
        forEach { it.close() }
    }
}

internal fun exactlyOneOver(n: Int): Problem = boolProblem(
    n,
    Cardinality.exactlyOne(IntArray(n) { Lit.make(it, true) }),
)

internal fun UnresolvedRealLeafFixture.worker(label: String, armId: Int): PortfolioWorker = PortfolioWorker.of(
    label,
    armId,
    solver.session(),
    params,
    objective = objective,
    withBound = { p, bound -> p.copy(objectiveBoundSupplier = bound) },
)

internal fun btArms(problem: Problem, n: Int, objective: LinearObjective? = null): List<PortfolioWorker> =
    List(n) { i ->
        PortfolioWorker.of(
            "bt#$i",
            i,
            BacktrackSolver(problem.bake()).session(),
            BacktrackParams(randomSeed = i.toLong()),
            objective = objective,
            withBound = { p, supplier -> p.copy(objectiveBoundSupplier = supplier) },
        )
    }

internal fun endlessCountedPortfolio(
    reached: MutableList<Int>,
    sliceMillis: Long,
    probeMillis: Long = 20L,
    minShares: DoubleArray = DoubleArray(0),
    clock: TimeSource.WithComparableMarks = TickingTimeSource(),
): Portfolio {
    val problem = boolProblem(3, Cardinality.atLeastOne(IntArray(3) { Lit.make(it, true) }))
    val objective = LinearObjective(boolWeights = longArrayOf(1L, 1L, 1L))
    val arms = List(2) { i ->
        val session = LocalSearchSolver(problem.bake()).session()
        PortfolioWorker.ofMinimize(
            "ls$i",
            i,
            countsInstructions = true,
        ) { _, _, token, limit ->
            reached += i
            session.improvements(
                objective,
                LocalSearchParams(randomSeed = 0L, cancellation = token, maxInstructions = limit),
            )
        }
    }
    val endless = 1_000_000_000_000L
    return Portfolio(
        arms,
        DiscountedThompson(arms.size, Random(0), Portfolio.DEFAULT_HALF_LIFE),
        baseSliceMillis = sliceMillis,
        maxSliceMillis = sliceMillis,
        baseSliceWork = endless,
        maxSliceWork = endless,
        probeSliceMillis = probeMillis,
        minShares = minShares,
    ).apply { runTimeSource = clock }
}

// A logical clock that advances by `tick` on every read, so time-sliced runs end after a fixed number of polls.
internal class TickingTimeSource(private val tick: Duration = 1.milliseconds) :
    AbstractLongTimeSource(DurationUnit.NANOSECONDS) {
    private var nanos = 0L

    override fun read(): Long {
        nanos += tick.inWholeNanoseconds
        return nanos
    }
}

internal fun sharedPoolTestClause(id: Int, lbd: Int, len: Int = 2): SharedClause =
    SharedClause(IntArray(len) { (id + it) * 2 }, LongArray(0), lbd = lbd)

internal val testSliceLimits = SliceLimits(1, 10, 10, 100, 1.5)
internal val cpOptProfile = ProblemProfile(ProblemClass.FiniteCp, optimizing = true, wide = false, scheduling = false)
internal val cpSatProfile = ProblemProfile(ProblemClass.FiniteCp, optimizing = false, wide = false, scheduling = false)
internal val mipOptProfile =
    ProblemProfile(ProblemClass.MixedInteger, optimizing = true, wide = false, scheduling = false)

internal fun testScheduler(
    arms: List<SchedulingArm>,
    lanes: Int = 1,
    workScheduled: Boolean = true,
    preparing: Boolean = false,
    hasResumableSearch: Boolean = true,
    busy: BooleanArray = BooleanArray(arms.size),
    retired: BooleanArray = BooleanArray(arms.size),
    minShares: DoubleArray = doubleArrayOf(),
    preIncumbentShares: DoubleArray = doubleArrayOf(),
    profile: ProblemProfile? = null,
    pickArm: Int = 0,
    limits: SliceLimits = testSliceLimits,
    clock: TestTimeSource = TestTimeSource(),
): PortfolioScheduler {
    val snap = Array(arms.size) { ArmSnapshot(preparationPending = preparing, hasResumableSearch = hasResumableSearch) }
    val roster = SchedulingRoster(arms, snap, busy, retired)
    val settings = SchedulerSettings(
        limits,
        clock,
        lanes = lanes,
        workScheduled = workScheduled,
        profile = profile,
        minShares = minShares,
        preIncumbentShares = preIncumbentShares,
    )
    return PortfolioScheduler(roster, settings, fixedBandit(arms.size, pickArm))
}

internal fun PortfolioScheduler.runTurn(
    arm: Int? = null,
    stats: SolveStats? = null,
    newSearch: Boolean = false,
    work: Long? = null,
    preparing: Boolean = false,
    creditArm: Int? = null,
    creditSignal: Signal? = null,
    beforeSettle: (PortfolioClaim) -> Unit = {},
    afterSettle: (PortfolioClaim) -> Unit = {},
): SegmentSettlement {
    val claim = checkNotNull(if (arm == null) claim(0) else claim(0) { it == arm })
    claim.preparing = preparing
    beforeSettle(claim)
    if (creditSignal != null) credit(creditArm ?: claim.arm, creditSignal, 1.0)
    val settlement = settle(
        claim,
        stats,
        newSearch = newSearch,
        work = work ?: claim.sliceWork,
        failed = false,
        initializationCancelled = false,
    )
    afterSettle(claim)
    finish(claim, 0L)
    return settlement
}

internal fun statsSearch(
    offers: (Int) -> Boolean = { false },
    start: Double = 1_000.0,
    onSlice: () -> Unit = {},
    statsProvider: () -> SolveStats = { SolveStats.EMPTY },
): ResumableSearch {
    val base = ScriptedSearch(offers, start = start, onSlice = onSlice)
    return object : ResumableSearch by base {
        override val stats: SolveStats get() = statsProvider()
    }
}

internal fun lsWorker(label: String, armId: Int, handle: ResumableSearch): PortfolioWorker =
    PortfolioWorker.ofMinimize(label, armId, countsInstructions = true, resumable = { handle }) { _, _, _, _ ->
        error("the retained handle must resume")
    }
