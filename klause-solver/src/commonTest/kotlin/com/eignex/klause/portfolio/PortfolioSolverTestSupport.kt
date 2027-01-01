package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.UnresolvedRealLeafFixture
import com.eignex.klause.boolProblem
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.ResumableSolver
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.engine.SlicePausableSearch
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.bandit.UnivariateBandit
import com.eignex.kumulant.core.StatState
import com.eignex.kumulant.core.StateList
import kotlin.random.Random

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
