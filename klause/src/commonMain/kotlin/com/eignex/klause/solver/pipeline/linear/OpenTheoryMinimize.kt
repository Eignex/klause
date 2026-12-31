package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.linear.ExactWitness
import com.eignex.klause.ir.linear.asFraction
import com.eignex.klause.lp.BranchOptimum
import com.eignex.klause.lp.DescendingDirection
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.objectiveUnboundedBelow
import com.eignex.klause.lp.optimizeContinuousBranch
import com.eignex.klause.lp.statesOneBranch
import com.eignex.klause.presolve.OpenPresolveResult
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.presolve.closeOpenBounds
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solution.rationalSample
import com.eignex.klause.solver.incumbent.Publication
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.open.NativeSessionAssignment
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.OpenTheorySolveState
import com.eignex.klause.solver.open.SourceCoordinateWitness
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.open.exactRational
import com.eignex.klause.solver.open.minimizingWitnessExchange
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.backendName
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.toLongExact
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

// Keeps a round's outcome but reports the enclosing optimization's wall time.
internal fun SolveStats.withOptimizationEnvelope(envelope: SolveStats): SolveStats = copy(
    run = run.copy(wallMs = envelope.run.wallMs),
    lp = envelope.lp.mergedWith(lp),
)

/**
 * Minimizes a linear objective over an open source model by refuting bounds below the incumbent.
 *
 * Each round asks the model's own theory route to decide the model plus one row stating that the
 * objective beats the incumbent. A satisfying answer tightens the row; a refutation proves the incumbent
 * optimal.
 *
 * Every witness is also asked about its own branch: a ray along which the objective strictly decreases
 * states [OpenTheoryOptimum.Unbounded], where the descent would otherwise improve until a budget fired, and
 * an objective over continuous columns moves straight to the branch's optimum, since it has no next value
 * below the incumbent to step to.
 */
internal class OpenTheoryMinimizer(
    private val source: Problem,
    private val objective: LinearObjective,
    private val presolveConfig: PresolveConfig = PresolveConfig.DEFAULT,
    private val solutionSetSensitive: Boolean = false,
    private val presolveCancellation: ExecutionControl = ExecutionControl.Never,
    private val presolveBudget: PresolveBudget? = null,
    private val projections: PreparedFactorProjections? = null,
    private val gapTolerance: OptimalityTolerance? = source.semantics.effective.optimalityTolerance,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
) {
    private val terms = objective.intCoefficientValues.indices
        .filter { objective.intCoefficientValues[it] != 0L }.toIntArray()
    private val coefficients = LongArray(terms.size) { objective.intCoefficientValues[terms[it]] }
    private val weighsBooleans = objective.boolWeightValues.any { it != 0L }

    // Every value of the objective is an integer.
    private val integral = objective.realCoefficientValues.none { it != 0.0 }
    private val isConstant = terms.isEmpty() && !weighsBooleans && integral

    // The descent on a cost with real or Boolean terms reaches better solutions on the source as stated: with
    // presolve it ended 50 times worse on neos-3046615-murg, and worse on three more of 17 MIPLIB models.
    private val preparation = if (integral && !weighsBooleans) presolveConfig else PresolveConfig.NONE

    // The route of the model under an objective row. Read from the untransformed model: it is the contract a
    // caller can check up front, and the route the descent runs is selected again from what preparation produced.
    val theoryPipeline: ProblemPipeline by lazy {
        val planning = source.boundedForPlanning()
        (projections?.forEngineView(planning)?.let { planning.componentPlan(it) }
            ?: planning.componentPlan()).theoryPipeline
    }

    /** Minimizes the objective, tightening the bound until a round refutes it. */
    fun minimize(params: TheoryParams = TheoryParams()): OpenTheoryOptimum = descent(params).use { descent ->
        checkNotNull(descent.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { _, _ -> }) {
            "an unsliced descent never pauses"
        }
    }.withSourceSemantics(source.semantics)

    // `externalBound` is an objective value another arm has reached, read as each round starts: a round
    // refutes the better of it and the descent's own incumbent. Refuting an external bound proves only that
    // nothing beats that arm's value, reported as `OpenTheoryOptimum.Bounded` by
    // `TerminationReason.SearchExhausted`.
    internal fun descent(params: TheoryParams, externalBound: () -> BigFraction? = { null }): Descent =
        Descent(params, externalBound)

    // Preparation and each round's setup run whole in the slice that reaches them; a slice ends only inside a
    // round's search, or between rounds once its share is spent.
    internal inner class Descent(private val params: TheoryParams, private val externalBound: () -> BigFraction?) :
        AutoCloseable {
        private val sink = SolveStatsSink(backend = "")
        private val state = OpenTheorySolveState(params)

        // One incumbent for the whole descent: every witness a round proves feasible is offered here with
        // the value read off it, and the bound the next round refutes is whatever the offer installed.
        private val incumbents = minimizingWitnessExchange()
        private var opening: Opening? = null
        private var reuseOpeningBoundAttempt = false
        private var round: ResumableOpenTheory? = null

        // Whether the current round's row states a bound another arm reached rather than the descent's own.
        private var roundBoundExternal = false
        private var roundGapBound: BigFraction? = null
        private var verdict: OpenTheoryOptimum? = null

        // An infimum that the branch of some witness does not attain. A round asks for a value at it or below.
        private var limit: BigFraction? = null
        private var roundLimit: BigFraction? = null
        private var rayRefusedForEveryWitness = false

        // The least value any solution can approach, once a round proved that none attains it.
        var provedLimit: BigFraction? = null
            private set

        // The value below which nothing lies, when the descent ended within the declared gap of its bound.
        var provedGapBound: BigFraction? = null
            private set

        val isDone: Boolean get() = verdict != null

        // In `openWork` units.
        val work: Long get() = state.work.spent

        val stats: SolveStats get() = verdict?.stats ?: state.stats(round?.session)

        // Advances until a verdict, `global` firing, or the slice ending after `sliceWork` `openWork` units
        // (when non-negative) or `sliceMillis`. Returns null while the descent is paused.
        fun runSlice(
            global: ExecutionControl,
            sliceMillis: Long,
            sliceWork: Long,
            onIncumbent: (OpenTheoryAssignment, BigFraction) -> Unit,
        ): OpenTheoryOptimum? {
            verdict?.let { return it }
            val endWork = if (sliceWork >= 0L) state.work.spent + sliceWork else -1L
            val end =
                if (sliceMillis == Long.MAX_VALUE) null else TimeSource.Monotonic.markNow() + sliceMillis.milliseconds
            val opened = opening ?: open(global)?.also { opening = it } ?: return verdict
            var first = true
            while (true) {
                val spent = (endWork >= 0L && state.work.spent >= endWork) || end?.hasPassedNow() == true
                if (!first && spent) return null
                first = false
                if (round == null && (!state.work.hasAllowance() || remainingChecks() == 0L)) {
                    return decide(standing(TerminationReason.BudgetExhausted, finish(state.stats(null))))
                }
                val current = round ?: startRound(opened, global).also { round = it }
                val remainingWork = if (endWork < 0L) -1L else (endWork - state.work.spent).coerceAtLeast(0L)
                val remainingMillis = end?.let { (it - TimeSource.Monotonic.markNow()).inWholeMilliseconds }
                    ?.coerceAtLeast(0L) ?: Long.MAX_VALUE
                val result = current.runSlice(global, remainingMillis, remainingWork) ?: return null
                round = null
                endRound(result, global, onIncumbent)?.let { return decide(it) }
            }
        }

        private fun remainingChecks(): Long =
            (params.maxLeaves - state.work.snapshot().openTheoryChecks).coerceAtLeast(0L)

        // Prepare the source and close its open sides once for the whole descent; null with the verdict set when
        // that alone decides the model.
        private fun open(global: ExecutionControl): Opening? {
            // Preparation is the descent's first phase, so the caller's stop reaches it and its own summary is
            // what a run refuted here has to report — there is no round behind it to carry one.
            sink.start()
            val stop = presolveCancellation or params.cancellation or params.timeout or global
            if (stop()) {
                sink.stop()
                verdict = standing(if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled,
                    sink.snapshot())
                return null
            }
            if (theoryPipeline == ProblemPipeline.UNSUPPORTED_OPEN || theoryPipeline == ProblemPipeline.FINITE_CP) {
                sink.stop()
                verdict = standing(TerminationReason.Unsupported, sink.snapshot())
                return null
            }
            sink.backend = theoryPipeline.backendName()
            val mark = TimeSource.Monotonic.markNow()
            val prepared = PresolvePipeline.prepareSource(
                source,
                preparation,
                objective,
                solutionSetSensitive,
                stop,
                presolveBudget,
            )
            fun presolved(): SolveStats {
                sink.presolve = prepared.stats
                sink.stop()
                return sink.snapshot()
            }
            if (prepared.infeasible) {
                verdict = OpenTheoryOptimum.Infeasible(presolved())
                return null
            }
            // Ownership stays selected from the model as prepared, not from the closed one below. Closing a
            // column does not move a factor between components, but it does change what `componentPlan` reads:
            // a descent whose every side closed would select the finite route, which no round of it can run.
            val boundedPlan = prepared.planned(prepared.problem.boundedForPlanning(), projections, stop).plan
            if (stop() || boundedPlan.encodingDecline == EncoderDecline.RESOURCE) {
                prepared.elapsed = mark.elapsedNow()
                val reason = when {
                    params.timeout() -> TerminationReason.Timeout
                    stop() -> TerminationReason.Cancelled
                    else -> TerminationReason.BudgetExhausted
                }
                verdict = standing(reason, presolved())
                return null
            }
            // Close the open sides once for the whole descent. Every round decides this model plus a strictly
            // tighter objective row, and a row only removes solutions, so a bound proved here holds for every
            // round below it. Leaving the close to the rounds has each one re-derive the same bounds from the
            // declared sides, at one LP solve per open side per round.
            //
            // Not extra work: the opening round decides the model under no bound at all, so the close it would
            // have run is this one. A refutation here is over the genuinely open ranges rather than inside an
            // invented box, so it refutes the model itself — which, with no witness yet, is infeasibility.
            var closingInterrupted = false
            val closingStop = prepared.budget?.orSpent(stop) ?: stop
            val closingCancellation = object : ExecutionControl() {
                override fun isCancelled(): Boolean = closingStop().also { if (it) closingInterrupted = true }

                override val accounting: WorkMeter? get() = closingStop.accounting
            }
            val closed = prepared.problem.closeOpenBounds(
                closingCancellation, sink.lp, lpTuning = lpTuning,
            )
            val base = when (closed) {
                OpenPresolveResult.Refuted -> {
                    prepared.elapsed = mark.elapsedNow()
                    verdict = OpenTheoryOptimum.Infeasible(presolved())
                    return null
                }

                is OpenPresolveResult.Tightened -> closed.spec
            }
            prepared.elapsed = mark.elapsedNow()
            sink.presolve = prepared.stats
            // Every round decides `base` plus an objective bound row, so a completed opening close holds
            // across the whole descent without re-running per round.
            reuseOpeningBoundAttempt = !closingInterrupted && !stop() && prepared.budget?.remaining() != 0L
            return Opening(prepared, base, boundedPlan)
        }

        // The next round: the model under a row refuting the better of the incumbent and the external bound, or
        // the model itself while there is neither.
        private fun startRound(opened: Opening, global: ExecutionControl): ResumableOpenTheory {
            val own = incumbents.current()?.objective
            val external = externalBound()?.takeIf { !isConstant && (own == null || it < own) }
            roundBoundExternal = external != null
            val best = external ?: own
            // The opening round decides the model itself, so the row leaves plan and spec together until a
            // witness gives it a bound to state.
            val (spec, plan) = when {
                isConstant -> opened.base to opened.boundedPlan.forObjectiveRound(opened.base, appended = false)
                best == null -> opened.base to opened.boundedPlan.withoutAppendedFactor(opened.base)
                else -> opened.base.withAppendedFactors(listOf(rowBelow(best))).let { spec ->
                    spec to opened.boundedPlan.forObjectiveRound(spec, appended = true,
                        cancellation = presolveCancellation or params.cancellation or params.timeout or global)
                }
            }
            val engine = OpenTheoryEngine(
                OpenSourcePreparation.Planned(opened.prepared, spec, plan),
                presolveCancellation,
                reuseOpeningBoundAttempt,
                declaredRoute = opened.boundedPlan.theoryPipeline,
                lpTuning = lpTuning,
            )
            return ResumableOpenTheory(engine, params.copy(maxLeaves = remainingChecks()), state)
        }

        // The row of a round that has to beat `best` by more than the declared gap.
        private fun rowBelow(best: BigFraction): Factor {
            val floor = gapTolerance?.takeUnless { it.isExact }?.let { OptimalityGap(it).floor(best) } ?: best
            val cutoff = if (integral) floor.ceilInteger().asFraction() else floor
            roundLimit = limit?.takeIf { it < cutoff }
            roundGapBound = cutoff.takeIf { roundLimit == null && it < best }
            return roundLimit?.let(objective::atMost)
                ?: if (integral) rowAtMost(cutoff - BigFraction.ONE) else objective.below(cutoff)
        }

        // Read a finished round: the descent's verdict when it ends here, else null to go on to the next round.
        private fun endRound(
            result: OpenTheoryResult,
            global: ExecutionControl,
            onIncumbent: (OpenTheoryAssignment, BigFraction) -> Unit,
        ): OpenTheoryOptimum? = when (result) {
            is OpenTheoryResult.Sat -> {
                val value = objective.valueOf(result.assignment)
                install(result.assignment, value, onIncumbent)
                // A constant objective has no row to tighten: its first witness is already optimal, and a bound
                // below the constant would exclude every assignment rather than a worse one.
                if (isConstant) proven(finish(result.stats))
                else refineBranch(result.assignment, value, global, onIncumbent)?.let { ray ->
                    OpenTheoryOptimum.Unbounded(result.assignment, value, finish(result.stats), direction = ray)
                }
            }

            is OpenTheoryResult.Unsat -> {
                provedLimit = roundLimit
                provedGapBound = roundGapBound
                when {
                    roundLimit != null -> standing(TerminationReason.Unsupported, finish(result.stats))

                    // Nothing beats another arm's value, which proves that arm's witness optimal, not this one's.
                    roundBoundExternal -> standing(TerminationReason.SearchExhausted, finish(result.stats))

                    else -> proven(finish(result.stats))
                }
            }

            is OpenTheoryResult.Unknown -> standing(result.reason, finish(result.stats))
        }

        // Every round carries a row below the incumbent, so each witness it finds improves on it.
        private fun install(
            assignment: OpenTheoryAssignment,
            value: BigFraction,
            onIncumbent: (OpenTheoryAssignment, BigFraction) -> Unit,
        ) {
            check(incumbents.offer(assignment, value) is Publication.Installed) {
                "witness at $value does not improve its own bound"
            }
            onIncumbent(assignment, value)
        }

        // Improves on `witness` within its own branch, or returns a direction along which the objective descends
        // through that branch without limit.
        //
        // Asked of the model without the descent's own row. The row states that nothing feasible sits at the
        // incumbent or above it, which is a fact about where the descent has reached rather than one about the
        // model, and the ray the certificate looks for is the model's own.
        //
        // A model whose witnesses all lie in one branch refuses a ray once for all of them. Only a refusal is
        // remembered: a run the stop cut short decided nothing.
        private fun refineBranch(
            witness: OpenTheoryAssignment,
            value: BigFraction,
            global: ExecutionControl,
            onIncumbent: (OpenTheoryAssignment, BigFraction) -> Unit,
        ): List<BigFraction>? {
            if (rayRefusedForEveryWitness) return null
            val point = witness.exactWitness(source.numRealVars) ?: return null
            val stop = (global or params.timeout.withAccounting(params.cancellation) or params.cancellation)
                .shorten(OPEN_BRANCH_REFINEMENT_TIME_SHARE)
            if (integral) {
                val ray = source.objectiveUnboundedBelow(objective, point, stop, state.smt::observeSourceLp, lpTuning)
                rayRefusedForEveryWitness = ray == DescendingDirection.None && source.statesOneBranch()
                return (ray as? DescendingDirection.Found)?.direction
            }
            when (
                val branch =
                    source.optimizeContinuousBranch(objective, point, stop, state.smt::observeSourceLp, lpTuning)
            ) {
                is BranchOptimum.Unbounded -> return branch.direction

                is BranchOptimum.Attained -> if (branch.objective < value) {
                    install(witness.movedTo(branch.point), branch.objective, onIncumbent)
                }

                is BranchOptimum.Limit -> if (branch.bound < value && limit.let { it == null || branch.bound < it }) {
                    limit = branch.bound
                }

                BranchOptimum.Undecided -> Unit
            }
            return null
        }

        // The Booleans of this witness with the numeric columns of `point`, real columns first.
        private fun OpenTheoryAssignment.movedTo(point: List<BigFraction>): OpenTheoryAssignment =
            OpenTheoryAssignment.Sampled(rationalSample(
                BooleanArray(source.numBoolVars, ::boolValue),
                point.drop(source.numRealVars).map { it.num },
                point.take(source.numRealVars),
            ))

        private fun standing(reason: TerminationReason, stats: SolveStats): OpenTheoryOptimum {
            val standing = incumbents.current()
            return OpenTheoryOptimum.Bounded(standing?.assignment, standing?.objective, reason, stats)
        }

        // What the standing incumbent proves once the descent has nothing left to refute: it is optimal, or —
        // with no witness ever installed — the model is infeasible, because the round that ended the descent
        // was the opening one, which decided the model under no bound at all.
        //
        // Only for a descent that ended in a proof. A round the budget stopped refuted nothing, so its
        // incumbent bounds the optimum instead of naming it.
        private fun proven(stats: SolveStats): OpenTheoryOptimum {
            val standing = incumbents.current() ?: return OpenTheoryOptimum.Infeasible(stats)
            return OpenTheoryOptimum.Optimal(standing.assignment, standing.objective, stats, gapBound = provedGapBound)
        }

        private fun finish(round: SolveStats): SolveStats {
            sink.stop()
            return round.withOptimizationEnvelope(sink.snapshot()).copy(smt = state.smt.snapshot())
        }

        private fun decide(result: OpenTheoryOptimum): OpenTheoryOptimum {
            verdict = result
            close()
            return result
        }

        override fun close() {
            round?.close()
            round = null
        }
    }

    // What the descent prepares once: the prepared source, its closed model, and the plan selected with the row.
    private class Opening(val prepared: PreparedSource, val base: Problem, val boundedPlan: ComponentPlan)

    // The row that holds the objective at `bound` or below.
    //
    // Widened only when the right-hand side leaves 64 bits, which the descent can reach because it
    // subtracts one per improvement without knowing how far it will go. Widening unconditionally would
    // be sound and is not free: a wide row routes the exact core through its digit-chain encoder, which
    // on a model with thousands of rows costs more than deciding it.
    private fun rowAtMost(bound: BigFraction): Factor {
        if (weighsBooleans || !integral) return objective.atMost(bound)
        val rhs = bound.num - bigIntOf(objective.constant)
        if (rhs.fitsLong()) return Linear(coefficients.copyOf(), terms.copyOf(), LinearOp.LE, rhs.toLongExact())
        return Linear(terms, Array(coefficients.size) { bigIntOf(coefficients[it]) }, LinearOp.LE, rhs)
    }

    // This model plus the row in the shape ownership is selected from, or itself under a constant objective, which
    // has nothing to descend and no row to bound it by.
    //
    // The right-hand side, not the bound, is what the route reads, so the widest one a 64-bit row can
    // state is what is planned under: an edge this heavy carries no potential, so the difference fragment is
    // declined here rather than left to be invalidated by a row the descent later widens.
    private fun Problem.boundedForPlanning(): Problem {
        if (isConstant) return this
        val widest = BigFraction.ofLong(Long.MAX_VALUE) + BigFraction.ofLong(objective.constant)
        return withAppendedFactors(listOf(rowAtMost(widest)))
    }

    private fun LinearObjective.valueOf(assignment: OpenTheoryAssignment): BigFraction {
        var total = BigFraction.ofLong(constant)
        for (id in boolWeightValues.indices) {
            val weight = boolWeightValues[id]
            if (weight != 0L && assignment.boolValue(id)) total += BigFraction.ofLong(weight)
        }
        for (i in terms.indices) {
            total += BigFraction.ofLong(coefficients[i]) * exactRational(assignment.intValue(terms[i]))
        }
        for (id in realCoefficientValues.indices) {
            if (realCoefficientValues[id] == 0.0) continue
            total += realCoefficientValues[id].asFraction() * exactRational(assignment.realValue(id))
        }
        return total
    }
}

// Rational ray certificates cannot use an approximate or symbolic base coordinate.
internal fun OpenTheoryAssignment.exactWitness(realColumns: Int): ExactWitness? = when (this) {
    is SourceCoordinateWitness -> {
        val values = List(realColumns) { real(it).rational ?: return null }
        RouteWitness(realColumns, ::boolValue, values::get, { integer(it).asFraction() })
    }

    is TranscendentalAssignment -> {
        val values = List(realColumns) { exactRealValue(it).rational ?: return null }
        RouteWitness(realColumns, sample::boolValue, values::get, { sample.exactIntValue(it).asFraction() })
    }

    is OpenTheoryAssignment.Sampled -> sample.rationalRayWitness(realColumns)

    is OpenTheoryAssignment.ExactNra -> null

    is OpenTheoryAssignment.Rebuilt -> base.exactWitness(realColumns)?.let { under ->
        val recovered = ints
        RouteWitness(realColumns, ::boolValue, under::at) { id ->
            recovered?.get(id)?.asFraction() ?: under.at(realColumns + id)
        }
    }

    is NativeSessionAssignment -> base.exactWitness(realColumns)
}

private fun Sample.rationalRayWitness(realColumns: Int): ExactWitness? {
    val values = if (realColumns == 0) emptyList() else exactReals?.takeIf { it.size == realColumns } ?: return null
    return RouteWitness(realColumns, ::boolValue, values::get, { exactIntValue(it).asFraction() })
}

// Reals first, then integer columns.
private class RouteWitness(
    private val realColumns: Int,
    private val bool: (Int) -> Boolean,
    private val real: (Int) -> BigFraction,
    private val int: (Int) -> BigFraction,
) : ExactWitness {
    override fun at(column: Int): BigFraction = if (column < realColumns) real(column) else int(column - realColumns)

    override fun truth(boolVar: Int): Boolean = bool(boolVar)
}
