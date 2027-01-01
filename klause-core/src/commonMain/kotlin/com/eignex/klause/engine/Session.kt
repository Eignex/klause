package com.eignex.klause.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.count.ApproxCountConfig
import com.eignex.klause.count.Count
import com.eignex.klause.count.CountConfig
import com.eignex.klause.count.CountingRunner
import com.eignex.klause.count.ExactCountConfig
import com.eignex.klause.count.SampleQuality
import com.eignex.klause.count.SamplingConfig
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SampleResult
import com.eignex.klause.result.SatisfyResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.Objective

/**
 * Single-threaded per-instance scope and retained state for a [Solver]. Each operation captures
 * the merged assumption stack at invocation; later pushes override earlier scopes and call parameters.
 * Popping restores the preceding scope without changing the source problem. An operation must enforce
 * its scope or throw [UnsupportedOperationException]. Counting uses an isolated conditioned model.
 *
 * Fresh calls start fresh searches. Resumable handles retain their backend state between slices;
 * closeable streams retain their traversal between yields. An open handle or stream excludes other
 * operations and scope changes until completion, failure or close. [close] closes the active owner,
 * clears scopes and rejects subsequent operations. Repeated close is harmless.
 *
 * Sequences capture scopes at invocation and must be consumed sequentially. Use the open
 * streaming methods with `use` when stopping early. Local-search sessions retain learned weights,
 * backtracking sessions retain root-valid learned clauses, branching activities, and LP basis
 * state; the default [StatelessSession] retains only scopes and ownership.
 */
interface Session<P : SolverParams> : AutoCloseable {
    /** The backing solver. */
    val solver: Solver<P>

    /** The immutable source problem, independent of pushed scopes. */
    val problem: Problem get() = solver.problem

    /** Current depth of the assumption stack. */
    val depth: Int

    /** Push pins and deductions for subsequent operations; later pins win. */
    fun push(assumptions: Assumptions)

    /** Restore the preceding scope; throws when the stack is empty or an owner is active. */
    fun pop()

    /** Solve once under the captured scope. */
    fun solve(params: P): SolveResult

    /**
     * Solve once under the captured scope merged with [assumptions] and return a [SatisfyResult].
     * Explicit [assumptions] override pushed scopes and parameter pins.
     */
    fun satisfyUnderAssumptions(
        assumptions: Assumptions,
        params: P,
        minimizeCore: Boolean = false,
    ): SatisfyResult = satisfyUnderAssumptionsInSession(this, assumptions, params, minimizeCore)

    /** Open a satisfaction handle under the captured scope, or null when unsupported. */
    fun resumableSolve(params: P): ResumableSolve? = null

    /** Open an optimization handle under the captured scope, or null when unsupported. */
    fun resumable(objective: Objective, params: P): ResumableSearch? = null

    /** Draw one sample under the captured scope and close the draw's state. */
    fun sample(params: P): SampleResult = openSamples(params).takeSample(problem)

    /** Sample sequence under a scope captured at invocation; consume sequentially. */
    fun samples(params: P): Sequence<Sample>

    /** Enumeration under a scope captured at invocation; consume sequentially. */
    fun enumerate(params: P): Sequence<Sample>

    /** Approximate count under the captured scope. */
    fun approximateCount(config: ApproxCountConfig = ApproxCountConfig()): Count {
        requireUnscoped()
        return solver.approximateCount(config)
    }

    /** Anytime exact count under a scope captured at invocation. */
    fun exactCount(config: ExactCountConfig = ExactCountConfig()): Sequence<Count> {
        requireUnscoped()
        return solver.exactCount(config)
    }

    /** Best-effort exact/approximate count under the captured scope. */
    fun count(config: CountConfig = CountConfig()): Count {
        requireUnscoped()
        return solver.count(config)
    }

    /** Quality-tiered sampling under a scope captured at invocation. */
    fun samples(config: SamplingConfig, params: P): Sequence<Sample> = when (config.quality) {
        SampleQuality.CHEAP -> samples(params)
        SampleQuality.ACCURATE -> {
            requireUnscoped()
            solver.samples(config, params)
        }
    }

    /** Minimize under the captured scope, or reject unsupported optimization. */
    fun minimize(objective: Objective, params: P): MinimizeResult {
        requireUnscoped()
        return solver.optimizer().minimize(objective, params)
    }

    /** Incumbent sequence under a scope captured at invocation; consume sequentially. */
    fun improvements(objective: Objective, params: P): Sequence<MinimizeResult> {
        requireUnscoped()
        return solver.optimizer().improvements(objective, params)
    }

    /** Open a scoped sample cursor; close when stopping early. */
    fun openSamples(params: P): SearchStream<Sample> = samples(params).asSearchStream()

    /** Open a scoped quality-tiered sample cursor; close when stopping early. */
    fun openSamples(config: SamplingConfig, params: P): SearchStream<Sample> = samples(config, params).asSearchStream()

    /** Open a scoped enumeration cursor; close when stopping early. */
    fun openEnumerate(params: P): SearchStream<Sample> = enumerate(params).asSearchStream()

    /** Open a scoped exact-count cursor; close when stopping early. */
    fun openExactCount(config: ExactCountConfig = ExactCountConfig()): SearchStream<Count> =
        exactCount(config).asSearchStream()

    /** Open a scoped incumbent cursor; close when stopping early. */
    fun openImprovements(objective: Objective, params: P): SearchStream<MinimizeResult> =
        improvements(objective, params).asSearchStream()

    /** Release the active owner and retained session state; idempotent. */
    override fun close() {}
}

private fun Session<*>.requireUnscoped() {
    if (depth != 0) throw UnsupportedOperationException("this session does not implement scoped operations")
}

@Suppress("UNCHECKED_CAST")
private fun <P : SolverParams> Solver<P>.optimizer(): Optimizer<P> = this as? Optimizer<P>
    ?: throw UnsupportedOperationException("Solver ${this::class.simpleName} does not implement Optimizer")

/** A [Session] retaining assumption scopes and exclusive ownership of open searches. */
open class StatelessSession<P : SolverParams>(override val solver: Solver<P>) : Session<P> {
    private val stack = ArrayDeque<Assumptions>()
    private var cachedMerged: Assumptions? = null
    private var closed = false
    private var active: AutoCloseable? = null

    override val depth: Int get() = stack.size

    /** Reject operations on a closed session or while an open search owns it. */
    protected fun ensureAvailable() {
        check(!closed) { "session is closed" }
        check(active == null) { "session already has an active search" }
    }

    override fun push(assumptions: Assumptions) {
        ensureAvailable()
        stack.addLast(assumptions)
        if (!assumptions.isEmpty || !assumptions.deductions.isEmpty) cachedMerged = null
    }

    override fun pop() {
        ensureAvailable()
        require(stack.isNotEmpty()) { "Session.pop on an empty assumption stack" }
        val removed = stack.removeLast()
        if (!removed.isEmpty || !removed.deductions.isEmpty) cachedMerged = null
    }

    /** Merge scopes onto parameters, with later pushes winning. */
    @Suppress("UNCHECKED_CAST")
    protected fun applyStack(params: P): P {
        ensureAvailable()
        return if (stack.isEmpty()) params else params.withAssumptions(mergedStack()) as P
    }

    private fun mergedStack(): Assumptions =
        cachedMerged ?: Assumptions.mergeAll(stack).also { cachedMerged = it }

    private fun <T> guarded(sequence: Sequence<T>): Sequence<T> = Sequence {
        ensureAvailable()
        val cursor = sequence.iterator()
        object : Iterator<T> {
            override fun hasNext(): Boolean {
                ensureAvailable()
                return cursor.hasNext()
            }
            override fun next(): T {
                ensureAvailable()
                if (!cursor.hasNext()) throw NoSuchElementException()
                return cursor.next()
            }
        }
    }

    private fun <T : Any> own(source: SearchStream<T>, transform: (T) -> T = { it }): SearchStream<T> {
        val owned = PullSearchStream(
            pull = { if (source.hasNext()) transform(source.next()) else null },
            release = {
                try {
                    source.close()
                } finally {
                    active = null
                }
            },
            terminal = { source.isDone },
        )
        active = owned
        return owned
    }

    @InternalKlauseApi
    protected open val scopedSolver: Solver<P> get() = solver

    @InternalKlauseApi
    open val isRootUnsat: Boolean get() = solver.problem.rootDeductions is PropagationResult.Unsat

    override fun solve(params: P): SolveResult =
        solveScoped(applyStack(params)).withSourceSemantics(solver.problem.semantics)

    override fun satisfyUnderAssumptions(
        assumptions: Assumptions,
        params: P,
        minimizeCore: Boolean,
    ): SatisfyResult {
        ensureAvailable()
        return satisfyUnderAssumptionsInSession(
            this,
            assumptions,
            params,
            minimizeCore,
            pushedScope = mergedStack(),
            isRootUnsat = { isRootUnsat },
        )
    }

    override fun resumableSolve(params: P): ResumableSolve? {
        val scoped = applyStack(params)
        val source = (scopedSolver as? ResumableSolver<P>)?.resumableSolve(scoped) ?: return null
        return ownSolve(source) { active = null }.also { active = it }
    }

    override fun resumable(objective: Objective, params: P): ResumableSearch? {
        val scoped = applyStack(params)
        val source = (scopedSolver as? ResumableOptimizer<P>)?.resumable(objective, scoped) ?: return null
        return ownSearch(source) { active = null }.also { active = it }
    }

    override fun samples(params: P): Sequence<Sample> =
        guarded(scopedSolver.samples(applyStack(params)).map { it.withSourceSemantics(solver.problem.semantics) })
    override fun enumerate(params: P): Sequence<Sample> =
        guarded(scopedSolver.enumerate(applyStack(params)).map { it.withSourceSemantics(solver.problem.semantics) })

    override fun samples(config: SamplingConfig, params: P): Sequence<Sample> {
        val scoped = applyStack(params)
        return guarded(qualitySamples(config, scoped).map { it.withSourceSemantics(solver.problem.semantics) })
    }

    private fun qualitySamples(config: SamplingConfig, params: P): Sequence<Sample> = when (config.quality) {
        SampleQuality.CHEAP -> scopedSolver.samples(params)
        SampleQuality.ACCURATE -> solver.samples(config, params)
    }

    override fun approximateCount(config: ApproxCountConfig): Count {
        ensureAvailable()
        return if (stack.isEmpty()) solver.approximateCount(config)
        else counting.approximate(config, mergedStack())
    }

    override fun exactCount(config: ExactCountConfig): Sequence<Count> = guarded(exactCountSequence(config))

    private fun exactCountSequence(config: ExactCountConfig): Sequence<Count> {
        ensureAvailable()
        return if (stack.isEmpty()) solver.exactCount(config) else counting.exact(config, mergedStack())
    }

    override fun count(config: CountConfig): Count {
        ensureAvailable()
        return if (stack.isEmpty()) solver.count(config)
        else counting.count(config, mergedStack())
    }

    override fun minimize(objective: Objective, params: P): MinimizeResult {
        val scoped = applyStack(params)
        return scopedSolver.optimizer().minimize(objective, scoped).withSourceSemantics(solver.problem.semantics)
    }

    override fun improvements(objective: Objective, params: P): Sequence<MinimizeResult> {
        val scoped = applyStack(params)
        return guarded(scopedSolver.optimizer().improvements(objective, scoped).map {
            it.withSourceSemantics(solver.problem.semantics)
        })
    }

    override fun openSamples(params: P): SearchStream<Sample> = own(scopedSolver.openSamples(applyStack(params))) {
        it.withSourceSemantics(solver.problem.semantics)
    }

    override fun openEnumerate(params: P): SearchStream<Sample> = own(scopedSolver.openEnumerate(applyStack(params))) {
        it.withSourceSemantics(solver.problem.semantics)
    }

    override fun openSamples(config: SamplingConfig, params: P): SearchStream<Sample> {
        val scoped = applyStack(params)
        return own(openQualitySamplesScoped(config, scoped)) { it.withSourceSemantics(solver.problem.semantics) }
    }

    override fun openExactCount(config: ExactCountConfig): SearchStream<Count> =
        own(exactCountSequence(config).asSearchStream())

    override fun openImprovements(objective: Objective, params: P): SearchStream<MinimizeResult> {
        val scoped = applyStack(params)
        return own(scopedSolver.optimizer().openImprovements(objective, scoped)) {
            it.withSourceSemantics(solver.problem.semantics)
        }
    }

    @InternalKlauseApi
    open fun solveScoped(params: P): SolveResult = scopedSolver.solve(params)

    @InternalKlauseApi
    open val counting: CountingRunner get() = solver.problem.openCounting()

    @InternalKlauseApi
    open fun openQualitySamplesScoped(config: SamplingConfig, params: P): SearchStream<Sample> =
        when (config.quality) {
            SampleQuality.CHEAP -> scopedSolver.openSamples(params)
            SampleQuality.ACCURATE -> qualitySamples(config, params).asSearchStream()
        }

    override fun close() {
        if (closed) return
        closed = true
        try {
            active?.close()
        } finally {
            active = null
            stack.clear()
            cachedMerged = null
        }
    }
}
