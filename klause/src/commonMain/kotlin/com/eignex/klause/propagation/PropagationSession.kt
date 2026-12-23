package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.WatchedPseudoBooleanPropagator
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.stats.ValueOrderingStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PagedByteColumn
import com.eignex.klause.util.SHARING_MEMORY_DEFAULT_SCRATCH_ENTRIES
import com.eignex.klause.util.SHARING_MEMORY_DEFAULT_WORK
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.klause.util.SharingMemorySnapshot
import com.eignex.klause.util.StopPolling
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.pollStop
import com.eignex.klause.util.resumeArithmetic
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import kotlin.math.ln

/** Variable kind discriminator for [PropagationSession.popUntilUnpinned]. */
enum class VarKind {
    /** A Boolean variable. */
    Bool,

    /** An integer variable. */
    Int,
}

/**
 * Stateful propagator with a decision trail. Each push via [pinBool] / [pinInt] adds a [decisionLevel] and
 * propagates incrementally; an Unsat result carries `conflictLevels` for backjumping and leaves the trail at the
 * pre-push level. [popLast] / [popToLevel] rewind through the undo log in O(changes) without re-propagation.
 *
 * Not thread-safe. One consumer per session.
 */
class PropagationSession private constructor(
    /** The problem being propagated. */
    val problem: Problem,
    private var cancellation: ExecutionControl,
    propagationCancelFloor: Int,
    nativeSat: Boolean,
    pbLearning: Boolean,
    /** Engine projection shared by this session and its state. */
    val projection: PropagationProblem,
    preparedState: PropagationState? = null,
    rootConflict: IntArray? = null,
    preparedBuffers: PropagationSessionBuffers? = null,
    preparedMark: PropagationState.LevelMark? = null,
    initialAssumptions: Assumptions = Assumptions.None,
    pointCheckRoot: Boolean = false,
    cumulativeUnarySubsets: Boolean = false,
    costAware: Boolean = false,
    onPropagationWork: ((() -> Long) -> Unit)? = null,
    retainedRootClauses: List<RetainedBooleanClause> = emptyList(),
    rebindable: Boolean = false,
) {
    /** Construct a private propagation projection over [problem]. */
    constructor(
        problem: Problem,
        cancellation: ExecutionControl = ExecutionControl.Never,
        propagationCancelFloor: Int = PROPAGATION_CANCEL_FLOOR,
        nativeSat: Boolean = false,
        pbLearning: Boolean = false,
    ) : this(problem, cancellation, propagationCancelFloor, nativeSat, pbLearning, PropagationProblem(problem))

    internal constructor(
        projection: PropagationProblem,
        cancellation: ExecutionControl = ExecutionControl.Never,
        propagationCancelFloor: Int = PROPAGATION_CANCEL_FLOOR,
        nativeSat: Boolean = false,
        pbLearning: Boolean = false,
        cumulativeUnarySubsets: Boolean = false,
        attribution: Boolean = false,
        historicalTables: Boolean = false,
        costAware: Boolean = false,
        reasonPreflight: Boolean = false,
        onPropagationWork: ((() -> Long) -> Unit)? = null,
        retainedRootClauses: List<RetainedBooleanClause> = emptyList(),
        rebindable: Boolean = false,
    ) : this(
        projection.problem, cancellation, propagationCancelFloor, nativeSat, pbLearning, projection,
        cumulativeUnarySubsets = cumulativeUnarySubsets,
        costAware = costAware, onPropagationWork = onPropagationWork,
        retainedRootClauses = retainedRootClauses, rebindable = rebindable,
    )

    // Checks the decided point against what propagation leaves open: the binary64 rows over discrete columns and the
    // original factors of custom projections. Factors in `enforcingPeers` are enforced elsewhere.
    internal fun checkSelectedProjection(
        checks: SelectedProjectionChecks? = projection.selection?.originalChecks,
        enforcingPeers: Set<Int> = emptySet(),
    ): ComponentCheck {
        if (!projection.discreteFloatRows.isEmpty) {
            val point = Sample(
                BooleanArray(problem.numBoolVars) { boolValue(it) ?: false },
                LongArray(problem.numIntVars) { intDomain(it).min },
            )
            // The session's own work already carries these units to its caller.
            val metered = ExecutionControl { cancellation() }
                .withAccounting(ExecutionControl(accounting = WorkMeter { state.work += it }))
            val violated = projection.discreteFloatRows.violatedBy(point, metered, enforcingPeers)
                ?: return ComponentCheck.Indeterminate
            if (violated.isNotEmpty()) return ComponentCheck.Infeasible()
        }
        return checks?.check(this, cancellation) ?: ComponentCheck.Feasible
    }

    internal fun recordProjectionCheck(checker: PropagationSession) {
        state.work += checker.work
        state.preparationIndexWork += checker.state.preparationIndexWork
        state.propagationNanos += checker.propagationNanos
    }

    private var retainedState: PropagationState? =
        preparedState ?: (if (pointCheckRoot) {
            PropagationState.pointCheck(projection, initialAssumptions)
        } else {
            PropagationState.forSession(projection, initialAssumptions, nativeSat, pbLearning, rebindable)
        }).also {
            it.cancelFloor = propagationCancelFloor
            it.cumulativeUnarySubsets = cumulativeUnarySubsets
            if (costAware) it.factorQueue.schedule = PropagationSchedule()
        }
    private val state: PropagationState get() = checkNotNull(retainedState) { "propagation session is released" }
    private var retiredWork = 0L
    private var retiredPropagationNanos = 0L
    private var retiredPropagationCount = 0L
    private var retiredLifecycle: Map<String, Long> = emptyMap()
    private var retiredPreparationStatistics: Map<String, Long> = emptyMap()

    internal fun releaseRetainedState() {
        val owner = retainedState ?: return
        if (owner.selectedRetirements.hasRequests) {
            owner.work += 8L
            owner.selectedRetirements.release()
        }
        retiredWork = owner.work
        retiredPropagationNanos = owner.propagationNanos
        retiredPropagationCount = owner.propagations
        retiredLifecycle = learnedLifecycle()
        retiredPreparationStatistics = preparationStatistics()
        retainedState = null
        levelStates = emptyArray()
        levelStamp = LongArray(0)
        levelTop = 0
        sharedLearningMemory = null
        sharedLearningPosition = null
        retainedSharingMemory = null
        retainedSharingSize = null
        retainedInprocessingMemory = null
        simplifiedRootSources = null
        pendingRootSourceRetirement = null
    }

    /** Called with each variable a backtrack unassigns: bool id `v`, int id `numBoolVars + v`. */
    var unassignListener: ((Int) -> Unit)?
        get() = state.unassignListener
        set(value) {
            state.unassignListener = value
        }

    internal var retractingListener: ((Int) -> Unit)?
        get() = state.retractingListener
        set(value) {
            state.retractingListener = value
        }

    // `levelStates[L]` is the mark after level `L`'s fixpoint; index 0 is post-bake.
    private var levelStates: Array<PropagationState.LevelMark?> = arrayOfNulls(8)
    private var levelStamp = LongArray(levelStates.size)
    private var nextLevelStamp = 0L
    private var levelTop: Int = 0
    private fun levelLast(): PropagationState.LevelMark = requireNotNull(levelStates[levelTop - 1])

    internal class PremiseOrigin(
        val position: Int,
        val level: Int,
        val levelStamp: Long,
        val root: Int,
    )

    internal fun premiseOrigin(root: Int): PremiseOrigin? {
        val native = retainedState ?: return null
        if (!native.undoLogging || root !in 0 until levelTop) return null
        val mark = levelLast()
        if (mark.undoSize != native.undoTop || mark.atomUndoSize != native.atoms.undoAtomId.size ||
            mark.pinOrderSize != native.boolPinOrder.size
        ) return null
        val level = levelTop - 1
        return PremiseOrigin(mark.undoSize, level, levelStamp[level], root)
    }

    // The journal below a live level only grows: a later mark of the same level extends it past the origin, and
    // rewinding below the origin pops its level. The stamp renews on push, so a retained stamp proves the prefix up
    // to the origin unchanged, and with it the root beneath.
    internal fun premiseState(origin: PremiseOrigin): PropagationState? = retainedState?.takeIf {
        origin.level < levelTop && levelStamp[origin.level] == origin.levelStamp && origin.position <= it.undoTop
    }

    private fun levelPush(m: PropagationState.LevelMark) {
        state.checkBindingCurrent()
        if (levelTop == levelStates.size) {
            levelStates = levelStates.copyOf(levelStates.size * 2)
            levelStamp = levelStamp.copyOf(levelStates.size)
        }
        levelStates[levelTop] = m
        levelStamp[levelTop++] = ++nextLevelStamp
    }
    private fun levelPop() {
        levelTop--
        levelStates[levelTop] = null
    }
    private fun levelTruncateAfterRoot() {
        for (i in 1 until levelTop) levelStates[i] = null
        levelTop = 1
    }

    // Decision pins only. Implied facts are read from `state`.
    // `trail` entries are `v` (bool) or `numBoolVars + v` (int).
    private val nativeBoolPins =
        if (preparedBuffers == null && state.nativeEngine != null) PagedByteColumn(problem.numBoolVars) else null
    private val boolPinned = preparedBuffers?.boolPinned
        ?: if (nativeBoolPins == null) IntArray(problem.numBoolVars) { -1 } else null

    private val intPinnedSet: BooleanArray = preparedBuffers?.intPinnedSet ?: (BooleanArray(problem.numIntVars))
    private val intPinnedVal: LongArray = preparedBuffers?.intPinnedVal ?: (LongArray(problem.numIntVars))
    private val intPinnedLevel: IntArray = IntArray(problem.numIntVars)
    private val trail: IntArrayList = IntArrayList()
    private var seededRestrictions: DeducedRestrictions = DeducedRestrictions.None
    private var scopedLearnedAssertion = false

    private fun decisionBoolPin(variable: Int): Int {
        val native = nativeBoolPins
        return if (native != null) native[variable].toInt() - 1 else checkNotNull(boolPinned)[variable]
    }

    private fun setDecisionBoolPin(variable: Int, value: Int) {
        val native = nativeBoolPins
        if (native != null) native[variable] = (value + 1).toByte()
        else checkNotNull(boolPinned)[variable] = value
    }

    private fun recordScopedAssertion() {
        scopedLearnedAssertion = true
    }

    private var scopeNextIntegerRow = false
    private var integerRowPublicationLevel = 0
    internal val canProjectTreeConflict: Boolean get() = !scopedLearnedAssertion && !fixpointCancelled
    private var simplifiedRootSources: MutableSet<Int>? = null
    private var inprocessingRootPending = false
    internal data class RootSourceRetirement(val factor: Int, val literals: IntArray)
    internal var pendingRootSourceRetirement: RootSourceRetirement? = null
        private set

    internal fun retainRootSourceRetirement(factor: Int, literals: IntArray) {
        check(factor in 0 until problem.numFactors && pendingRootSourceRetirement == null)
        pendingRootSourceRetirement = RootSourceRetirement(factor, literals)
    }

    internal fun resumeInprocessingRoot(): Boolean = withRequiredInprocessingCancellation {
        if (!inprocessingRootPending) return@withRequiredInprocessingCancellation false
        check(decisionLevel == 0 && seededRestrictions.isEmpty && !scopedLearnedAssertion)
        if (cancelRequested) return@withRequiredInprocessingCancellation true
        state.runCancelled = false
        val conflict = state.inprocessingFixpoint(-1, cancellation)
        if (conflict != null) bakedUnsat = PropagationResult.Unsat(conflictLevels = conflict)
        inprocessingRootPending = state.runCancelled
        if (!inprocessingRootPending) levelStates[levelTop - 1] = state.mark()
        true
    }

    internal val canSimplifyRoot: Boolean
        get() = decisionLevel == 0 && seededRestrictions.isEmpty && !scopedLearnedAssertion &&
            !fixpointCancelled && !isUnsatAtRoot

    internal val rootClauseCount: Int get() = problem.numFactors + learnedClauseCount

    internal var learnedClauseRevision: Long = 0L
        private set

    internal fun learnedClauseLiteralCount(index: Int): Int = state.nativeEngine?.literalCountOf(index)
        ?: (state.learned.store[index] as? ClausePropagator)?.literals?.size ?: 0

    internal fun chargeInprocessingWork(count: Long) {
        state.work += count
    }

    internal val rootProbeVariableCount: Int get() = problem.numBoolVars + state.atoms.intVar.size

    internal fun canProbeRootAtom(variable: Int): Boolean =
        state.atoms.kind[variable - problem.numBoolVars] != AtomKind.EQ

    internal fun rootSourceClauseSize(factor: Int): Int {
        if (simplifiedRootSources?.contains(factor) == true) return 0
        return if (usesNativeSat || state.nativeBaseClauseAt(factor)) {
            (problem.factors[factor] as? Clause)?.literals?.size ?: 0
        } else (projection.enginePropagators[factor] as? ClausePropagator)?.literals?.size ?: 0
    }

    internal fun rootClauseLiterals(
        factor: Int,
        limit: Int,
        includePermanent: Boolean = false,
        includeAtoms: Boolean = false,
    ): IntArray? {
        if (simplifiedRootSources?.contains(factor) == true) return null
        if (factor < problem.numFactors) {
            val literals = if (usesNativeSat || state.nativeBaseClauseAt(factor)) {
                (problem.factors[factor] as? Clause)?.literals
            } else (projection.enginePropagators[factor] as? ClausePropagator)?.literals
            if (literals == null || literals.size > limit) return null
            state.work += literals.size
            if (!literals.all { lit -> Lit.variable(lit) < problem.numBoolVars }) {
                return null
            }
            return literals
        }
        val index = factor - problem.numFactors
        if (!isLearnedClause(index) || (!includePermanent && learnedClausePermanent(index))) return null
        val size = learnedClauseLiteralCount(index)
        if (size > limit) return null
        state.work += size.toLong() * (if (usesNativeSat) 2L else 1L)
        val literals = learnedClauseLiterals(index)
        val variables = if (includeAtoms) rootProbeVariableCount else problem.numBoolVars
        if (!literals.all { lit -> Lit.variable(lit) < variables }) {
            return null
        }
        return literals
    }

    internal fun addRootDerivedClause(
        clause: Clause,
        lbd: Int,
        origin: Int,
        sourceReplacement: Boolean,
        ownedLiterals: Boolean = false,
    ): PropagationResult = withRequiredInprocessingCancellation {
        check(canSimplifyRoot)
        val base = state.undoTop
        val fid = state.addLearnedClause(clause, lbd, permanent = sourceReplacement, origin = origin,
            ownedLiterals = ownedLiterals)
        settleRoot(base, state.inprocessingFixpoint(fid, cancellation))
    }

    // Publishes a root fixpoint: a conflict is the session's verdict, and only a finished one moves the root mark.
    private fun settleRoot(base: Int, conflict: IntArray?): PropagationResult {
        inprocessingRootPending = state.runCancelled
        if (conflict != null) return revertAndUnsat(conflict).also { bakedUnsat = it }
        if (inprocessingRootPending) return PropagationResult.Implied.EMPTY
        levelStates[levelTop - 1] = state.mark()
        return impliedSince(base)
    }

    internal fun markRootUnsat() {
        check(canSimplifyRoot)
        bakedUnsat = PropagationResult.Unsat(conflictLevels = emptyIntArray())
        levelStates[levelTop - 1] = state.mark()
    }

    internal val attachedParityCount: Int get() = state.attachedParities?.size ?: 0

    internal fun attachRootParities(parities: List<GaussianXor>): PropagationResult =
        withRequiredInprocessingCancellation {
            check(canSimplifyRoot)
            val base = state.undoTop
            state.setAttachedParities(parities)
            settleRoot(base, state.runAttachedParityFixpoint(cancellation))
        }

    internal fun retireRootSource(factor: Int, literals: IntArray) {
        check(canSimplifyRoot && factor < problem.numFactors)
        val retired = simplifiedRootSources ?: HashSet<Int>().also { simplifiedRootSources = it }
        retired.add(factor)
        val native = state.nativeEngine ?: state.nativeBaseClauses?.takeIf { state.nativeBaseClauseAt(factor) }
        if (native != null) native.retireRootSource(factor)
        else if (!state.removeInlineBoolWatches(factor, literals.size > 1)) {
            for (literal in literals) state.removeBoolWatch(factor, literal, onlyIndexed = true)
        }
        if (pendingRootSourceRetirement?.factor == factor) pendingRootSourceRetirement = null
    }

    private val impliedIntUndo: IntArray = preparedBuffers?.impliedIntUndo ?: (IntArray(problem.numIntVars) { -1 })
    private fun encBool(v: Int): Int = v
    private fun encInt(v: Int): Int = problem.numBoolVars + v
    private fun trailIsBool(enc: Int): Boolean = enc < problem.numBoolVars

    /**
     * The clause forbidding the exact total assignment `(bools, ints)`. Unlike blocking the decisions, it also
     * excludes the same assignment reached through another decision sequence.
     */
    fun assignmentNogood(bools: BooleanArray, ints: LongArray): IntArray {
        val out = IntArray(bools.size + ints.size)
        var j = 0
        for (v in bools.indices) out[j++] = Lit.make(v, !bools[v])
        for (v in ints.indices) out[j++] = Lit.make(state.atomVarEq(v, ints[v]), false)
        return out
    }

    internal fun equalityLit(varId: Int, value: Long, positive: Boolean = true): Int =
        Lit.make(state.atomVarEq(varId, value), positive)

    /** Literal `x_v ≥ threshold` ([positive]) or its negation — for LP/energetic explanation
     *  clauses, whose reason atoms are absolute variable bounds. */
    fun boundGeLit(v: Int, threshold: Long, positive: Boolean): Int = Lit.make(state.atomVarGe(v, threshold), positive)

    /** Literal `x_v ≤ threshold` ([positive]) or its negation. See [boundGeLit]. */
    fun boundLeLit(v: Int, threshold: Long, positive: Boolean): Int = Lit.make(state.atomVarLe(v, threshold), positive)

    // Read by heuristics that run propagation inside one decision, since the engine only polls between nodes.
    internal val cancelRequested: Boolean get() = state.work >= state.workLimit || cancellation.pollStop()

    internal fun extensionalDensities(variable: Int, values: LongArray, maxVisits: Int = 65_536): DoubleArray? {
        if (fixpointCancelled || state.factorQueue.pending || state.dirtyBools.isNotEmpty() ||
            state.dirtyInts.isNotEmpty()
        ) {
            return null
        }
        val occurrences = projection.intOccurrences[variable]
        var remaining = maxVisits.coerceIn(0, 65_536)
        val visit = {
            state.checkFiniteWork()
            remaining-- > 0
        }
        var scores: DoubleArray? = null
        state.finiteWork.begin()
        try {
            state.finiteWork.checkNow()
            for (fid in occurrences) {
                if (!visit()) return null
                val provider = projection.enginePropagators[fid] as? ExtensionalSupportProvider ?: continue
                val counts = provider.supportCounts(state, fid, variable, values, visit) ?: return null
                val combined = scores ?: DoubleArray(values.size).also { scores = it }
                for (i in values.indices) combined[i] += ln(counts.supporting[i].toDouble() / counts.total)
            }
        } catch (_: FinitePropagationInterrupted) {
            probeCancelled = true
            return null
        }
        return scores
    }

    /** True once a fixpoint was cut short by the [cancellation] deadline (sticky). The engine must
     *  then abort to `BudgetCapped` rather than read the partial state as a solved leaf. */
    val fixpointCancelled: Boolean get() = state.runCancelled

    // Set when a value probe saw the deadline fire; the brancher reads and clears it per node and polls before
    // committing another decision. Not sticky: a probe leaves no partial state behind.
    internal var probeCancelled: Boolean = false

    // Initial point pins can refute this root while the underlying model remains feasible.
    private var bakedUnsat: PropagationResult.Unsat? = null
    private var interruptedReseed = false

    internal val rootWork: Long
    internal val rootPropagationNanos: Long
    internal val work: Long get() = retainedState?.work ?: retiredWork
    internal val valueOrdering = ValueOrderingStatsSink()
    internal fun visitValueScore(): Boolean {
        if (cancelRequested) {
            probeCancelled = true
            return false
        }
        state.work++
        return true
    }
    internal val propagationNanos: Long get() = retainedState?.propagationNanos ?: retiredPropagationNanos

    private var requiredInprocessingCancellation: ExecutionControl? = null

    internal fun <T> withInprocessingCancellation(token: ExecutionControl, operation: () -> T): T {
        val previous = requiredInprocessingCancellation
        if (previous == null) requiredInprocessingCancellation = cancellation
        return try {
            withCancellation(token) { withoutNativeWatchTransitions(operation) }
        } finally {
            requiredInprocessingCancellation = previous
        }
    }

    private fun <T> withRequiredInprocessingCancellation(operation: () -> T): T =
        usingCancellation(requiredInprocessingCancellation ?: cancellation) { withoutNativeWatchTransitions(operation) }

    private fun <T> withoutNativeWatchTransitions(operation: () -> T): T {
        val native = state.nativeEngine ?: return operation()
        return native.withoutWatchTransitions(operation)
    }

    internal fun <T> withCancellation(token: ExecutionControl, operation: () -> T): T = usingCancellation(
        if (token === cancellation || token === ExecutionControl.Never) {
            cancellation
        } else {
            PropagationControl(cancellation, token)
        },
        operation,
    )

    internal fun <T> withWorkLimit(units: Long?, operation: () -> T): T {
        if (units == null) return operation()
        require(units >= 0L)
        val previous = state.workLimit
        state.workLimit = minOf(previous, state.work + minOf(units, Long.MAX_VALUE - state.work))
        return try {
            operation()
        } finally {
            state.workLimit = previous
        }
    }

    internal fun <T> withProbeInvocation(token: ExecutionControl, operation: () -> T): T {
        check(!fixpointCancelled)
        // A rolled-back probe keeps its completed prefix; its caller supplies the full current scope.
        probeCancelled = false
        return usingCancellation(token, operation)
    }

    private fun <T> usingCancellation(token: ExecutionControl, operation: () -> T): T {
        val previous = cancellation
        cancellation = token
        return try {
            state.finiteWork.withCancellation(token, operation)
        } finally {
            cancellation = previous
        }
    }

    init {
        onPropagationWork?.invoke { work }
        val conflict = if (preparedState == null) {
            if (!state.seeded) state.conflictLevels ?: emptyIntArray()
            else {
                state.installRetainedRootClauses(retainedRootClauses)
                var root = state.runToFixpoint(allFactors = true, cancellation = cancellation)
                if (root == null && !state.runCancelled) {
                    val installed = state.installBakedRootBools()
                    if (installed < 0) {
                        root = state.conflictLevels ?: emptyIntArray()
                    } else if (installed > 0) {
                        root = state.runToFixpoint(allFactors = false, cancellation = cancellation)
                    }
                }
                root
            }
        } else {
            check(
                state.rootFixpointStarted && !state.runCancelled &&
                    (rootConflict != null || !state.rootFixpointPending),
            )
            rootConflict
        }
        if (conflict != null) {
            bakedUnsat = if (!state.seeded && state.conflictLevels == null && state.bakedRootUnsat != null) {
                state.bakedRootUnsat
            } else {
                PropagationResult.Unsat(
                    state.extractConflictBools(conflict),
                    state.extractConflictInts(conflict),
                    conflict,
                    state.extractConflictFactors(),
                )
            }
        }
        rootWork = state.work
        rootPropagationNanos = state.propagationNanos
        // Undo logging starts before the first push, so the level-0 mark rewinds every search mutation back to
        // this post-bake baseline.
        state.undoLogging = true
        levelPush(preparedMark ?: state.mark())
    }

    internal companion object {
        // Point pins belong to a disposable verification root over a shareable projection, never a search root.
        fun forPointCheck(
            projection: PropagationProblem, point: Assumptions, cancellation: ExecutionControl,
            onPropagationWork: ((() -> Long) -> Unit)? = null,
        ): PropagationSession = PropagationSession(
            projection.problem, cancellation,
            if (onPropagationWork == null) PROPAGATION_CANCEL_FLOOR else 0, true, false, projection,
            initialAssumptions = point, pointCheckRoot = true, onPropagationWork = onPropagationWork,
        )

        fun preparation(
            state: PropagationState,
            cancellation: ExecutionControl,
            conflict: IntArray?,
        ): Iterator<PropagationSession?> = sequence<PropagationSession?> {
            val buffers = prepared(PropagationSessionBuffers.preparation(state.problem))
            val mark = resumeArithmetic(state.prepareMark())
            yield(PropagationSession(
                state.problem, cancellation, state.cancelFloor, state.nativeSat, state.pbLearning,
                state.projection, state, conflict, buffers, mark,
            ))
        }.iterator()

        fun prepared(state: PropagationState, cancellation: ExecutionControl, conflict: IntArray?): PropagationSession =
            PropagationSession(
                state.problem, cancellation, state.cancelFloor, state.nativeSat, state.pbLearning,
                state.projection, state, conflict,
            )
    }

    internal fun prepareSeed(assumptions: Assumptions): Iterator<PropagationResult?> = sequence {
        bakedUnsat?.let {
            yield(it)
            return@sequence
        }
        check(trail.size == 0 && levelTop == 1)
        seededRestrictions = assumptions.deductions
        for (i in assumptions.boolKeys.indices) {
            for (result in preparePin(true, assumptions.boolKeys[i], if (assumptions.boolValues[i]) 1L else 0L)) {
                if (result is PropagationResult.Unsat) {
                    yield(result.copy(conflictLevels = IntArray(i + 1) { it + 1 }))
                    return@sequence
                }
                yield(null)
            }
        }
        for (i in assumptions.intKeys.indices) {
            for (result in preparePin(false, assumptions.intKeys[i], assumptions.intValues[i])) {
                if (result is PropagationResult.Unsat) {
                    yield(result.copy(conflictLevels = IntArray(assumptions.numBools + i + 1) { it + 1 }))
                    return@sequence
                }
                yield(null)
            }
        }
        for (result in seedRestrictions(assumptions.deductions)) {
            if (result is PropagationResult.Unsat) {
                yield(result)
                return@sequence
            }
            yield(null)
        }
        yield(PropagationResult.Implied.EMPTY)
    }.iterator()

    private fun preparePin(boolean: Boolean, v: Int, value: Long): Sequence<PropagationResult?> = sequence {
        val alreadyPinned = if (boolean) {
            decisionBoolPin(v) == if (value != 0L) 1 else 0
        } else {
            intPinnedSet[v] && intPinnedVal[v] == value
        }
        if (alreadyPinned) {
            yield(null)
            return@sequence
        }
        val pinned = if (boolean) state.pinBoolAsDecision(v, value != 0L) else state.setIntAsDecision(v, value)
        if (!pinned) {
            yield(revertAndUnsat(state.conflictLevels ?: emptyIntArray()))
            return@sequence
        }
        val conflict = settleSeeds(includeLearned = false)
        if (conflict != null) {
            yield(revertAndUnsat(conflict))
            return@sequence
        }
        if (boolean) {
            setDecisionBoolPin(v, if (value != 0L) 1 else 0)
            trail.add(encBool(v))
        } else {
            intPinnedSet[v] = true
            intPinnedVal[v] = value
            intPinnedLevel[v] = trail.size + 1
            trail.add(encInt(v))
        }
        levelPush(resumeArithmetic(state.prepareMark()))
        yield(null)
    }

    // Runs the seeded fixpoint a batch per step and returns the levels in conflict, or null once it settles.
    private suspend inline fun SequenceScope<PropagationResult?>.settleSeeds(includeLearned: Boolean): IntArray? {
        val queue = state.beginSeedFixpoint(includeLearned)
        while (queue.hasNext()) {
            queue.next()
            yield(null)
        }
        do {
            state.advanceRootFixpoint(cancellation)?.let { return it }
            if (state.rootFixpointPending) yield(null)
        } while (state.rootFixpointPending)
        return null
    }

    internal val pendingClauseAttachments: Int get() = state.learned.pendingAttach.size

    internal fun abandonRestartClauseFixpoint() {
        state.deferUnfiredAttachments()
        state.undoTo(levelLast())
        state.runCancelled = false
    }

    internal fun prepareRestartClauseFixpoint(): Iterator<PropagationResult?> = sequence<PropagationResult?> {
        val base = state.undoTop
        val conflict = settleSeeds(includeLearned = true)
        if (conflict != null) {
            state.deferUnfiredAttachments()
            yield(revertAndUnsat(conflict))
            return@sequence
        }
        val mark = resumeArithmetic(state.prepareMark())
        levelStates[levelTop - 1] = mark
        yield(impliedSince(base))
    }.iterator()

    /** Current decision level — number of pins on the trail. 0 = no decisions (post-bake). */
    val decisionLevel: Int get() = trail.size

    /**
     * True when bake-time propagation proved the problem Unsat. The bake stops at the first conflict, so the
     * post-bake domains are then partial and must not be trusted.
     */
    val isUnsatAtRoot: Boolean get() = bakedUnsat != null

    /** Cumulative count of factor-forced assignments in this session; monotonic. */
    val propagationCount: Long get() = retainedState?.propagations ?: retiredPropagationCount

    /** Current bool value: pinned by decision OR forced by propagation. `null` = free. */
    fun boolValue(v: Int): Boolean? = state.boolValues[v]

    internal inline fun forEachAssignedBool(action: (Int, Boolean) -> Unit) {
        explanationState.assignments.forEachAssigned(action)
    }

    /** Current int domain after propagation. Always non-empty unless the session is Unsat. */
    fun intDomain(v: Int): IntDomain = state.intDomains[v]

    private var leafColumns: LeafColumns? = null

    // Null decides every column again.
    internal fun completeAtLeaves(columns: LeafColumns?) {
        leafColumns = columns
    }

    internal fun needsBoolDecision(v: Int): Boolean = state.boolValues[v] == null && leafColumns?.bool(v) != true

    internal fun needsIntDecision(v: Int): Boolean = !state.intDomains[v].isFixed && leafColumns?.int(v) != true

    internal val explanationState: PropagationState get() = state

    /**
     * Variables fixed at the root, however deep the search stands: bools assigned at decision level 0 and ints down
     * to one value with no deeper decision behind their domain. Visits every variable.
     */
    fun rootFixedVariableCount(): Int {
        var fixed = 0
        val reasons = state.booleanReasons
        val pins = state.assignments
        for (v in 0 until problem.numBoolVars) if (pins.assignedAt(v) && reasons.levelAt(v) <= 0) fixed++
        for (v in 0 until problem.numIntVars) {
            val d = state.intDomains[v]
            if (d.min == d.max && state.intLevel[v] <= 0) fixed++
        }
        return fixed
    }

    /** Variables fixed right now: bools with a value and ints down to one. Visits every variable. */
    fun fixedVariableCount(): Int {
        var fixed = 0
        for (v in 0 until problem.numBoolVars) if (state.boolValues[v] != null) fixed++
        for (v in 0 until problem.numIntVars) {
            val d = state.intDomains[v]
            if (d.min == d.max) fixed++
        }
        return fixed
    }

    /** Domain integer column [v] was seeded with, before any decision on this trail. */
    fun rootIntDomain(v: Int): IntDomain = state.rootDomains[v]

    /** Install (once, at the root) the incremental objective bool lower bound over [weights]; returns
     *  true while it is live. See [PropagationState.installObjectiveBoolBound]. */
    fun installObjectiveBoolBound(weights: LongArray): Boolean = state.installObjectiveBoolBound(weights)

    /** O(1) incremental bool part of the trivial objective lower bound; valid only once
     *  [installObjectiveBoolBound] has returned true. */
    fun objectiveBoolLowerBound(): Long = state.objectiveBoolLowerBound()

    /**
     * Seed with an initial assumption set: reset to level 0, then push bools, ints and domain restrictions, each
     * at its own decision level. Returns the cumulative implied set beyond the seed pins, or Unsat; a refutation
     * keeps its complete applied prefix, since propagated levels alone can omit contributing assumptions.
     * Cancellation stops before the next pin and sets [fixpointCancelled]; the applied prefix then cannot
     * certify the full assumption set.
     */
    fun seed(assumptions: Assumptions): PropagationResult = seed(assumptions, reportImplied = true)

    private fun seed(assumptions: Assumptions, reportImplied: Boolean): PropagationResult {
        bakedUnsat?.let { return it }
        if (state.selectedRetirements.hasRequests) {
            state.work += 8L
            state.selectedRetirements.resetScope()
        }
        if (state.bindingLearnedFloor >= 0) state.bindingStale = true
        state.undoTo(requireNotNull(levelStates[0]))
        if (levelTop > 1) levelTruncateAfterRoot()
        clearPins()
        expireIntegerRowBelow(0)
        seededRestrictions = assumptions.deductions

        // Iterating the primitive arrays directly (vs. forEachBool / forEachInt) lets the first
        // Unsat `return` without a captured flag.
        val bk = assumptions.boolKeys
        val bv = assumptions.boolValues
        for (i in bk.indices) {
            if (state.runCancelled || cancellation()) {
                state.runCancelled = true
                return seedImplied(reportImplied)
            }
            val r = pushBool(bk[i], bv[i], reportImplied = reportImplied)
            if (r is PropagationResult.Unsat) return r.copy(conflictLevels = IntArray(i + 1) { it + 1 })
        }
        val ik = assumptions.intKeys
        val iv = assumptions.intValues
        for (i in ik.indices) {
            if (state.runCancelled || cancellation()) {
                state.runCancelled = true
                return seedImplied(reportImplied)
            }
            val r = pushInt(ik[i], iv[i])
            if (r is PropagationResult.Unsat) {
                return r.copy(conflictLevels = IntArray(bk.size + i + 1) { it + 1 })
            }
        }
        for (result in seedRestrictions(assumptions.deductions)) {
            if (result is PropagationResult.Unsat) return result
        }
        return seedImplied(reportImplied)
    }

    private fun seedRestrictions(restrictions: DeducedRestrictions): Sequence<PropagationResult> = sequence {
        for (i in restrictions.intMinKeys.indices) {
            if (seedCancelled()) return@sequence
            yield(pinIntAtLeast(restrictions.intMinKeys[i], restrictions.intMinValues[i]))
        }
        for (i in restrictions.intMaxKeys.indices) {
            if (seedCancelled()) return@sequence
            yield(pinIntAtMost(restrictions.intMaxKeys[i], restrictions.intMaxValues[i]))
        }
        for (i in restrictions.intHoleVarIds.indices) {
            if (seedCancelled()) return@sequence
            val variable = restrictions.intHoleVarIds[i]
            yield(pushRestriction(variable) { state.excludeIntValue(variable, restrictions.intHoleValues[i]) })
        }
        for (i in restrictions.intSetKeys.indices) {
            if (seedCancelled()) return@sequence
            val variable = restrictions.intSetKeys[i]
            yield(pushRestriction(variable) {
                state.restrictIntToSurvivors(variable, restrictions.intSetSurvivorsAt(i))
            })
        }
    }

    private fun seedCancelled(): Boolean {
        if (state.runCancelled) return true
        if (!cancellation()) return false
        state.runCancelled = true
        return true
    }

    private fun pushRestriction(variable: Int, apply: () -> Boolean): PropagationResult {
        val base = state.undoTop
        val applied = applyDecision {
            state.levelToDecisionVar.add(encInt(variable))
            state.currentLevel = state.levelToDecisionVar.size
            state.currentFactor = -1
            apply()
        }
        if (applied == false) return revertAndUnsat(state.conflictLevels ?: emptyIntArray())
        val conflict = if (applied == null) null else {
            state.runToFixpoint(allFactors = false, cancellation = cancellation)
        }
        if (conflict != null) return revertAndUnsat(conflict)
        trail.add(encInt(variable))
        levelPush(state.mark())
        return impliedSince(base)
    }

    /**
     * Re-seed to [desired] by diffing against the live pin trail: the longest bottom prefix that agrees with
     * [desired] keeps its propagation and only the divergent suffix is popped and re-pushed, so the work scales
     * with the changed pins. The outcome equals [seed] with the same [desired]. Returns the cumulative implied set
     * beyond the pins, or the first [PropagationResult.Unsat] a push hits. An interrupted push retracts to the
     * completed prefix and sets [fixpointCancelled]; a later call retries under its current cancellation token.
     */
    fun reseedFrom(desired: Assumptions): PropagationResult = reseedFrom(desired, null)

    internal fun reseedFrom(
        desired: Assumptions,
        pauseBetweenPins: (() -> Boolean)? = null,
        reportImplied: Boolean = true,
    ): PropagationResult {
        bakedUnsat?.let { return it }
        if (interruptedReseed) {
            state.runCancelled = false
            interruptedReseed = false
        }
        if (!seededRestrictions.isEmpty || !desired.deductions.isEmpty) {
            return seed(desired, reportImplied).also { if (state.runCancelled) interruptedReseed = true }
        }
        var keep = 0
        while (keep < trail.size) {
            val e = trail[keep]
            val agrees = if (trailIsBool(e)) {
                desired.boolValueOrNull(e) == (decisionBoolPin(e) == 1)
            } else {
                val iv = e - problem.numBoolVars
                intPinnedSet[iv] && intPinnedLevel[iv] == keep + 1 && desired.intValueOrNull(iv) == intPinnedVal[iv]
            }
            if (!agrees) break
            keep++
        }
        popToLevel(keep)

        // Push every desired pin the kept prefix does not already stand — a var still pinned here is one
        // that survived the diff at its agreed value, so skipping it keeps its level intact.
        val bk = desired.boolKeys
        val bv = desired.boolValues
        for (i in bk.indices) {
            if (decisionBoolPin(bk[i]) != -1) continue
            if (stopReseeding(pauseBetweenPins)) return PropagationResult.Implied.EMPTY
            val r = pushBool(bk[i], bv[i], reportImplied = reportImplied)
            if (r is PropagationResult.Unsat) return r
            if (state.runCancelled) return retractInterruptedSeed()
        }
        val ik = desired.intKeys
        val iv = desired.intValues
        for (i in ik.indices) {
            if (intPinnedSet[ik[i]]) continue
            if (stopReseeding(pauseBetweenPins)) return PropagationResult.Implied.EMPTY
            val r = pushInt(ik[i], iv[i])
            if (r is PropagationResult.Unsat) return r
            if (state.runCancelled) return retractInterruptedSeed()
        }
        return seedImplied(reportImplied)
    }

    private fun seedImplied(reportImplied: Boolean): PropagationResult.Implied =
        if (reportImplied) computeImplied() else PropagationResult.Implied.EMPTY

    internal fun retryInterruptedReseed() {
        if (state.runCancelled) interruptedReseed = true
    }

    private fun stopReseeding(pauseBetweenPins: (() -> Boolean)?): Boolean {
        if (state.runCancelled) return true
        if (!cancellation() && pauseBetweenPins?.invoke() != true) return false
        interruptedReseed = true
        state.runCancelled = true
        return true
    }

    private fun retractInterruptedSeed(): PropagationResult {
        // An equality can stop between its two bounds; only completed pins may survive a reseed diff.
        popLast()
        interruptedReseed = true
        return PropagationResult.Implied.EMPTY
    }

    // Iterates the trail rather than clearing the whole arrays.
    private fun clearPins() {
        for (i in 0 until trail.size) {
            val e = trail[i]
            if (trailIsBool(e)) {
                setDecisionBoolPin(e, -1)
            } else {
                val variable = e - problem.numBoolVars
                intPinnedSet[variable] = false
                intPinnedLevel[variable] = 0
            }
        }
        trail.clear()
    }

    /** Push one bool pin at a fresh decision level. Returns newly-implied facts (diff). */
    fun pinBool(v: Int, value: Boolean): PropagationResult {
        bakedUnsat?.let { return it }
        return pushBool(v, value)
    }

    /** Push one int pin at a fresh decision level. */
    fun pinInt(v: Int, value: Long): PropagationResult {
        bakedUnsat?.let { return it }
        return pushInt(v, value)
    }

    internal fun probeBool(v: Int, value: Boolean): PropagationResult? =
        probeFixpoint { pushBool(v, value, reportImplied = false) }

    internal fun probeInt(v: Int, value: Long): PropagationResult? =
        probeFixpoint { pushInt(v, value, integerProbe = true) }

    internal fun probeRootLiteral(literal: Int): PropagationResult? {
        check(canSimplifyRoot)
        val variable = Lit.variable(literal)
        val positive = Lit.isPositive(literal)
        if (variable < problem.numBoolVars) return probeBool(variable, positive)
        val atom = variable - problem.numBoolVars
        val intVar = state.atoms.intVar[atom]
        val threshold = state.atoms.threshold[atom]
        val kind = state.atoms.kind[atom]
        val atMost = when (kind) {
            AtomKind.GE -> !positive
            AtomKind.LE -> positive
            AtomKind.EQ -> return null
        }
        val bound = when {
            positive -> threshold
            kind == AtomKind.GE -> if (threshold == Long.MIN_VALUE) return null else threshold - 1L
            else -> if (threshold == Long.MAX_VALUE) return null else threshold + 1L
        }
        return probeRootBound(intVar, bound, atMost)
    }

    internal fun probeRootBound(variable: Int, bound: Long, atMost: Boolean): PropagationResult? {
        check(canSimplifyRoot)
        return probeFixpoint { pushIntBound(variable, bound, atMost, reportImplied = false) }
    }

    // Polls the deadline from the first fire: a probe over a wide domain is the runaway `PROPAGATION_CANCEL_FLOOR`
    // would hide. A cut fixpoint reverts to the previous complete fixpoint and yields null, so
    // `fixpointCancelled` stays clear and a paused arm can resume on the session.
    private inline fun probeFixpoint(push: () -> PropagationResult): PropagationResult? {
        bakedUnsat?.let { return it }
        if (state.runCancelled) return null
        val floor = state.cancelFloor
        state.cancelFloor = 0
        val r = try {
            push()
        } finally {
            state.cancelFloor = floor
        }
        if (!state.runCancelled) return r
        state.runCancelled = false
        probeCancelled = true
        // A cut fixpoint reports no conflict, so the probe's pin is standing on a partial state; an Unsat
        // one already reverted itself.
        if (r !is PropagationResult.Unsat) popLast()
        return null
    }

    /** Decide `v ≤ hi` at a fresh decision level; the complementary branch is [pinIntAtLeast]. */
    fun pinIntAtMost(v: Int, hi: Long): PropagationResult = pushIntBound(v, hi, atMost = true)

    /** Decide `v ≥ lo` at a fresh decision level. See [pinIntAtMost]. */
    fun pinIntAtLeast(v: Int, lo: Long): PropagationResult = pushIntBound(v, lo, atMost = false)

    internal fun pinIntHole(v: Int, excluded: Long): PropagationResult {
        bakedUnsat?.let { return it }
        return pushRestriction(v) { state.excludeIntValue(v, excluded) }
    }

    internal fun pinIntSurvivors(v: Int, survivors: LongArray): PropagationResult {
        bakedUnsat?.let { return it }
        return pushRestriction(v) { state.restrictIntToSurvivors(v, survivors) }
    }

    private fun pushIntBound(v: Int, bound: Long, atMost: Boolean, reportImplied: Boolean = true): PropagationResult {
        bakedUnsat?.let { return it }
        val base = state.undoTop
        val pinned = applyDecision {
            if (atMost) state.setIntMaxAsDecision(v, bound) else state.setIntMinAsDecision(v, bound)
        }
        if (pinned == false) return revertAndUnsat(state.conflictLevels ?: emptyIntArray())
        val conflict = if (pinned == null) null else {
            state.runToFixpoint(allFactors = false, cancellation = cancellation)
        }
        if (conflict != null) return revertAndUnsat(conflict)
        trail.add(encInt(v))
        levelPush(state.mark())
        return if (reportImplied) impliedSince(base) else PropagationResult.Implied.EMPTY
    }

    /**
     * Register a learned [clause] for the rest of the session and propagate it immediately. Opens no trail level.
     * Returns the result of asserting it: [PropagationResult.Unsat] when that cascades into another conflict.
     */
    fun addLearnedClause(clause: Clause, lbd: Int, permanent: Boolean = false): PropagationResult {
        if (permanent) recordScopedAssertion()
        return registerAndPropagate(base = state.undoTop) { state.addLearnedClause(clause, lbd, permanent) }
    }

    // The clause derives from one imported from `origin`, which keeps the credit.
    internal fun addLearnedClause(clause: Clause, lbd: Int, origin: Int): PropagationResult =
        registerAndPropagate(base = state.undoTop) { state.addLearnedClause(clause, lbd, permanent = false, origin) }

    /**
     * Register a learned pseudo-Boolean constraint `Σ weightsᵢ·literalsᵢ ≥ degree` and propagate it immediately,
     * as [addLearnedClause] does for a clause.
     */
    fun addLearnedPb(
        weights: LongArray,
        literals: IntArray,
        degree: Long,
        lbd: Int,
        permanent: Boolean = false,
    ): PropagationResult {
        if (permanent) recordScopedAssertion()
        return registerAndPropagate(base = state.undoTop) {
            state.addLearnedPb(weights, literals, degree, lbd, permanent)
        }
    }

    internal fun addLearnedPb(
        weights: Array<com.eignex.util.numbers.BigInt>,
        literals: IntArray,
        degree: com.eignex.util.numbers.BigInt,
        lbd: Int,
        permanent: Boolean = false,
    ): PropagationResult {
        if (permanent) recordScopedAssertion()
        return registerAndPropagate(base = state.undoTop) {
            state.addLearnedPb(weights, literals, degree, lbd, permanent)
        }
    }

    // Registers whichever form the analysis learned and propagates it.
    internal fun addLearned(learned: ConflictAnalyzer.AnalysisResult.LearnedConstraint): PropagationResult =
        when (learned) {
            is ConflictAnalyzer.AnalysisResult.Learned -> addLearnedClause(Clause(learned.literals), learned.lbd)
            is ConflictAnalyzer.AnalysisResult.LearnedPb -> learned.compactWeights
                ?.let { addLearnedPb(it, learned.literals, learned.compactDegree, learned.lbd) }
                ?: addLearnedPb(learned.weights, learned.literals, learned.degree, learned.lbd)
            is ConflictAnalyzer.AnalysisResult.LearnedIntegerRow -> addLearnedIntegerRow(learned)
        }

    internal fun configureArithmeticLearning(workLimit: Long, allocationBytes: Long) {
        state.arithmeticLearningLimits = ArithmeticLearningLimits(workLimit, allocationBytes)
    }

    internal fun configureIntegerRowAdmission(enabled: Boolean, reuse: Boolean = true) {
        state.integerRowAdmission = enabled
        state.integerRowReuse = reuse
    }

    internal fun configureFirstIntegerRowSubtree(enabled: Boolean) {
        scopeNextIntegerRow = enabled
    }

    /** Enable exact mandatory integer-row learning for subsequent finite conflicts. */
    fun enableIntegerRowLearning() {
        check(!state.incremental)
        state.integerRowLearning = true
        state.integerLearningTrailAtLevel = { level ->
            if (level in 0 until levelTop) levelStates[level]?.undoSize else null
        }
    }

    internal fun addLearnedIntegerRow(
        row: IntegerConflictRow,
        lbd: Int,
        captureAttachment: Boolean = false,
    ): PropagationResult =
        registerAndPropagate(base = state.undoTop, attachmentStage = if (captureAttachment) "row" else null) {
            val before = state.work
            try {
                val factor = state.addLearnedIntegerRow(row, lbd)
                if (scopeNextIntegerRow) {
                    scopeNextIntegerRow = false
                    if (decisionLevel > 0) {
                        state.subtreeIntegerRowIndex = factor - state.baseFactorCount
                        integerRowPublicationLevel = decisionLevel
                    }
                }
                factor
            } finally {
                state.integerRowAttachmentWork += state.work - before
            }
        }

    internal fun addLearnedIntegerRow(learned: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow): PropagationResult {
        val publicationBase = state.undoTop
        val capture = state.arithmeticLearningTrace?.beginIntegerAttachment(state, decisionLevel) == true
        if (state.integerRowAdmission) {
            val result = addLearnedIntegerRow(learned.row, learned.lbd, capture)
            if (result is PropagationResult.Unsat || fixpointCancelled) return result
        } else {
            state.integerRowAdmissionsDeclined++
            state.arithmeticLearningTrace?.record("integer.decline.admission-disabled")
        }
        val fallback = learned.fallbackClause
        return registerAndPropagate(base = publicationBase, attachmentStage = if (capture) "clause" else null) {
            state.addLearnedClause(Clause(fallback.literals), fallback.lbd)
        }
    }

    internal fun learnedConstraintSatisfied(learned: ConflictAnalyzer.AnalysisResult.LearnedConstraint): Boolean =
        when (learned) {
            is ConflictAnalyzer.AnalysisResult.Learned -> learned.literals.any { litTruth(it) == true }
            is ConflictAnalyzer.AnalysisResult.LearnedPb -> {
                var trueWeight = BIG_ZERO
                for (index in learned.literals.indices) {
                    if (litTruth(learned.literals[index]) == true) trueWeight += learned.weights[index]
                }
                trueWeight >= learned.degree
            }
            is ConflictAnalyzer.AnalysisResult.LearnedIntegerRow -> try {
                (learned.row.guard != Lit.NONE && state.litTruth(learned.row.guard) == false) ||
                    learned.row.maximum(state) <= learned.row.bound
            } catch (_: CheckedLongOverflowException) {
                false
            } catch (_: FinitePropagationInterrupted) {
                state.runCancelled = true
                false
            }
        }

    private inline fun registerAndPropagate(
        base: Int,
        attachmentStage: String? = null,
        register: () -> Int,
    ): PropagationResult {
        bakedUnsat?.let { return it }
        state.finiteWork.cancellation = cancellation
        val newFid = try {
            register()
        } catch (_: FinitePropagationInterrupted) {
            state.runCancelled = true
            return PropagationResult.Implied.EMPTY
        }
        val propagationBase = if (attachmentStage != null) state.undoTop else 0
        val conflict = state.runToFixpoint(allFactors = false, initialFactor = newFid, cancellation = cancellation)
        if (attachmentStage != null) {
            state.arithmeticLearningTrace?.attachmentStage(
                state, propagationBase, newFid, conflict != null, attachmentStage,
            )
        }
        if (conflict != null) return revertAndUnsat(conflict)
        // The asserted facts are implied by the decisions up to this level, so they join its baseline. Otherwise
        // the next failed pin's revert rewinds them while the constraint stays registered, and search can
        // re-derive the same conflict forever.
        if (state.runCancelled) return PropagationResult.Implied.EMPTY
        levelStates[levelTop - 1] = state.mark()
        return impliedSince(base)
    }

    /**
     * Assert a permanent objective bound `[v <= bound]` ([atMost]) or `[v >= bound]` as a propagating unit clause,
     * so the defining constraint propagates it back into the decision variables, whatever its structure. Returns
     * [PropagationResult.Unsat] when the bound is infeasible at the root.
     */
    fun assertObjectiveBound(v: Int, bound: Long, atMost: Boolean): PropagationResult {
        val atom = if (atMost) state.atomVarLe(v, bound) else state.atomVarGe(v, bound)
        return addLearnedClause(Clause(intArrayOf(Lit.make(atom, true))), lbd = 1, permanent = true)
    }

    private var objectiveCutoff: ObjectiveCutoffPropagator? = null
    private var objectiveCutoffFactor = -1

    // Registered before search, ahead of every learned object, and bound only by [tightenObjectiveCutoff]. Every
    // nonzero term must name a variable of this problem: a row over part of the objective would cut off improvements.
    // The native lane, whose models have no integer variables, holds it in its engine beside the clauses.
    internal fun holdObjectiveCutoff(boolWeights: LongArray, intCoefficients: LongArray) {
        val native = state.nativeEngine
        check(objectiveCutoff == null && native?.objectiveCutoff == null && decisionLevel == 0)
        val bools = boolWeights.indices.filter { boolWeights[it] != 0L }
        val ints = intCoefficients.indices.filter { intCoefficients[it] != 0L }
        require(bools.all { it < problem.numBoolVars } && ints.all { it < problem.numIntVars }) {
            "an objective cutoff row must cover every objective term"
        }
        if (native != null) {
            val terms = CutoffBoolTerms(bools.toIntArray(), LongArray(bools.size) { boolWeights[bools[it]] })
            native.objectiveCutoff = NativeObjectiveCutoff(state, terms, boolWeights)
            return
        }
        val row = ObjectiveCutoffPropagator(
            bools.toIntArray(), LongArray(bools.size) { boolWeights[bools[it]] },
            ints.toIntArray(), LongArray(ints.size) { intCoefficients[ints[it]] },
        )
        objectiveCutoffFactor = state.addObjectiveCutoff(row)
        objectiveCutoff = row
    }

    /**
     * Tighten the held objective cutoff to `activity ≤ bound` at the search root, which assumptions may place above
     * level 0, and propagate it there; a bound no tighter than the one in force keeps that bound and propagates the row
     * again, so every root the search re-establishes holds the row's fixpoint. The deductions join the current level's
     * baseline. Returns [PropagationResult.Unsat] when the bound empties that level, and null when cancellation cut
     * the fixpoint: the level then returns to its state before the call with [fixpointCancelled] clear, and the row
     * keeps the bound, which stays sound, until a later call propagates it.
     */
    internal fun tightenObjectiveCutoff(bound: BigInt): PropagationResult? {
        val native = state.nativeEngine?.objectiveCutoff
        val row = objectiveCutoff
        check(row != null || native != null) { "no objective cutoff is held" }
        bakedUnsat?.let { return it }
        val first = row != null && row.bound == null
        if (row?.tighten(bound) ?: checkNotNull(native).tighten(bound)) recordScopedAssertion()
        state.finiteWork.cancellation = cancellation
        val base = state.undoTop
        val before = state.mark()
        if (first) state.subscribeObjectiveCutoff(checkNotNull(row), objectiveCutoffFactor)
        val conflict = state.runToFixpoint(allFactors = false, initialFactor = objectiveCutoffFactor,
            cancellation = cancellation)
        if (conflict != null) return revertAndUnsat(conflict)
        if (state.runCancelled) {
            state.deferUnfiredAttachments()
            state.undoTo(before)
            state.runCancelled = false
            return null
        }
        levelStates[levelTop - 1] = state.mark()
        // After the row's run at a binding's conditioned root, so the terms that run fixed fold too.
        if (bindingInForce) row?.bindResidual(state)
        return impliedSince(base)
    }

    /**
     * Apply a reduction inferred at the current decision level, such as LP reduced-cost fixing. It opens no level:
     * it folds into the current level's baseline, so popping that level undoes it. Recorded without antecedents,
     * so conflict analysis treats it as a leaf; any learned nogood stays valid because the conflict is a real
     * infeasibility under the path bounds plus this tightening.
     */
    fun implyIntAtMost(v: Int, hi: Long): PropagationResult = implyAtCurrentLevel { state.tightenIntMax(v, hi) }

    /** Lower-bound reduced-cost reduction at the current level. See [implyIntAtMost]. */
    fun implyIntAtLeast(v: Int, lo: Long): PropagationResult = implyAtCurrentLevel { state.tightenIntMin(v, lo) }

    /** Boolean reduced-cost fixing at the current level. See [implyIntAtMost]. */
    fun implyBool(v: Int, value: Boolean): PropagationResult = implyAtCurrentLevel { state.pinBool(v, value) }

    /**
     * Like [implyIntAtLeast], but records [reason], currently-false literals implying the bound, as its
     * antecedent so conflict analysis resolves through the tightening instead of treating it as a leaf.
     */
    fun implyIntAtLeastWithReason(v: Int, lo: Long, reason: IntArray): PropagationResult =
        implyAtCurrentLevel { state.tightenIntMin(v, lo, reason) }

    /** Upper-bound counterpart of [implyIntAtLeastWithReason]. */
    fun implyIntAtMostWithReason(v: Int, hi: Long, reason: IntArray): PropagationResult =
        implyAtCurrentLevel { state.tightenIntMax(v, hi, reason) }

    // Like the eager reason variants, but the reason stays a [PremiseList] payload until analysis reads it.
    internal fun implyIntAtMostWithPremises(v: Int, hi: Long, premises: IntArray): PropagationResult =
        implyAtCurrentLevel { state.tightenIntMax(v, hi, state.premiseReason(premises)) }

    internal fun implyIntAtLeastWithPremises(v: Int, lo: Long, premises: IntArray): PropagationResult =
        implyAtCurrentLevel { state.tightenIntMin(v, lo, state.premiseReason(premises)) }

    internal fun implyBoolWithPremises(v: Int, value: Boolean, premises: IntArray): PropagationResult =
        implyAtCurrentLevel { state.pinBool(v, value, state.premiseReason(premises)) }

    internal fun premiseLiterals(premises: IntArray): IntArray = state.premiseLiterals(premises)

    private fun implyAtCurrentLevel(apply: () -> Boolean): PropagationResult {
        if (decisionLevel == 0) recordScopedAssertion()
        bakedUnsat?.let { return it }
        val base = state.undoTop
        state.currentFactor = -1
        state.currentLevel = decisionLevel
        if (!apply()) {
            return revertAndUnsat(state.conflictLevels ?: emptyIntArray())
        }
        val conflict = state.runToFixpoint(allFactors = false, cancellation = cancellation)
        if (conflict != null) return revertAndUnsat(conflict)
        // Fold into the current level's baseline so a later same-level revert keeps it, and so
        // popLast of this level — and only this level — discards it. Mirrors addLearnedClause.
        if (state.runCancelled) return PropagationResult.Implied.EMPTY
        levelStates[levelTop - 1] = state.mark()
        return impliedSince(base)
    }

    internal fun propagatePendingUnits(): PropagationResult {
        bakedUnsat?.let { return it }
        val pending = state.nativeEngine?.hasPendingUnits ?: state.learned.unitsPending
        if (!pending) return PropagationResult.Implied.EMPTY
        val base = state.undoTop
        state.currentFactor = -1
        state.currentLevel = decisionLevel
        val conflict = state.runToFixpoint(allFactors = false, cancellation = cancellation)
        if (conflict != null) return revertAndUnsat(conflict)
        if (state.runCancelled) return PropagationResult.Implied.EMPTY
        levelStates[levelTop - 1] = state.mark()
        return impliedSince(base)
    }

    /** Request a bounded learned-store compaction, preserving permanent, live and historical reasons.
     * Cancelled or unfunded preparation leaves the generation intact. */
    fun forgetLearnedClauses(keep: (learnedIndex: Int, lbd: Int) -> Boolean) {
        compactLearnedClauses(65_536L, 1_048_576L, { false }, keep = keep)
    }

    internal fun compactLearnedClauses(
        maxWork: Long,
        maxScratchBytes: Long,
        cancelled: () -> Boolean,
        polling: StopPolling? = null,
        keep: (learnedIndex: Int, lbd: Int) -> Boolean,
    ): Boolean {
        val before = learnedClauseCount
        val published = state.forgetLearnedClauses(maxWork, maxScratchBytes,
            cancelled = cleanupCancellation(cancelled, polling), keep = keep)
        if (learnedClauseCount != before) learnedClauseRevision++
        return published
    }

    // A general store whose retired slots outnumber its live rows, at a quiescent session root. Compaction there frees
    // at least half the slots, so funding it whole costs work in proportion to the slots it frees plus one pass over
    // the model's watch lists and reasons, and that pass recurs only after as many retirements as there are live rows.
    internal val learnedCompactionDue: Boolean
        get() {
            val state = retainedState ?: return false
            if (state.nativeEngine != null || state.incremental) return false
            val live = state.learned.activeCount
            return state.learned.size - live > live && decisionLevel == 0 && !fixpointCancelled &&
                !inprocessingRootPending && !state.rootFixpointPending && state.pendingFiniteMutation == null &&
                !state.factorQueue.pending && state.dirtyBools.isEmpty() && state.dirtyInts.isEmpty() &&
                state.atoms.dirtyFactors.isEmpty()
        }

    internal val activeLearnedClauseCount: Int
        get() = retainedState?.let { it.nativeEngine?.activeCount ?: it.learned.activeCount } ?: 0

    internal val learnedNativePbRowCount: Int
        get() = retainedState?.nativeEngine?.pbRows?.count ?: 0

    // The rows a cap counts: native counts every active clause, the general store only rows that may retire.
    internal val reducibleLearnedClauseCount: Int
        get() = retainedState?.let { state ->
            state.nativeEngine?.activeCount ?: state.learned.let {
                it.activeCount - it.permanentClauseCount - it.permanentArithmeticCount
            }
        } ?: 0

    internal fun pbRowsOverCap(cap: Int): Boolean {
        val s = retainedState ?: return false
        return s.nativeEngine?.pbOverCap(cap) == true || s.generalPbRows?.overCap(cap) == true
    }

    internal fun reducePbRows(
        cap: Int,
        tiered: Boolean,
        glueThreshold: Int,
        midThreshold: Int,
        retiredPerMille: Int = 0,
    ): Int {
        if (retainedState == null || fixpointCancelled || inprocessingRootPending) return 0
        val retired = state.nativeEngine?.reducePb(cap, tiered, glueThreshold, midThreshold, retiredPerMille)
            ?: state.generalPbRows?.reduce(cap, tiered, glueThreshold, midThreshold) ?: 0
        if (retired > 0) learnedClauseRevision++
        return retired
    }

    internal fun reduceNativePb(
        cap: Int,
        tiered: Boolean,
        glueThreshold: Int,
        midThreshold: Int,
        retiredPerMille: Int = 0,
    ): Int = reducePbRows(cap, tiered, glueThreshold, midThreshold, retiredPerMille)

    internal val learnedRetirementGeneration: Long
        get() = retainedState?.selectedRetirements?.generation ?: -1L

    internal val hasLearnedRetirementContinuation: Boolean
        get() = retainedState?.selectedRetirements?.hasContinuation == true

    internal fun queueLearnedRetirement(
        index: Int,
        expectedGeneration: Long,
        maxWork: Long,
        maxScratchBytes: Long,
        maxRetainedBytes: Long,
        cancelled: () -> Boolean,
    ): LearnedRetirementResult {
        require(maxWork >= 0L && maxScratchBytes >= 0L && maxRetainedBytes >= 0L)
        val owner = retainedState ?: return LearnedRetirementResult(LearnedRetirementStatus.ScopeReleased)
        if (decisionLevel != 0 || fixpointCancelled || isUnsatAtRoot || inprocessingRootPending) {
            return LearnedRetirementResult(LearnedRetirementStatus.Deferred)
        }
        val budget = selectedRetirementBudget(owner, maxWork, maxScratchBytes, cancelled)
        return owner.withLearnedOwnershipBudget(budget) {
            owner.selectedRetirements.capture(index, expectedGeneration, budget, maxRetainedBytes,
                owner::validateSelectedLearnedRetirement, owner::learnedAdmissionKey)
        }
    }

    internal fun authorizeLearnedRetirement(
        handle: LearnedRetirementHandle,
        publicationComplete: Boolean,
        maxWork: Long,
        maxScratchBytes: Long,
        cancelled: () -> Boolean,
    ): LearnedRetirementResult {
        val owner = retainedState ?: return LearnedRetirementResult(LearnedRetirementStatus.ScopeReleased, handle)
        if (!publicationComplete || decisionLevel != 0 || fixpointCancelled || isUnsatAtRoot ||
            inprocessingRootPending
        ) {
            return LearnedRetirementResult(LearnedRetirementStatus.Deferred, handle)
        }
        return owner.selectedRetirements.authorize(handle,
            selectedRetirementBudget(owner, maxWork, maxScratchBytes, cancelled))
    }

    internal fun cancelLearnedRetirement(
        handle: LearnedRetirementHandle,
        maxWork: Long,
        maxScratchBytes: Long,
        cancelled: () -> Boolean,
    ): LearnedRetirementResult {
        val owner = retainedState ?: return LearnedRetirementResult(LearnedRetirementStatus.ScopeReleased, handle)
        return owner.selectedRetirements.cancel(handle,
            selectedRetirementBudget(owner, maxWork, maxScratchBytes, cancelled))
    }

    internal fun acknowledgeLearnedRetirement(
        handle: LearnedRetirementHandle,
        maxWork: Long,
        maxScratchBytes: Long,
        cancelled: () -> Boolean,
    ): LearnedRetirementResult {
        val owner = retainedState ?: return LearnedRetirementResult(LearnedRetirementStatus.ScopeReleased, handle)
        return owner.selectedRetirements.acknowledge(handle,
            selectedRetirementBudget(owner, maxWork, maxScratchBytes, cancelled))
    }

    internal fun advanceLearnedRetirements(
        maxWork: Long,
        maxScratchBytes: Long,
        cancelled: () -> Boolean,
        publicationPending: Boolean,
    ): LearnedRetirementResult {
        val owner = retainedState ?: return LearnedRetirementResult(LearnedRetirementStatus.ScopeReleased)
        if (publicationPending || decisionLevel != 0 || fixpointCancelled || isUnsatAtRoot || inprocessingRootPending) {
            return LearnedRetirementResult(LearnedRetirementStatus.Deferred)
        }
        val result = owner.selectedRetirements.advance(
            selectedRetirementBudget(owner, maxWork, maxScratchBytes, cancelled), owner::retireSelectedLearnedClause)
        if (result.status == LearnedRetirementStatus.Retired) learnedClauseRevision++
        return result
    }

    private fun selectedRetirementBudget(
        owner: PropagationState,
        maxWork: Long,
        maxScratchBytes: Long,
        cancelled: () -> Boolean,
    ): ReclamationPreparation {
        require(maxWork >= 0L && maxScratchBytes >= 0L)
        return ReclamationPreparation(maxWork, maxScratchBytes, cleanupCancellation(cancelled)) { owner.work += it }
    }

    private fun cleanupCancellation(cancelled: () -> Boolean, polling: StopPolling? = null) =
        CleanupCancellation(polling ?: cancellation.stopPolling) {
            cancelRequested || cancelled()
        }

    internal val nativeCapWindowPending: Boolean get() = state.nativeEngine?.capWindowPending == true
    internal val nativeCapTraversalVisits: Long get() = state.nativeEngine?.capTraversalVisits ?: 0L
    internal val nativeCapContinuationCursor: Long get() = state.nativeEngine?.capContinuationCursor ?: 0L
    internal val nativeCapContinuationHeap: Long get() = state.nativeEngine?.capContinuationHeap ?: 0L
    internal val nativeCapContinuationOperation: Long get() = state.nativeEngine?.capContinuationOperation ?: 0L

    internal val learnedCapWindowPending: Boolean
        get() = retainedState?.let { it.nativeEngine?.capWindowPending ?: it.learned.capRanking.hasPending } == true
    internal val learnedCapPasses: Long
        get() = retainedState?.let { it.nativeEngine?.capPasses ?: it.learned.capRanking.passes } ?: 0L

    // Changes whenever a window step of either store moves its cursor, heap or pending operation.
    internal val learnedCapPosition: Triple<Long, Long, Long>?
        get() = retainedState?.let { owner ->
            owner.nativeEngine?.let {
                Triple(it.capContinuationCursor, it.capContinuationHeap, it.capContinuationOperation)
            } ?: owner.learned.capRanking.let {
                Triple(it.continuationCursor, it.continuationHeap, it.continuationOperation)
            }
        }

    /** Admission keys issued so far; each learned row takes the next one, so this counts admissions. */
    internal val learnedAdmissions: Long get() = retainedState?.nextLearnedAdmissionKey ?: 0L

    /** Admission key bound below which every own row was offered to the last glue export. */
    internal val exportedLearnedAdmissions: Long get() = retainedState?.exportedLearnedAdmissions ?: 0L

    internal fun learnedClauseAdmission(learnedIndex: Int): Long =
        state.nativeEngine?.admissionKeyOf(learnedIndex) ?: state.learned.store.admission(learnedIndex)

    /**
     * Run the handle-preserving retired-row cleanup: integer-row cache entries, metadata pages and retired watch
     * postings. It renumbers nothing, so it is valid at any decision level. True when nothing retired remains to clean.
     */
    internal fun sweepRetiredLearned(
        maxWork: Long,
        maxScratchBytes: Long,
        cancelled: () -> Boolean,
        polling: StopPolling? = null,
    ): LearnedSweep {
        val owner = retainedState ?: return LearnedSweep.Done
        if (owner.nativeEngine != null || fixpointCancelled || inprocessingRootPending) return LearnedSweep.Stalled
        val budget = ReclamationPreparation(maxWork, maxScratchBytes, cleanupCancellation(cancelled, polling)) {
            owner.work += it
        }
        return when {
            owner.sweepRetiredLearnedMemory(budget) -> LearnedSweep.Done
            budget.progressed -> LearnedSweep.Advanced
            else -> LearnedSweep.Stalled
        }
    }

    internal fun maintainCapWindow(
        cap: Int,
        maxWork: Long,
        maxScratchBytes: Long,
        cancelled: () -> Boolean,
        canDrop: (Int) -> Boolean = { true },
        nativePolicy: NativeCapConfiguration? = null,
        polling: StopPolling? = null,
        references: LearnedReferenceScope? = null,
        retiredPerMille: Int = 0,
        keep: (Int) -> Boolean,
    ): Int {
        // The general policy protects every row a current or saved reason names, at any level; native protection
        // covers root reasons only.
        if (retainedState == null || (decisionLevel != 0 && state.nativeEngine != null) || fixpointCancelled ||
            isUnsatAtRoot || inprocessingRootPending
        ) return 0
        val polled = cleanupCancellation(cancelled, polling)
        val retired = state.nativeEngine?.maintainCapWindow(cap, maxWork, maxScratchBytes, polled, canDrop, keep,
            nativePolicy, retiredPerMille) ?: state.maintainGeneralCapWindow(cap, maxWork, maxScratchBytes, polled,
            canDrop, keep, references, retiredPerMille)
        if (retired > 0) learnedClauseRevision++
        return retired
    }

    /** Unified truth of a bool or atom literal — null when undetermined. */
    fun litTruth(lit: Int): Boolean? = state.litTruth(lit)

    /**
     * The clause that forced the current pin of Boolean variable [v], as `pinned ∨ antecedents`, or null for a
     * decision or a factor that records no antecedents. Lets a shared analyzer resolve through a CP-implied
     * literal instead of stopping at it.
     */
    fun boolReasonClause(v: Int): IntArray? {
        val antecedents = state.reasonOf(state.booleanReasons.antecedentsAt(v)) ?: return null
        val assigned = state.boolValues[v] ?: return null
        val reason = IntArray(antecedents.size + 1)
        reason[0] = Lit.make(v, assigned)
        antecedents.copyInto(reason, destinationOffset = 1)
        return reason
    }

    internal fun analyzeConflictClause(conflictClause: IntArray): ConflictAnalyzer.AnalysisResult =
        state.conflictAnalyzer.analyzeConflictClause(conflictClause)

    // Whether every literal of a false clause is false at level 0, so the clause refutes the root itself; analysis
    // learns nothing from such a clause.
    internal fun refutesRoot(clause: IntArray): Boolean {
        val bools = problem.numBoolVars
        for (literal in clause) {
            val variable = Lit.variable(literal)
            val level = if (variable < bools) state.booleanReasons.levelAt(variable)
            else state.atomLevelForConflict(state.atomIdOf(variable))
            if (level > 0) return false
        }
        return true
    }

    /** True when this session runs the native-SAT lane; its learned clauses live in the arena store,
     *  not the general database, so clause-database introspection routes differently. */
    val usesNativeSat: Boolean get() = state.nativeEngine != null

    private var sharingAccountingWork = 0L
    internal val ownershipWork: Long get() = work - sharingAccountingWork
    internal fun chargeSharingWork(count: Long) {
        state.work += count
        sharingAccountingWork += count
    }

    internal val sharingIdentity = Any()

    internal var sharedLearningMemory: ((SharingMemoryObservation) -> Unit)? = null
    internal var sharedLearningPosition: (() -> Any)? = null
    internal var retainedSharingMemory: ((SharingMemoryObservation) -> Unit)? = null
    internal var retainedSharingSize: (() -> Long)? = null
    internal var retainedInprocessingMemory: ((SharingMemoryObservation) -> Unit)? = null

    internal fun reclaimLearnedMemory(
        softLimitBytes: Long,
        maxWork: Long = 65_536L,
        maxScratchBytes: Long = 1_048_576L,
        releaseBuffers: () -> Boolean = { false },
        publicationPending: Boolean = false,
    ): LearnedReclamation {
        require(softLimitBytes >= 0L && maxWork >= 0L && maxScratchBytes >= 0L)
        val start = work
        var stopObserved = false
        fun pollCancellation(): Boolean {
            stopObserved = stopObserved || cancelRequested
            return stopObserved
        }

        fun deferred(
            beforeBytes: Long? = null,
            protectedBytes: Long? = null,
            progressed: Boolean = false,
        ): LearnedReclamation {
            val stopped = pollCancellation()
            return LearnedReclamation(
                if (stopped) ReclamationStatus.CANCELLED else ReclamationStatus.DEFERRED,
                beforeBytes, protectedBytes = protectedBytes, work = work - start,
                continuationPending = progressed && !stopped,
            )
        }

        var cleanupProgress = false
        if (!fixpointCancelled && !inprocessingRootPending && !publicationPending &&
            learnedClauseCount > activeLearnedClauseCount
        ) {
            val cleanup = ReclamationPreparation(maxWork, maxScratchBytes, ::pollCancellation) { state.work += it }
            if (!state.sweepRetiredLearnedMemory(cleanup)) {
                return deferred(progressed = cleanup.progressed)
            }
            cleanupProgress = cleanup.progressed
        }
        val scratchEntries = minOf(maxScratchBytes / 64L, Int.MAX_VALUE.toLong()).toInt()
        fun sample() = sharingMemory((maxWork - (work - start)).coerceAtLeast(0L), scratchEntries, ::pollCancellation)
        fun bytes(values: Map<String, Long>) = values.getValue("ownedPrimitiveBytes") +
            values.getValue("ownedReferenceSlots") * Long.SIZE_BYTES
        val before = sample().completeValues ?: return deferred(progressed = cleanupProgress)
        val beforeBytes = bytes(before)
        val reportedBefore = beforeBytes.takeUnless { cleanupProgress }
        val floor = before.getValue("protectedPrimitiveBytes") +
            before.getValue("protectedReferenceSlots") * Long.SIZE_BYTES
        if (beforeBytes <= softLimitBytes) return LearnedReclamation(ReclamationStatus.WITHIN_LIMIT,
            reportedBefore, beforeBytes, floor, work - start)
        if (fixpointCancelled || inprocessingRootPending || publicationPending) return LearnedReclamation(
            ReclamationStatus.DEFERRED, reportedBefore, beforeBytes, floor, work - start,
            protectedLimitExceeded = floor > softLimitBytes)
        val releasedBuffers = releaseBuffers()
        val count = learnedClauseCount
        val published = state.forgetLearnedClauses(
            (maxWork - (work - start)).coerceAtLeast(0L), maxScratchBytes, ::pollCancellation, { _, _ -> false })
        if (learnedClauseCount != count) learnedClauseRevision++
        if (!published) return deferred(reportedBefore, floor)
        val after = sample().completeValues
        val afterBytes = after?.let(::bytes)
        val afterFloor = after?.let {
            it.getValue("protectedPrimitiveBytes") + it.getValue("protectedReferenceSlots") * Long.SIZE_BYTES
        }
        return LearnedReclamation(
            when {
                learnedClauseCount < count || releasedBuffers -> ReclamationStatus.RECLAIMED
                stopObserved -> ReclamationStatus.CANCELLED
                afterFloor != null && afterFloor > softLimitBytes -> ReclamationStatus.PROTECTED_FLOOR
                afterBytes != null && afterBytes < beforeBytes -> ReclamationStatus.RECLAIMED
                else -> ReclamationStatus.DEFERRED
            }, reportedBefore, afterBytes, afterFloor ?: floor, work - start,
            protectedLimitExceeded = (afterFloor ?: floor) > softLimitBytes)
    }

    internal fun sharingMemory(
        maxWork: Long = SHARING_MEMORY_DEFAULT_WORK,
        maxScratchEntries: Int = SHARING_MEMORY_DEFAULT_SCRATCH_ENTRIES,
    ): SharingMemorySnapshot = sharingMemory(maxWork, maxScratchEntries) { cancelRequested }

    private fun sharingMemory(
        maxWork: Long,
        maxScratchEntries: Int,
        cancelled: () -> Boolean,
    ): SharingMemorySnapshot {
        if (retainedState == null) return SharingMemorySnapshot(
            com.eignex.klause.util.SharingMemoryStatus.STALE, emptyMap(), 0L, 0)
        val sample = SharingMemoryObservation(
            maxWork, maxScratchEntries, cancelled, { chargeSharingWork(1L) },
        )
        return sample.snapshot {
            state.sharingMemory(sample)
            sharedLearningMemory?.invoke(sample)
            retainedSharingMemory?.invoke(sample)
            retainedInprocessingMemory?.invoke(sample)
            simplifiedRootSources?.let { sample.ownedReferences(it, it.size.toLong(), true) }
            pendingRootSourceRetirement?.let { retirement ->
                sample.ownedReferences(retirement, 1L, true)
                val literals = retirement.literals
                val original = (problem.factors[retirement.factor] as? Clause)?.literals
                sample.owned(literals, literals.size.toLong() * Int.SIZE_BYTES, true, shared = literals === original)
            }
            sample.record(mapOf(
                "sharedLearningObserved" to if (sharedLearningMemory == null) 0L else 1L,
                "rootRetiredSourceReferenceSlots" to (simplifiedRootSources?.size?.toLong() ?: 0L),
                "rootPendingSourceReferenceSlots" to if (pendingRootSourceRetirement == null) 0L else 1L,
            ))
        }
    }

    internal fun learnedLifecycle(): Map<String, Long> = retainedState?.let {
        val counts = it.learned.lifecycle.snapshot() +
            (it.nativeEngine?.capWindowStatistics() ?: it.learned.capWindowStatistics()) +
            (it.factorQueue.schedule?.snapshot() ?: emptyMap()) +
            (if (it.learned.retainedQueryUses == 0L) emptyMap()
            else mapOf("coreQueryLearningConsumed" to it.learned.retainedQueryUses)) + conflictAccounting(it)
        if (it.integerRowLearning) counts + IntegerLearningDecline.entries.associate { cause ->
            cause.key to it.integerRowDeclines[cause.ordinal]
        } + integerDeclineCauses(it) + mapOf(
            "learningIntegerUnusable" to it.integerRowsUnusable,
            "learningIntegerSessions" to 1L,
            "learningIntegerDerived" to it.integerRowsDerived,
            "learningIntegerProbeSkips" to it.integerRowProbeSkips,
            "learningIntegerAdmissionDeclined" to it.integerRowAdmissionsDeclined,
            "learningIntegerAdmitted" to counts.getOrElse("learningIntegerAdmitted") { 0L },
            "learningIntegerConsumed" to counts.getOrElse("learningIntegerConsumed") { 0L },
            "learningIntegerRetired" to counts.getOrElse("learningIntegerRetired") { 0L },
            "learningIntegerAnalysisWork" to it.integerRowAnalysisWork,
            "learningIntegerMinimumRejections" to it.integerRowMinimumRejections,
            "learningIntegerRetainedSeedUses" to it.integerRowRetainedSeedUses,
            "learningIntegerRetainedEndpointUses" to it.integerRowRetainedEndpointUses,
            "learningIntegerAttachmentWork" to it.integerRowAttachmentWork,
            "learningIntegerPropagationWork" to it.integerRowPropagationWork,
            "learningIntegerPropagationWorkWide" to it.integerRowWidePropagationWork,
            "learningIntegerDividedReasons" to it.integerRowDividedReasons,
            "learningIntegerPostInitialFires" to it.integerRowPostInitialFires,
            "learningIntegerPostInitialUsefulFires" to it.integerRowPostInitialUsefulFires,
            "learningIntegerFirstSubtreeExits" to it.integerRowFirstSubtreeExits,
            "learningIntegerFirstSiblingWakeSkips" to it.integerRowFirstSiblingWakeSkips,
        ) else counts
    } ?: retiredLifecycle

    // Splits of learningIntegerDeclineNoQualifiedEndpoint and learningIntegerUnusable; zero counts are omitted.
    private fun integerDeclineCauses(state: PropagationState): Map<String, Long> = buildMap {
        for (cause in IntegerEndpointDecline.entries) {
            put(cause.key, state.integerEndpointDeclines[cause.ordinal])
            put(cause.presentKey, state.integerEndpointPresent[cause.ordinal])
        }
        put("learningIntegerEndpointAfterPivot", state.integerEndpointDeclinesAfterPivot)
        put("learningIntegerEndpointAfterUnasserted", state.integerEndpointDeclinesAfterUnasserted)
        put("learningIntegerEndpointAfterDuplicate", state.integerEndpointDeclinesAfterDuplicate)
        for (cause in IntegerRowUnusable.entries) put(cause.key, state.integerRowsUnusableBy[cause.ordinal])
    }.filterValues { it != 0L }

    // Zero counts are omitted, so sessions that never analyse a conflict report no extra keys.
    private fun conflictAccounting(state: PropagationState): Map<String, Long> = mapOf(
        "learningAnalysisArithmeticSeeds" to state.analysisArithmeticSeeds,
        "learningAnalysisFactorSeeds" to state.analysisFactorSeeds,
        "learningAnalysisClauseSeeds" to state.analysisClauseSeeds,
        "learningPbAttempted" to state.pbDerivationsAttempted,
        "learningPbDerived" to state.pbDerivations,
        "learningPbDeclinedFailed" to state.pbDeclinesFailed,
        "learningPbDeclinedOverflow" to state.pbDeclinesOverflow,
        "learningPbDeclinedResource" to state.pbDeclinesResource,
    ).filterValues { it != 0L }

    internal fun preparationStatistics(): Map<String, Long> =
        retainedState?.preparationStatistics() ?: retiredPreparationStatistics

    internal fun configureScheduling(costAware: Boolean = false) {
        val queue = state.factorQueue
        queue.schedule = if (costAware) queue.schedule ?: PropagationSchedule() else null
    }

    /** Retained learned-constraint slot count, including PB constraints and integer rows.
     * Retired slots remain addressable until a funded compaction remaps their generation. */
    val learnedClauseCount: Int get() = retainedState?.let { it.nativeEngine?.count ?: it.learnedClauses.size } ?: 0

    /** LBD of the learned clause at [learnedIndex]. */
    fun learnedClauseLbd(learnedIndex: Int): Int = state.learnedClauseLbd(learnedIndex)

    /** True iff learned clause [learnedIndex] survives every forgetting pass. */
    fun learnedClausePermanent(learnedIndex: Int): Boolean = state.learnedClausePermanent(learnedIndex)

    internal fun learnedClauseOrigin(learnedIndex: Int): Int = state.learnedClauseOrigin(learnedIndex)

    // Fails loudly on a non-clause learned constraint, naming the clause-only pass that needs a filter.
    internal fun learnedClauseAt(learnedIndex: Int): ClausePropagator =
        state.learnedClauses[learnedIndex] as? ClausePropagator
            ?: error(
                "learned constraint at $learnedIndex is not a clause; vivification and glue export are clause-only",
            )

    internal fun learnedClauseLiterals(learnedIndex: Int): IntArray =
        state.nativeEngine?.literalsOf(learnedIndex) ?: learnedClauseAt(learnedIndex).literals

    internal fun retainCompletedBooleanClauses(
        maxClauses: Int,
        maxVisits: Int,
        cancellation: ExecutionControl,
    ): List<RetainedBooleanClause> {
        if (scopedLearnedAssertion || bindingInForce || !seededRestrictions.isEmpty || fixpointCancelled) {
            return emptyList()
        }
        val count = learnedClauseCount
        if (count == 0) return emptyList()
        val retained = ArrayList<RetainedBooleanClause>()
        val scratch = IntArray(4)
        val native = state.nativeEngine
        for (index in count - 1 downTo (count - maxVisits).coerceAtLeast(0)) {
            if ((count - index) % 16 == 1 && cancellation()) break
            state.work++
            if (!isLearnedClause(index) || learnedClausePermanent(index) ||
                learnedClauseOrigin(index) != OWN_ORIGIN || learnedClauseLbd(index) > 2
            ) continue
            val size = learnedClauseLiteralCount(index)
            if (size !in 1..scratch.size) continue
            val generalLiterals = if (native == null) learnedClauseAt(index).literals else null
            state.work += size
            for (offset in 0 until size) {
                scratch[offset] = native?.literalOf(index, offset) ?: checkNotNull(generalLiterals)[offset]
            }
            if ((0 until size).any { Lit.variable(scratch[it]) >= problem.numBoolVars }) continue
            scratch.sort(0, size)
            if (retained.any {
                    state.work += 1L + minOf(it.literals.size, size)
                    it.matches(scratch, size)
                }
            ) continue
            retained.add(RetainedBooleanClause(scratch.copyOf(size), learnedClauseLbd(index)))
            if (retained.size == maxClauses) break
        }
        return retained
    }

    internal fun isLearnedClause(learnedIndex: Int): Boolean =
        state.nativeEngine?.let { !it.retiredOf(learnedIndex) }
            ?: (!state.learned.retiredOf(learnedIndex) && state.learnedClauses[learnedIndex] is ClausePropagator)

    internal fun learnedClauseTier(learnedIndex: Int): ClauseTier = state.learnedClauseTier(learnedIndex)

    internal fun setLearnedClauseTier(learnedIndex: Int, tier: ClauseTier) =
        state.setLearnedClauseTier(learnedIndex, tier)

    /** True iff learned clause [learnedIndex] was used (conflict or unit) since the last reduction. */
    fun learnedClauseUsedSinceReduction(learnedIndex: Int): Boolean =
        state.learnedClauseUsedSinceReduction(learnedIndex)

    /** Clear the reuse flag of learned clause [learnedIndex] (called for survivors after a reduction). */
    fun clearLearnedClauseUsed(learnedIndex: Int) = state.clearLearnedClauseUsed(learnedIndex)

    /**
     * Export this session's glue learned clauses (LBD ≤ [maxLbd], length ≤ [maxLen]) in session-portable
     * [SharedClause] form for cross-arm sharing.
     */
    fun exportGlueClauses(maxLbd: Int, maxLen: Int, skipPermanent: Boolean = false): List<SharedClause> =
        checkNotNull(exportGlueClausesBounded(maxLbd, maxLen, skipPermanent) { false })

    // Set by a search whose learning rests on a bound no peer shares, such as a repair's objective cutoff row.
    internal var withholdsExports = false

    // True while a repair binding conditions what this session learns.
    internal val bindingInForce: Boolean get() = state.bindingLearnedFloor >= 0

    // Conditions later learning on the binding whose top is native level `top`.
    internal fun beginBindingScope(top: Int) = state.beginBindingScope(top)

    // Retires everything learned under the binding, once every level a scoped row could explain is retracted.
    internal fun endBindingScope() {
        objectiveCutoff?.restoreFullRow()
        state.endBindingScope()
    }

    // `literals` conditioned on the binding in force, or null when the binding satisfies them.
    internal fun bindingScopedClause(literals: IntArray): IntArray? = state.bindingScopedClause(literals)

    internal fun exportGlueClausesBounded(
        maxLbd: Int,
        maxLen: Int,
        skipPermanent: Boolean,
        alreadyShared: ((Long) -> Boolean?)? = null,
        cancelled: () -> Boolean,
    ): List<SharedClause>? {
        val out = ArrayList<SharedClause>()
        if (withholdsExports) return out
        val native = state.nativeEngine
        var tokens = LongArray(0)
        for (i in 0 until learnedClauseCount) {
            if (cancelled()) return null
            // Permanent clauses are search-conditioned assertions (the incumbent objective bound, blocking
            // nogoods), not globally valid resolvents; a caller learning under assumptions must skip them.
            if (skipPermanent && learnedClausePermanent(i)) continue
            // Another arm's clause, or one inprocessing derived from it, is that arm's to publish.
            if (learnedClauseOrigin(i) != OWN_ORIGIN) continue
            val lbd = learnedClauseLbd(i)
            if (lbd > maxLbd) continue
            if (native != null) {
                if (native.retiredOf(i)) continue
                val length = native.literalCountOf(i)
                if (length > maxLen) continue
                if (tokens.size < length) tokens = LongArray(length)
                for (offset in 0 until length) tokens[offset] = native.literalOf(i, offset).toLong()
                val key = SharedClause.contentKey(tokens, length)
                if (alreadyShared != null) {
                    when (alreadyShared(key)) {
                        true -> continue
                        null -> return null
                        false -> Unit
                    }
                }
                val exported = native.literalsOf(i)
                out.add(if (exported.isNotEmpty()) {
                    SharedClause(exported, emptyLongArray(), lbd, key)
                } else asSharedClause(exported, lbd, key))
            } else {
                if (state.learned.retiredOf(i)) continue
                when (val prop = state.learnedClauses[i]) {
                    is ClausePropagator -> {
                        val literals = prop.literals
                        val length = literals.size
                        if (length > maxLen) continue
                        if (tokens.size < length) tokens = LongArray(length)
                        for (offset in 0 until length) {
                            val lit = literals[offset]
                            val variable = Lit.variable(lit)
                            tokens[offset] = if (variable < problem.numBoolVars) lit.toLong() else {
                                val atom = variable - problem.numBoolVars
                                SharedClause.atomToken(state.atoms.intVar[atom].toLong(),
                                    state.atoms.kind[atom].ordinal.toLong(),
                                    state.atoms.threshold[atom], if (Lit.isPositive(lit)) 0L else 1L)
                            }
                        }
                        val key = SharedClause.contentKey(tokens, length)
                        if (alreadyShared != null) {
                            when (alreadyShared(key)) {
                                true -> continue
                                null -> return null
                                false -> Unit
                            }
                        }
                        out.add(asSharedClause(literals, lbd, key))
                    }

                    is WatchedPseudoBooleanPropagator -> {
                        val need = minOf(prop.literals.size, maxLen.coerceAtLeast(0))
                        if (tokens.size < need) tokens = LongArray(need)
                        if (!exportCompactPbRow(
                                prop.literals, prop.weights, prop.boundValue, prop.limit,
                                lbd, maxLen, tokens, alreadyShared, out,
                            )
                        ) return null
                    }

                    is LearnedExactPbPropagator -> {
                        val need = minOf(prop.literals.size, maxLen.coerceAtLeast(0))
                        if (tokens.size < need) tokens = LongArray(need)
                        if (!exportExactPbRow(
                                prop.literals, prop.weights, prop.degree, prop.limit,
                                lbd, maxLen, tokens, alreadyShared, out,
                            )
                        ) return null
                    }

                    else -> continue
                }
            }
        }
        val nativePb = native?.pbRows
        if (nativePb != null && !nativePb.exportGlue(
                maxLbd, maxLen, skipPermanent, tokens, alreadyShared, cancelled, out,
            )
        ) return null
        if (cancelled()) return null
        state.exportedLearnedAdmissions = state.nextLearnedAdmissionKey
        return out
    }

    // Also publishes globally valid nogoods (LP Farkas certificates) outside the glue filter.
    internal fun asSharedClause(lits: IntArray, lbd: Int): SharedClause = asSharedClause(lits, lbd, null)

    private fun asSharedClause(lits: IntArray, lbd: Int, key: Long?): SharedClause {
        val numBool = problem.numBoolVars
        var boolCount = 0
        for (lit in lits) if (Lit.variable(lit) < numBool) boolCount++
        val bools = if (boolCount == 0) emptyIntArray() else IntArray(boolCount)
        val quads = if (boolCount == lits.size) {
            emptyLongArray()
        } else LongArray((lits.size - boolCount) * SharedClause.QUAD)
        var bi = 0
        var qi = 0
        for (lit in lits) {
            val v = Lit.variable(lit)
            if (v < numBool) {
                bools[bi++] = lit
            } else {
                val atomId = v - numBool
                quads[qi++] = state.atoms.intVar[atomId].toLong()
                quads[qi++] = state.atoms.kind[atomId].ordinal.toLong()
                quads[qi++] = state.atoms.threshold[atomId]
                quads[qi++] = if (Lit.isPositive(lit)) 0L else 1L
            }
        }
        return if (key == null) SharedClause(bools, quads, lbd) else SharedClause(bools, quads, lbd, key)
    }

    /**
     * Register an imported [shared] nogood from another arm of the same problem, translating its atom literals
     * into this session's atom space. Call at a restart or the post-assumption root of a compatible search scope;
     * the next fixpoint evaluates it against existing root facts. [origin] names the source arm and is credited
     * each time the clause is used; see [drainImportUses].
     */
    fun importClause(shared: SharedClause, origin: Int = OWN_ORIGIN) {
        tryImportClause(shared, origin)
    }

    internal fun tryImportClause(shared: SharedClause, origin: Int = OWN_ORIGIN): Boolean {
        val pb = shared.pb
        if (pb != null) {
            state.work += shared.boolLits.size.toLong() * 2L
            val compact = pb.compactWeights
            state.finiteWork.cancellation = cancellation
            val fid = try {
                if (compact != null) {
                    state.addLearnedPb(compact, shared.boolLits, pb.compactDegree, shared.lbd, permanent = false,
                        origin = origin)
                } else {
                    state.addLearnedPb(checkNotNull(pb.exactWeights), shared.boolLits, checkNotNull(pb.exactDegree),
                        shared.lbd, permanent = false, origin = origin)
                }
            } catch (_: FinitePropagationInterrupted) {
                state.runCancelled = true
                return false
            }
            if (state.nativeEngine == null) state.learned.pendingAttach.add(fid)
            return true
        }
        state.work += shared.boolLits.size.toLong() + shared.atomQuads.size
        val lits = if (shared.atomQuads.isEmpty()) shared.boolLits else {
            val translated = IntArray(shared.boolLits.size + shared.atomQuads.size / SharedClause.QUAD)
            var j = 0
            for (l in shared.boolLits) translated[j++] = l
            var i = 0
            while (i < shared.atomQuads.size) {
                val intVar = shared.atomQuads[i].toInt()
                val kind = shared.atomQuads[i + 1].toInt()
                val threshold = shared.atomQuads[i + 2]
                val positive = shared.atomQuads[i + 3] == 0L
                val virtualVar = when (kind) {
                    0 -> state.atomVarGe(intVar, threshold)
                    1 -> state.atomVarLe(intVar, threshold)
                    else -> state.atomVarEq(intVar, threshold)
                }
                translated[j++] = Lit.make(virtualVar, positive)
                i += SharedClause.QUAD
            }
            translated
        }
        val fid = state.addLearnedClause(Clause(lits), shared.lbd, permanent = false, origin = origin)
        if (state.nativeEngine == null) state.learned.pendingAttach.add(fid)
        return true
    }

    /**
     * Hand [action] how often clauses imported from each origin were used since the last drain, and reset the
     * counts: a clause counts once per reduction window in which it detects a conflict or forces a unit.
     */
    fun drainImportUses(action: (origin: Int, uses: Long) -> Unit) {
        state.learned.importUses.drain(action)
        state.nativeEngine?.importUses?.drain(action)
    }

    private fun pushBool(v: Int, value: Boolean, reportImplied: Boolean = true): PropagationResult {
        val want = if (value) 1 else 0
        if (decisionBoolPin(v) == want) return PropagationResult.Implied.EMPTY
        val base = state.undoTop
        val pinned = applyDecision { state.pinBoolAsDecision(v, value) }
        if (pinned == false) return revertAndUnsat(state.conflictLevels ?: emptyIntArray())
        val conflict = if (pinned == null) null else {
            state.runToFixpoint(allFactors = false, cancellation = cancellation)
        }
        if (conflict != null) return revertAndUnsat(conflict)
        setDecisionBoolPin(v, want)
        trail.add(encBool(v))
        levelPush(state.mark())
        return if (reportImplied) impliedSince(base) else PropagationResult.Implied.EMPTY
    }

    private fun pushInt(v: Int, value: Long, integerProbe: Boolean = false): PropagationResult {
        if (intPinnedSet[v] && intPinnedVal[v] == value) return PropagationResult.Implied.EMPTY
        val base = state.undoTop
        val pinned = applyDecision { state.setIntAsDecision(v, value) }
        if (pinned == false) return revertAndUnsat(state.conflictLevels ?: emptyIntArray(), integerProbe)
        val conflict = if (pinned == null) null else {
            state.runToFixpoint(allFactors = false, cancellation = cancellation)
        }
        if (conflict != null) return revertAndUnsat(conflict, integerProbe)
        intPinnedSet[v] = true
        intPinnedVal[v] = value
        intPinnedLevel[v] = trail.size + 1
        trail.add(encInt(v))
        levelPush(state.mark())
        return if (integerProbe) PropagationResult.Implied.EMPTY else impliedSince(base)
    }

    private fun applyDecision(operation: () -> Boolean): Boolean? {
        state.finiteWork.cancellation = cancellation
        state.finiteMutationInterruptible = true
        return try {
            operation()
        } catch (_: FinitePropagationInterrupted) {
            state.runCancelled = true
            null
        } finally {
            state.finiteMutationInterruptible = false
        }
    }

    // `levels` uses the failed push's level encoding, which the restore wipes.
    private fun revertAndUnsat(levels: IntArray, integerProbe: Boolean = false): PropagationResult.Unsat {
        // Must extract factors *before* restoring — restore wipes the seed + reason arrays.
        val factors = state.extractConflictFactors()
        // Analysis also runs before the restore, which rewinds the antecedents and trail it walks. A decision or
        // assumption against an earlier pin yields only the clause that made the pin, so it teaches nothing.
        val learned: ConflictAnalyzer.AnalysisResult? = run {
            val nativeReason = state.nativeConflictReason
            val nativePbRow = state.nativeConflictPbRow
            val failingFid = state.currentFactor
            val cutoffDirect = state.nativeCutoffConflict ||
                (failingFid >= 0 && nativeReason == null &&
                    state.objectiveCutoffIndex >= 0 &&
                    failingFid == state.baseFactorCount + state.objectiveCutoffIndex)
            when {
                state.bindingLearnedFloor >= 0 && cutoffDirect -> null

                nativePbRow >= 0 -> state.conflictAnalyzer.analyzeNativePbConflict(nativePbRow)

                state.nativeCutoffConflict -> state.conflictAnalyzer.analyzeNativeCutoffConflict()

                // Native lane: the conflicting clause's literals are stashed directly (its factor id
                // does not index the general learned store), so seed 1UIP from them.
                nativeReason != null -> state.conflictAnalyzer.analyzeConflictClause(nativeReason)

                failingFid >= 0 -> state.conflictAnalyzer.analyze(failingFid, integerProbe = integerProbe)

                else -> null
            }
        }
        // Prefer 1UIP's bump set, every variable seen walking the implication graph, over the decision vars at
        // the conflict levels.
        val bools: IntArray
        val ints: IntArray
        if (learned is ConflictAnalyzer.AnalysisResult.LearnedConstraint) {
            bools = state.conflictAnalyzer.lastBumpBoolVars().toIntArray()
            ints = state.conflictAnalyzer.lastBumpIntVars().toIntArray()
        } else {
            bools = state.extractConflictBools(levels)
            ints = state.extractConflictInts(levels)
        }
        state.undoTo(levelLast())
        return PropagationResult.Unsat(bools, ints, levels, factors, learned)
    }

    /** Pop the most-recently-pushed pin. No-op if the trail is empty. */
    fun popLast() {
        if (trail.isEmpty()) return
        popToLevel(trail.size - 1)
    }

    /**
     * Pop until [decisionLevel] equals [level]. The restore replays the undo log in
     * O(changes since that level's mark). Used by DFS samplers to backjump.
     */
    fun popToLevel(level: Int) {
        require(level in 0..trail.size) {
            "popToLevel($level): out of range [0, ${trail.size}]"
        }
        if (state.bindingLearnedFloor >= 0 && level < state.bindingTop) state.bindingStale = true
        while (trail.size > level) {
            val e = trail[trail.size - 1]
            trail.removeAtSwap(trail.size - 1)
            if (trailIsBool(e)) {
                setDecisionBoolPin(e, -1)
            } else {
                val variable = e - problem.numBoolVars
                if (intPinnedLevel[variable] > level) {
                    intPinnedSet[variable] = false
                    intPinnedLevel[variable] = 0
                }
            }
            levelPop()
        }
        state.undoTo(levelLast())
        expireIntegerRowBelow(level)
    }

    private fun expireIntegerRowBelow(level: Int) {
        val index = state.subtreeIntegerRowIndex
        if (index < 0) return
        if (level >= integerRowPublicationLevel) return
        state.subtreeIntegerRowIndex = -1
        if (state.retiredLearnedFactor(state.baseFactorCount + index)) return
        val row = state.learned.store[index] as? LearnedIntegerPropagator ?: return
        state.expiredSubtreeIntegerRowIndex = index
        row.outsidePublicationSubtree = true
        state.integerRowFirstSubtreeExits++
    }

    /** Pop until `v` of [kind] is no longer pinned. No-op if `v` is already unpinned. */
    fun popUntilUnpinned(kind: VarKind, v: Int) {
        val pinned = when (kind) {
            VarKind.Bool -> decisionBoolPin(v) != -1
            VarKind.Int -> intPinnedSet[v]
        }
        if (!pinned) return
        val target = if (kind == VarKind.Bool) encBool(v) else encInt(v)
        while (trail.size > 0) {
            val top = trail[trail.size - 1]
            popLast()
            if (top == target && (kind == VarKind.Bool || !intPinnedSet[v])) break
        }
    }

    /** Snapshot the current pin set as an [Assumptions]. Maps are fresh copies, in trail
     *  (decision) order. */
    fun currentAssumptions(): Assumptions {
        val bools = LinkedHashMap<Int, Boolean>()
        val ints = LinkedHashMap<Int, Long>()
        for (i in 0 until trail.size) {
            val e = trail[i]
            if (trailIsBool(e)) {
                bools[e] = decisionBoolPin(e) == 1
            } else {
                val iv = e - problem.numBoolVars
                if (intPinnedSet[iv] && intPinnedLevel[iv] == i + 1) ints[iv] = intPinnedVal[iv]
            }
        }
        return Assumptions(bools = bools, ints = ints)
    }

    /** The (kind, var) decision at [level] (1-based), or `null` if [level] is out of range. */
    fun decisionAt(level: Int): Pair<VarKind, Int>? {
        if (level !in 1..trail.size) return null
        val e = trail[level - 1]
        return if (trailIsBool(e)) VarKind.Bool to e else VarKind.Int to (e - problem.numBoolVars)
    }

    // Ascending id iteration yields sorted arrays directly. Only `seed` uses it; pushes use `impliedSince`.
    private fun computeImplied(): PropagationResult.Implied {
        val bKeys = IntArrayList(initialCapacity = 8)
        for (v in 0 until problem.numBoolVars) {
            if (state.boolValues[v] == null || decisionBoolPin(v) != -1) continue
            bKeys.add(v)
        }
        val boolKeys = bKeys.toIntArray()
        val boolValues = BooleanArray(boolKeys.size) { checkNotNull(state.boolValues[boolKeys[it]]) }
        val iKeys = IntArrayList(initialCapacity = 8)
        val iVals = LongArrayList(initialCapacity = 8)
        for (v in 0 until problem.numIntVars) {
            val d = state.intDomains[v]
            if (d.min == d.max) {
                if (intPinnedSet[v]) continue
                iKeys.add(v)
                iVals.add(d.min)
            }
        }
        return PropagationResult.Implied(
            boolKeys = boolKeys,
            boolValues = boolValues,
            intKeys = iKeys.toIntArray(),
            intValues = iVals.toLongArray(),
        )
    }

    // Read off the undo log in O(changes) rather than scanning every variable; keys come out sorted as
    // `PropagationResult.Implied` requires.
    private fun impliedSince(base: Int): PropagationResult.Implied {
        if (state.runCancelled) return PropagationResult.Implied.EMPTY
        val top = state.undoTop
        if (top <= base) return PropagationResult.Implied.EMPTY
        val bRaw = IntArrayList()
        val iRaw = IntArrayList()
        for (i in base until top) {
            val v = state.undoVarAt(i)
            if (state.undoIsBoolAt(i)) {
                bRaw.add(v)
            } else if (!intPinnedSet[v] && impliedIntUndo[v] < 0 && state.undo.domain[i] != null) {
                // Interior carves preserve endpoints; the first full snapshot precedes every endpoint move.
                impliedIntUndo[v] = i
                iRaw.add(v)
            }
        }
        var boolKeys = emptyIntArray()
        var boolValues = BooleanArray(0)
        if (bRaw.size > 0) {
            val sorted = bRaw.toIntArray()
            sorted.sort()
            var prev = -1
            var count = 0
            for (v in sorted) {
                if (v == prev) continue
                prev = v
                if (decisionBoolPin(v) != -1) continue // decision var — excluded from implied
                if (state.boolValues[v] == null) continue // must be determined
                sorted[count++] = v
            }
            if (count > 0) {
                boolKeys = if (count == sorted.size) sorted else sorted.copyOf(count)
                boolValues = BooleanArray(count) { checkNotNull(state.boolValues[boolKeys[it]]) }
            }
        }
        val iKeys = IntArrayList()
        val iVals = LongArrayList()
        var minKeys = emptyIntArray()
        var minValues = emptyLongArray()
        var maxKeys = emptyIntArray()
        var maxValues = emptyLongArray()
        if (iRaw.size > 0) {
            val sorted = iRaw.toIntArray()
            sorted.sort()
            val mins = IntArrayList()
            val minVals = LongArrayList()
            val maxs = IntArrayList()
            val maxVals = LongArrayList()
            for (v in sorted) {
                val prior = requireNotNull(state.undo.domain[impliedIntUndo[v]])
                impliedIntUndo[v] = -1
                val d = state.intDomains[v]
                if (d.min == d.max) {
                    iKeys.add(v)
                    iVals.add(d.min)
                } else {
                    if (d.min > prior.min) {
                        mins.add(v)
                        minVals.add(d.min)
                    }
                    if (d.max < prior.max) {
                        maxs.add(v)
                        maxVals.add(d.max)
                    }
                }
            }
            minKeys = mins.toIntArray()
            minValues = minVals.toLongArray()
            maxKeys = maxs.toIntArray()
            maxValues = maxVals.toLongArray()
        }
        return PropagationResult.Implied(
            boolKeys = boolKeys,
            boolValues = boolValues,
            intKeys = iKeys.toIntArray(),
            intValues = iVals.toLongArray(),
            intMinKeys = minKeys,
            intMinValues = minValues,
            intMaxKeys = maxKeys,
            intMaxValues = maxValues,
        )
    }
}
