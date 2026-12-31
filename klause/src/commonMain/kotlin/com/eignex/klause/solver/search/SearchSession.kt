package com.eignex.klause.solver.search

import com.eignex.klause.ir.Lit
import com.eignex.klause.stats.OpenTheoryClauseStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

/**
 * Shared trailed coordination for finite-domain and theory components. Finite CP participates through a
 * component adapter; theories never observe finite domains. Components with residual state split
 * through [SearchBrancher].
 */
class SearchSession(
    components: List<SearchComponent>,
    private val maxChecks: Long = Long.MAX_VALUE,
    cancellation: ExecutionControl = ExecutionControl.Never,
    learnedDb: SearchLearnedDbParams = SearchLearnedDbParams(),
    private val branchers: List<SearchBrancher> = emptyList(),
    private val atoms: SearchAtomRegistry? = null,
    executionControls: SearchExecutionControls = SearchExecutionControlAdapter(cancellation),
    proposals: List<SearchBranchProposal>,
) : SearchContext,
    ClauseWatchHost {
    /** Open a session with cancellation-only controls and no separate branch proposals. */
    constructor(
        components: List<SearchComponent>,
        maxChecks: Long = Long.MAX_VALUE,
        cancellation: ExecutionControl = ExecutionControl.Never,
        learnedDb: SearchLearnedDbParams = SearchLearnedDbParams(),
        branchers: List<SearchBrancher> = emptyList(),
        atoms: SearchAtomRegistry? = null,
    ) : this(
        components,
        maxChecks,
        cancellation,
        learnedDb,
        branchers,
        atoms,
        SearchExecutionControlAdapter(cancellation),
    )

    /** Open a session with explicit execution controls and no separate branch proposals. */
    constructor(
        components: List<SearchComponent>,
        maxChecks: Long = Long.MAX_VALUE,
        cancellation: ExecutionControl = ExecutionControl.Never,
        learnedDb: SearchLearnedDbParams = SearchLearnedDbParams(),
        branchers: List<SearchBrancher> = emptyList(),
        atoms: SearchAtomRegistry? = null,
        executionControls: SearchExecutionControls,
    ) : this(components, maxChecks, cancellation, learnedDb, branchers, atoms, executionControls, emptyList())

    private val proposals = proposals.toList()

    init {
        atoms?.attach()
    }

    private val components: List<SearchComponent>
    private val assertionRecipients: List<SearchComponent>

    init {
        if (components.any { it is LiteralSplitComponent }) {
            // Both delivery cursors must refer to the same installation throughout the session.
            this.components = components.toList()
            assertionRecipients = this.components.filterNot { it is NonAssertingComponent }
        } else {
            this.components = components
            assertionRecipients = components
        }
    }

    private var booleanWatches: BooleanWatchIndex? = null

    // Only a fixed installation where every recipient registers its watches can skip delivery.
    internal fun indexBooleanWatches(vararg recipients: SearchComponent): BooleanWatchIndex {
        check(assertionRecipients.size == recipients.size)
        check(recipients.indices.all { recipients[it] === assertionRecipients[it] })
        check(!initializationStarted && booleanWatches == null)
        return BooleanWatchIndex(assertionRecipients).also { booleanWatches = it }
    }

    private val singleComponent = this.components.singleOrNull()
    internal val trail = SearchTrail()
    private val learning = SearchLearning(
        learnedDb,
        meterSource = { this.executionControls.cancellation.accounting },
        preserveReason = { reasonFor(it) },
    )

    // Only the store guarantees the clause is attached and unit on the implied watch.
    private val learnedHost = object : ClauseWatchHost by this {
        override fun implied(clause: Int, literal: Int): ComponentResult =
            applyImplication(clause, literal, fromWatch = true)
    }
    private var selfPublicationsPending = false
    private var inLeafCheck = false
    private var leafStateChanged = false
    private var activeComponent: SearchComponent? = null
    private var solePublisher: SearchComponent? = null
    private var peerPublished = false
    private var conflictResolver: SearchConflictResolver? = null
    private var conflictOwner: SearchComponent? = null

    // The refutation the traversal of an assumption query met at its conditioned root.
    internal var queryRootConflict: SearchExplanation? = null
    internal var queryRootLevel: Int = 0
    private var lastPushCreatedLevel = false

    // True from a retraction in which a component asked for propagation until that propagation is complete. Whatever it
    // derives holds at the level returned to, so it is recorded there and not at the next decision, whose own
    // retraction would undo it for good.
    internal var owesPropagation = false
        private set
    private var retracting = false
    private var settledConflict: ComponentResult.Conflict? = null
    private var rootConflict: ComponentResult.Conflict? = null
    internal val isRootRefuted: Boolean get() = rootConflict != null

    internal fun recordRootConflict(conflict: ComponentResult.Conflict) {
        if (bindingTop == 0 && rootConflict == null) rootConflict = conflict
    }

    private fun noteRootConflict(result: ComponentResult): ComponentResult {
        if (result is ComponentResult.Conflict && decisionLevel == 0) recordRootConflict(result)
        return result
    }
    private var unassignListener: TrailUnassignListener? = null
    private val learnedUnassignments = TrailUnassignListener { variable, value ->
        learning.unassigned(variable)
        unassignListener?.onUnassign(variable, value)
    }
    private val cancellationRequested: () -> Boolean = ::cancelled
    private val allocationAdmission: () -> Boolean = ::admitDynamicAllocation
    private val conflictAnalyzer = SearchConflictAnalyzer(
        charge = { executionControls.cancellation.charge(it) },
        cancelled = cancellationRequested,
    )
    private var clauseExchange: SearchClauseExchange? = null
    private var importingPeerClause = false
    private var checks = 0L
    private var checksExhausted = false
    private var decisionsExhausted = false
    override var executionControls: SearchExecutionControls = executionControls
        private set

    /** Current shared decision level. */
    override val decisionLevel: Int get() = trail.decisionLevel
    internal fun decisionPrefix(root: Int): List<SearchDecision> = trail.decisionPrefix(root)

    internal fun premisePrefix(): SearchTrail.PremisePrefix = trail.premisePrefix()

    internal fun retainsPremise(prefix: SearchTrail.PremisePrefix): Boolean = trail.retains(prefix)

    internal fun canCiteFrom(prefix: SearchTrail.PremisePrefix, literal: Int): Boolean =
        trail.canCiteFrom(prefix, literal)

    override fun boolValue(variable: Int): Boolean? = trail.boolValue(variable)

    internal fun denseBoolLevelAndValueOrNull(): IntArray? = trail.denseLevelAndValueOrNull()

    internal fun booleansWithFalseDefault(count: Int): BooleanArray {
        val literals = trail.boolTrail
        // Other theories can assign auxiliary Booleans outside the prefix paid for by the caller.
        if (literals.size > count) return BooleanArray(count) { trail.rawBoolValue(it) == 1 }
        val values = BooleanArray(count)
        for (i in 0 until literals.size) {
            val literal = literals[i]
            val variable = Lit.variable(literal)
            if (variable < count && Lit.isPositive(literal)) values[variable] = true
        }
        return values
    }

    override fun registerAtom(positive: SearchTheoryDecision, negative: SearchTheoryDecision): SearchTheoryAtom? =
        if (cancelled()) null else atoms?.register(positive, negative, allocationAdmission)

    override fun allocateBoolean(): Int? {
        val variable = allocateBooleanRaw()
        return if (variable < 0) null else variable
    }

    internal fun allocateBooleanRaw(): Int {
        val registry = atoms ?: return -1
        if (cancelled() || !registry.canAllocateBoolean()) return -1
        if (!admitDynamicAllocation()) return -1
        return registry.allocateBooleanUnchecked()
    }

    private fun admitDynamicAllocation(): Boolean {
        executionControls.cancellation.charge(DYNAMIC_ATOM_ALLOCATION_WORK)
        return !cancelled()
    }

    override fun addLemma(lemma: SearchExplanation): ComponentResult {
        checkBindingCurrent()
        if (cancelled()) return ComponentResult.Indeterminate
        if (decisionLevel == 0) rootConflict?.let { return it }
        val raw = lemma.literals
        val clause = normalizeLemmaLiterals(raw) ?: return ComponentResult.Indeterminate
        if (clause === TAUTOLOGY_CLAUSE) return ComponentResult.Consistent
        if (clause.isEmpty()) {
            return ComponentResult.Conflict(SearchExplanation(IntArray(0))).also { recordRootConflict(it) }
        }
        val previous = activeComponent
        notePublication(previous)
        activeComponent = null
        val result = try {
            learning.addLemma(clause, learnedHost)
        } finally {
            activeComponent = previous
        }
        if (inLeafCheck && result is ComponentResult.Consistent && !clause.any(::isTrueLiteral)) {
            leafStateChanged = true
        }
        return noteRootConflict(result)
    }

    // Fast path for 1..3 literal Tseitin and theory clauses avoids temporary hash-set allocations.
    private fun normalizeLemmaLiterals(raw: IntArray): IntArray? = when (raw.size) {
        0 -> raw
        1 -> if (acceptsLiteral(raw[0])) raw else null
        2 -> {
            val l0 = raw[0]
            val l1 = raw[1]
            when {
                !acceptsLiteral(l0) || !acceptsLiteral(l1) -> null
                l0 == (l1 xor 1) -> TAUTOLOGY_CLAUSE
                l0 == l1 -> intArrayOf(l0)
                else -> raw
            }
        }
        3 -> {
            val l0 = raw[0]
            val l1 = raw[1]
            val l2 = raw[2]
            when {
                !acceptsLiteral(l0) || !acceptsLiteral(l1) || !acceptsLiteral(l2) -> null
                l0 == (l1 xor 1) || l0 == (l2 xor 1) || l1 == (l2 xor 1) -> TAUTOLOGY_CLAUSE
                l0 == l1 && l1 == l2 -> intArrayOf(l0)
                l0 == l1 || l0 == l2 -> intArrayOf(l1, l2)
                l1 == l2 -> intArrayOf(l0, l1)
                else -> raw
            }
        }
        else -> distinctLiterals(raw)
    }

    private fun distinctLiterals(raw: IntArray): IntArray? {
        val seen = IntHashSet(raw.size)
        val distinct = IntArrayList(raw.size)
        for (literal in raw) {
            if (!acceptsLiteral(literal)) return null
            if (seen.contains(literal xor 1)) return TAUTOLOGY_CLAUSE
            if (seen.add(literal)) distinct.add(literal)
        }
        return if (distinct.size == raw.size) raw else distinct.toIntArray()
    }

    override fun requestPropagation() {
        selfPublicationsPending = true
        if (retracting) owesPropagation = true
        if (inLeafCheck) leafStateChanged = true
    }

    internal fun unassignedLemmaLiteral(): Int {
        val literal = learning.unassignedPermanentLiteral(trail, cancellationRequested)
        if (literal == FlatLearnedClauseStore.PERMANENT_SCAN_CANCELLED) {
            requestCancellationPoll()
            return -1
        }
        return literal
    }

    internal fun theoryAlternativesForLiteral(literal: Int): List<SearchDecision>? {
        val registry = atoms ?: return null
        if (!registry.hasRegisteredTheoryAssertions) return null
        val positive = registry.assertion(literal) ?: return null
        val negative = registry.assertion(literal xor 1) ?: return null
        return listOf(SearchDecision.Theory(positive), SearchDecision.Theory(negative))
    }

    internal fun unassignedLemmaBranch(): List<SearchDecision>? {
        val literal = unassignedLemmaLiteral()
        if (literal < 0) return null
        return theoryAlternativesForLiteral(literal) ?: BooleanAlternatives(literal)
    }

    override fun atomLiteral(decision: SearchDecision): Int? = if (atoms == null) {
        (decision as? SearchDecision.Bool)?.literal
    } else {
        atoms.literal(decision)
    }

    private fun acceptsLiteral(literal: Int): Boolean = atoms?.accepts(literal) ?: true

    internal val hasDynamicBooleanNamespace: Boolean get() = atoms == null

    internal fun acceptsBooleanLiteral(literal: Int): Boolean = acceptsLiteral(literal)

    internal fun namedExplanation(explanation: SearchExplanation?): SearchExplanation? =
        if (atoms == null) explanation else explanation?.takeIf { it.literals.all(::acceptsLiteral) }

    override fun intLowerBound(variable: Int): Long? = trail.lower(variable)

    override fun intUpperBound(variable: Int): Long? = trail.upper(variable)

    override fun intLowerBoundPremise(variable: Int): SearchAtomPremise = trail.lowerPremise(variable)

    override fun intUpperBoundPremise(variable: Int): SearchAtomPremise = trail.upperPremise(variable)

    /** Clause-form reason for the current assignment of [variable], or null when it is a decision. */
    fun reasonFor(variable: Int): SearchExplanation? {
        trail.reasonFor(variable)?.let { return it }
        val reason = namedExplanation(learning.copyReason(variable)) ?: return null
        trail.retainReason(variable, reason)
        return reason
    }

    internal fun hasPeerPublications(owner: SearchComponent): Boolean =
        peerPublished || (solePublisher != null && solePublisher !== owner)

    private fun notePublication(publisher: SearchComponent?) {
        if (peerPublished) return
        if (publisher == null) {
            peerPublished = true
            return
        }
        val existing = solePublisher
        if (existing == null) {
            solePublisher = publisher
        } else if (existing !== publisher) {
            peerPublished = true
        }
    }

    internal fun supportsNativeBooleanAnalysis(variable: Int, owner: SearchComponent, booleanCount: Int): Boolean {
        val publisher = trail.publisherOf(variable)
        if (publisher != null && publisher !== owner) return false
        return reasonFor(variable)?.literals?.all { (it ushr 1) < booleanCount } != false
    }

    override fun imply(literal: Int, explanation: SearchExplanation): ComponentResult =
        assignImplied(literal, explanation)

    override fun publish(literal: Int): ComponentResult = assignImplied(literal, null)

    internal fun publishBoolFrom(source: SearchComponent, literal: Int): ComponentResult {
        val previous = activeComponent
        activeComponent = source
        val result = assignImplied(literal, null)
        activeComponent = previous
        return result
    }

    override fun publish(decision: SearchDecision): ComponentResult = when (decision) {
        is SearchDecision.Bool -> assignImplied(decision.literal, null)

        is SearchDecision.IntAtMost, is SearchDecision.IntAtLeast, is SearchDecision.IntEqual -> publishIntFact(
            decision,
        )

        is SearchDecision.Theory -> {
            if (decision.decision is RegisteredTheoryDecision) {
                val literal = atomLiteral(decision)
                if (literal == null) {
                    ComponentResult.Indeterminate
                } else {
                    assignImplied(
                        literal,
                        null,
                        publishedTheory = true,
                    )
                }
            } else {
                notePublication(activeComponent)
                trail.pendingAssertions.addDecision(decision, activeComponent)
                ComponentResult.Consistent
            }
        }
    }

    override fun publish(decision: SearchDecision, premise: SearchAtomPremise): ComponentResult = when (decision) {
        is SearchDecision.IntAtMost, is SearchDecision.IntAtLeast, is SearchDecision.IntEqual ->
            publishIntFact(decision, premise)

        else -> publish(decision)
    }

    // Imports a consequence the source already applied natively. The source is excluded from delivery so a
    // second native pin cannot create an extra private decision level.
    internal fun publishFrom(
        source: SearchComponent,
        decision: SearchDecision,
        premise: SearchAtomPremise = SearchAtomPremise.Unavailable,
    ): ComponentResult {
        val previous = activeComponent
        activeComponent = source
        val result = publish(decision, premise)
        activeComponent = previous
        return result
    }

    private fun assignImplied(
        literal: Int,
        explanation: SearchExplanation?,
        publishedTheory: Boolean = false,
    ): ComponentResult {
        if (!acceptsLiteral(literal)) return ComponentResult.Indeterminate
        val reason = namedExplanation(explanation)
        val variable = literal ushr 1
        val value = if (literal and 1 == 0) TRUE else FALSE
        return when (trail.rawBoolValue(variable)) {
            value -> ComponentResult.Consistent

            UNASSIGNED -> {
                if (inLeafCheck) leafStateChanged = true
                notePublication(activeComponent)
                assignBool(variable, value, if (publishedTheory) activeComponent else null)
                if (reason != null) {
                    trail.retainReason(variable, reason)
                } else {
                    activeComponent?.let { trail.retainPublisher(variable, it) }
                }
                if (!publishedTheory && singleComponent != null && singleComponent === activeComponent) {
                    // The sole component already applied its consequence. Keep the fixpoint signal
                    // without buffering a delivery that would only be skipped as a self-publication.
                    selfPublicationsPending = true
                } else {
                    trail.pendingAssertions.addBoolean(
                        trail.boolTrail.size - 1, if (publishedTheory) null else activeComponent,
                    )
                }
                ComponentResult.Consistent
            }

            else -> noteRootConflict(ComponentResult.Conflict(reason))
        }
    }

    override fun consumeCheck(): Boolean {
        if (checks++ >= maxChecks) {
            checksExhausted = true
            executionControls.reportStop(SearchStopCause.CheckAllowance)
            return false
        }
        return executionControls.consumeCheck()
    }

    internal fun workExhausted(): Boolean = executionControls.exhausted
    internal fun checkBudgetExhausted(): Boolean = checksExhausted
    internal fun decisionBudgetExhausted(): Boolean = decisionsExhausted

    internal fun markDecisionBudgetExhausted() {
        decisionsExhausted = true
        executionControls.reportStop(SearchStopCause.DecisionAllowance)
    }

    internal fun beginTraversal() {
        decisionsExhausted = false
        executionControls.beginTraversal()
    }

    private var controlsAttached = false
    private var initializationStarted = false

    internal fun attachExecutionControls(controls: SearchExecutionControls) {
        check(!controlsAttached) { "execution controls are attached once per search session" }
        check(!initializationStarted && checks == 0L && decisionLevel == 0) {
            "execution controls must be bound before search"
        }
        executionControls = controls
        controlsAttached = true
    }

    override fun cancelled(): Boolean = executionControls.cancellation()

    private var cancellationPollRequested = false

    override fun requestCancellationPoll() {
        cancellationPollRequested = true
    }

    internal fun consumeCancellationPollRequest(): Boolean = cancellationPollRequested.also {
        cancellationPollRequested = false
    }

    /** Attach an optional root-valid learned-clause exchange bridge to this session. */
    fun attachClauseExchange(exchange: SearchClauseExchange?) {
        clauseExchange = exchange
    }

    internal fun flushClauseExchange() {
        clauseExchange?.onPause()
    }

    internal fun exchangeClausesAtRoot() {
        val exchange = clauseExchange ?: return
        if (decisionLevel != 0 || bindingTop != 0 || cancelled()) return
        importingPeerClause = true
        try {
            exchange.onExchangeAtRoot { raw ->
                val distinct = if (raw.isEmpty()) null else distinctLiterals(raw)
                if (distinct == null || distinct === TAUTOLOGY_CLAUSE) return@onExchangeAtRoot
                peerPublished = true
                learning.learn(distinct, this)
            }
        } finally {
            importingPeerClause = false
        }
    }

    /** Initialize all components at the shared root. */
    fun initialize(): ComponentResult {
        initializationStarted = true
        rootConflict?.let { return it }
        val result = runComponents(components) { it.initialize(this) }
        if (result !is ComponentResult.Consistent) return noteRootConflict(result)
        exchangeClausesAtRoot()
        return propagate()
    }

    internal fun prepareInitialization(
        initialize: (SearchComponent, SearchContext) -> Iterator<ComponentResult?>,
    ): Iterator<ComponentResult?> = sequence {
        initializationStarted = true
        rootConflict?.let {
            yield(it)
            return@sequence
        }
        for (component in components) {
            val pending = initialize(component, this@SearchSession)
            var result: ComponentResult? = null
            while (result == null) {
                activeComponent = component
                try {
                    result = pending.next()
                } finally {
                    activeComponent = null
                }
                if (result == null) yield(null)
            }
            if (result !is ComponentResult.Consistent) {
                yield(noteRootConflict(recordConflict(component, result)))
                return@sequence
            }
        }
        exchangeClausesAtRoot()
        yield(propagate())
    }.iterator()

    /** Assert [decision], then run a shared propagation round. */
    fun push(decision: SearchDecision): ComponentResult {
        checkBindingCurrent()
        lastPushCreatedLevel = false
        rootConflict?.let { return it }
        if (!owesPropagation) return recordAndDispatch(decision)
        val settled = settleRetraction()
        if (settled !is ComponentResult.Consistent) return settled
        val result = recordAndDispatch(decision)
        // Settling may already have made the decision true, and the caller still has its subtree to search.
        if (result is ComponentResult.Consistent && !lastPushCreatedLevel) enterDecision(decision)
        return result
    }

    internal fun pushBoolean(literal: Int): ComponentResult {
        checkBindingCurrent()
        lastPushCreatedLevel = false
        rootConflict?.let { return it }
        if (!owesPropagation) return recordAndDispatchLiteral(literal, recorded = null)
        val settled = settleRetraction()
        if (settled !is ComponentResult.Consistent) return settled
        val result = recordAndDispatchLiteral(literal, recorded = null)
        // Settling may already have made the decision true, and the caller still has its subtree to search.
        if (result is ComponentResult.Consistent && !lastPushCreatedLevel) enterBooleanDecision(literal)
        return result
    }

    // A conflict here refutes the current level, so every decision below it answers the same.
    private fun settleRetraction(): ComponentResult {
        settledConflict?.let { return it }
        return propagate().also { if (it is ComponentResult.Conflict) settledConflict = it }
    }

    internal fun lastPushCreatedLevel(): Boolean = lastPushCreatedLevel

    // SearchRun enters an uncovered alternative that is already true at its parent so its subtree is searched.
    internal fun pushAlternative(decision: SearchDecision): ComponentResult {
        val result = push(decision)
        if (result is ComponentResult.Consistent && !lastPushCreatedLevel) enterDecision(decision)
        return result
    }

    internal fun pushBooleanAlternative(literal: Int): ComponentResult {
        val result = pushBoolean(literal)
        if (result is ComponentResult.Consistent && !lastPushCreatedLevel) enterBooleanDecision(literal)
        return result
    }

    internal val hasPendingPropagation: Boolean
        get() = trail.pendingAssertions.isNotEmpty() || selfPublicationsPending || owesPropagation ||
            learning.hasPendingWork(trail)

    private fun recordAndDispatch(decision: SearchDecision, recorded: SearchDecision = decision): ComponentResult {
        conflictResolver = null
        conflictOwner = null
        if (decision !is SearchDecision.Bool) return recordNonBoolean(decision, recorded)
        return recordAndDispatchLiteral(decision.literal, if (recorded === decision) null else recorded)
    }

    private fun recordAndDispatchLiteral(literal: Int, recorded: SearchDecision?): ComponentResult {
        conflictResolver = null
        conflictOwner = null
        if (!acceptsLiteral(literal)) return ComponentResult.Indeterminate
        val variable = literal ushr 1
        val value = if (literal and 1 == 0) TRUE else FALSE
        when (trail.rawBoolValue(variable)) {
            value -> return ComponentResult.Consistent
            UNASSIGNED -> Unit
            else -> return ComponentResult.Conflict()
        }
        if (recorded == null) enterBooleanDecision(literal) else enterDecision(recorded)
        assignBool(variable, value, source = null)
        return dispatchBooleanLiteral(literal)
    }

    private fun recordNonBoolean(decision: SearchDecision, recorded: SearchDecision): ComponentResult {
        if (atoms != null) {
            val bound = SearchIntegerBound.of(decision)
            if (bound != null) {
                if (cancelled()) return ComponentResult.Indeterminate
                val atom = registerAtom(bound, bound.complement())
                if (atom != null) return recordAndDispatch(SearchDecision.Theory(atom.positive), recorded)
                if (cancelled()) return ComponentResult.Indeterminate
            }
        }
        if (decision is SearchDecision.Theory && decision.decision is RegisteredTheoryDecision) {
            val literal = atomLiteral(decision) ?: return ComponentResult.Indeterminate
            return recordAndDispatchLiteral(literal, recorded)
        }
        var equalLower: RegisteredTheoryDecision? = null
        var equalUpper: RegisteredTheoryDecision? = null
        if (decision is SearchDecision.IntEqual && atoms != null) {
            if (cancelled()) return ComponentResult.Indeterminate
            equalLower = SearchIntegerBound.of(SearchDecision.IntAtLeast(decision.variable, decision.value))
                ?.let { registerAtom(it, it.complement())?.positive }
            if (cancelled()) return ComponentResult.Indeterminate
            equalUpper = SearchIntegerBound.of(SearchDecision.IntAtMost(decision.variable, decision.value))
                ?.let { registerAtom(it, it.complement())?.positive }
            if (cancelled()) return ComponentResult.Indeterminate
            if (equalLower != null && isFalseLiteral(equalLower.literal)) return ComponentResult.Conflict()
            if (equalUpper != null && isFalseLiteral(equalUpper.literal)) return ComponentResult.Conflict()
        }
        enterDecision(recorded)
        val result = when (decision) {
            is SearchDecision.IntEqual -> {
                val lowerPremise = assertedPremise(equalLower)
                val upperPremise = assertedPremise(equalUpper)
                trail.updateIntFact(decision, lowerPremise, this, upperPremise)
            }
            is SearchDecision.IntAtMost, is SearchDecision.IntAtLeast ->
                updateIntFact(decision, SearchAtomPremise.Unavailable)
            else -> ComponentResult.Consistent
        }
        if (result !is ComponentResult.Consistent) return result
        return dispatch(decision)
    }

    private fun enterDecision(decision: SearchDecision) {
        trail.enter(decision)
        lastPushCreatedLevel = true
    }

    private fun enterBooleanDecision(literal: Int) {
        trail.enterBool(literal)
        lastPushCreatedLevel = true
    }

    private fun dispatch(decision: SearchDecision): ComponentResult {
        val result = runComponents(assertionRecipients) { it.assert(decision, this) }
        if (result !is ComponentResult.Consistent) return result
        return propagate()
    }

    private fun dispatchBooleanLiteral(literal: Int): ComponentResult {
        val watches = booleanWatches
        val result = if (watches != null) {
            when {
                watches.usesByteMasks -> dispatchWatchedByte(literal, watches)
                watches.usesLongMasks -> dispatchWatchedLong(literal, watches)
                else -> dispatchWatchedWide(literal, watches)
            }
        } else {
            runComponents(assertionRecipients) { it.assertBoolean(literal, this) }
        }
        if (result !is ComponentResult.Consistent) return result
        return propagate()
    }

    private fun dispatchWatchedByte(literal: Int, watches: BooleanWatchIndex): ComponentResult {
        val variable = literal ushr 1
        var remaining = watches.byteMaskOf(variable)
        if (remaining == 0) return ComponentResult.Consistent
        val recipients = assertionRecipients
        val recipientCount = recipients.size
        while (remaining != 0) {
            val index = remaining.countTrailingZeroBits()
            val component = recipients[index]
            activeComponent = component
            val result = component.assertBoolean(literal, this)
            activeComponent = null
            if (result !is ComponentResult.Consistent) return recordConflict(component, result)
            val next = index + 1
            if (next >= recipientCount) break
            remaining = watches.byteMaskOf(variable) and (-1 shl next)
        }
        return ComponentResult.Consistent
    }

    private fun dispatchWatchedLong(literal: Int, watches: BooleanWatchIndex): ComponentResult {
        val variable = literal ushr 1
        var remaining = watches.longMaskOf(variable)
        if (remaining == 0L) return ComponentResult.Consistent
        val recipients = assertionRecipients
        val recipientCount = recipients.size
        while (remaining != 0L) {
            val index = remaining.countTrailingZeroBits()
            val component = recipients[index]
            activeComponent = component
            val result = component.assertBoolean(literal, this)
            activeComponent = null
            if (result !is ComponentResult.Consistent) return recordConflict(component, result)
            val next = index + 1
            if (next >= recipientCount) break
            remaining = watches.longMaskOf(variable) and (-1L shl next)
        }
        return ComponentResult.Consistent
    }

    private fun dispatchWatchedWide(literal: Int, watches: BooleanWatchIndex): ComponentResult {
        val variable = literal ushr 1
        if (!watches.isWatchedWide(variable)) return ComponentResult.Consistent
        val recipients = assertionRecipients
        for (index in recipients.indices) {
            if (!watches.isWatchedByWide(index, variable)) continue
            val component = recipients[index]
            activeComponent = component
            val result = component.assertBoolean(literal, this)
            activeComponent = null
            if (result !is ComponentResult.Consistent) return recordConflict(component, result)
        }
        return ComponentResult.Consistent
    }

    private fun assertedPremise(assertion: RegisteredTheoryDecision?): SearchAtomPremise {
        if (assertion == null) return SearchAtomPremise.Unavailable
        val variable = assertion.literal ushr 1
        val value = if (assertion.literal and 1 == 0) TRUE else FALSE
        if (trail.rawBoolValue(variable) == UNASSIGNED) assignBool(variable, value, source = null)
        return SearchAtomPremise.Asserted(SearchDecision.Theory(assertion))
    }

    internal fun observeUnassignments(listener: TrailUnassignListener?) {
        unassignListener = listener
    }

    internal fun registeredIntegerBound(literal: Int): SearchIntegerBound? =
        atoms?.assertion(literal)?.payload as? SearchIntegerBound

    /** Retract all decisions above [decisionLevel] in reverse trail order. */
    fun popTo(decisionLevel: Int) {
        retractTo(decisionLevel)
    }

    private fun retractTo(decisionLevel: Int) {
        if (decisionLevel == this.decisionLevel) return
        if (bindingTop > 0 && decisionLevel < bindingTop) bindingStale = true
        if (decisionLevel < queryRootLevel) queryRootLevel = decisionLevel
        trail.retractTo(decisionLevel, if (learning.hasReasons) learnedUnassignments else unassignListener)
        learning.onRetraction(trail.boolTrail.size, decisionLevel)
        owesPropagation = false
        settledConflict = null
        retracting = true
        try {
            singleComponent?.retract(decisionLevel) ?: components.forEach { it.retract(decisionLevel) }
        } finally {
            retracting = false
        }
    }

    private fun deliverPendingAssertions(): ComponentResult {
        val queue = trail.pendingAssertions
        val watches = booleanWatches
        while (queue.isNotEmpty()) {
            val pos = queue.headPosition
            val result = if (pos >= 0) {
                if (watches != null) {
                    when {
                        watches.usesByteMasks -> deliverIndexedByteRange(queue, watches)
                        watches.usesLongMasks -> deliverIndexedLongRange(queue, watches)
                        else -> deliverIndexedWideRange(queue, watches)
                    }
                } else {
                    deliverBooleanToRecipients(trail.boolTrail[pos], queue.headSource)
                }
            } else {
                deliverExplicitDecision(queue.headDecision, queue.headSource)
            }
            if (result !is ComponentResult.Consistent) return result
            if (pos < 0 || watches == null) queue.removeFirst()
        }
        return ComponentResult.Consistent
    }

    private fun deliverIndexedByteRange(queue: SearchAssertionQueue, watches: BooleanWatchIndex): ComponentResult {
        val sourceIndex = recipientIndexOf(queue.headSource)
        val keepMask = if (sourceIndex < 0) {
            BooleanWatchIndex.BYTE_WATCH_MASK
        } else {
            BooleanWatchIndex.BYTE_WATCH_MASK and (1 shl sourceIndex).inv()
        }
        val boolTrail = trail.boolTrail
        var pos = queue.headPosition
        while (true) {
            val end = queue.headEnd
            val masks = watches.byteMasks
            val limit = masks.size
            val sparse = watches.sparseMasks
            if (limit == 0 && sparse == null) {
                queue.popHead()
                return ComponentResult.Consistent
            }
            var mask = 0
            while (pos < end) {
                val variable = boolTrail[pos] ushr 1
                mask = if (variable < limit) {
                    masks[variable].toInt() and keepMask
                } else if (sparse != null) {
                    sparse.getOrDefault(variable, 0L).toInt() and keepMask
                } else {
                    0
                }
                if (mask != 0) break
                pos++
            }
            if (pos == end) {
                queue.popHead()
                return ComponentResult.Consistent
            }
            queue.advanceHeadPosition(pos)
            val result = deliverWatchedByteLiteral(queue, watches, boolTrail[pos], mask, keepMask)
            if (result !is ComponentResult.Consistent) return result
            pos++
            if (pos < queue.headEnd) {
                queue.advanceHeadPosition(pos)
            } else {
                queue.popHead()
                return ComponentResult.Consistent
            }
        }
    }

    private fun deliverWatchedByteLiteral(
        queue: SearchAssertionQueue,
        watches: BooleanWatchIndex,
        literal: Int,
        initialMask: Int,
        keepMask: Int,
    ): ComponentResult {
        val recipients = assertionRecipients
        val recipientCount = recipients.size
        val variable = literal ushr 1
        var next = queue.headNextComponent
        var remaining = if (next < recipientCount) initialMask and (-1 shl next) else 0
        while (remaining != 0) {
            val index = remaining.countTrailingZeroBits()
            val component = recipients[index]
            queue.headNextComponent = index
            activeComponent = component
            val result = component.assertBoolean(literal, this)
            activeComponent = null
            if (result !is ComponentResult.Consistent) {
                if (result is ComponentResult.Conflict) queue.removeFirst()
                return noteRootConflict(recordConflict(component, result))
            }
            next = index + 1
            queue.headNextComponent = next
            if (next >= recipientCount) break
            // Re-read the mask so a watch registered during delivery still observes this literal.
            remaining = (watches.byteMaskOf(variable) and keepMask) and (-1 shl next)
        }
        return ComponentResult.Consistent
    }

    private fun deliverIndexedLongRange(queue: SearchAssertionQueue, watches: BooleanWatchIndex): ComponentResult {
        val sourceIndex = recipientIndexOf(queue.headSource)
        val keepMask = if (sourceIndex < 0) -1L else (1L shl sourceIndex).inv()
        val boolTrail = trail.boolTrail
        var pos = queue.headPosition
        while (true) {
            val end = queue.headEnd
            val masks = watches.longMasks
            val limit = masks.size
            val sparse = watches.sparseMasks
            if (limit == 0 && sparse == null) {
                queue.popHead()
                return ComponentResult.Consistent
            }
            var mask = 0L
            while (pos < end) {
                val variable = boolTrail[pos] ushr 1
                mask = if (variable < limit) {
                    masks[variable] and keepMask
                } else if (sparse != null) {
                    sparse.getOrDefault(variable, 0L) and keepMask
                } else {
                    0L
                }
                if (mask != 0L) break
                pos++
            }
            if (pos == end) {
                queue.popHead()
                return ComponentResult.Consistent
            }
            queue.advanceHeadPosition(pos)
            val result = deliverWatchedLongLiteral(queue, watches, boolTrail[pos], mask, keepMask)
            if (result !is ComponentResult.Consistent) return result
            pos++
            if (pos < queue.headEnd) {
                queue.advanceHeadPosition(pos)
            } else {
                queue.popHead()
                return ComponentResult.Consistent
            }
        }
    }

    private fun deliverWatchedLongLiteral(
        queue: SearchAssertionQueue,
        watches: BooleanWatchIndex,
        literal: Int,
        initialMask: Long,
        keepMask: Long,
    ): ComponentResult {
        val recipients = assertionRecipients
        val recipientCount = recipients.size
        val variable = literal ushr 1
        var next = queue.headNextComponent
        var remaining = if (next < recipientCount) initialMask and (-1L shl next) else 0L
        while (remaining != 0L) {
            val index = remaining.countTrailingZeroBits()
            val component = recipients[index]
            queue.headNextComponent = index
            activeComponent = component
            val result = component.assertBoolean(literal, this)
            activeComponent = null
            if (result !is ComponentResult.Consistent) {
                if (result is ComponentResult.Conflict) queue.removeFirst()
                return noteRootConflict(recordConflict(component, result))
            }
            next = index + 1
            queue.headNextComponent = next
            if (next >= recipientCount) break
            remaining = (watches.longMaskOf(variable) and keepMask) and (-1L shl next)
        }
        return ComponentResult.Consistent
    }

    private fun deliverIndexedWideRange(queue: SearchAssertionQueue, watches: BooleanWatchIndex): ComponentResult {
        val sourceIndex = recipientIndexOf(queue.headSource)
        val boolTrail = trail.boolTrail
        var pos = queue.headPosition
        while (true) {
            val end = queue.headEnd
            if (watches.anyWatched?.size == 0) {
                queue.popHead()
                return ComponentResult.Consistent
            }
            while (pos < end) {
                val variable = boolTrail[pos] ushr 1
                if (watches.isWatchedByAnyOtherWide(variable, sourceIndex)) break
                pos++
            }
            if (pos == end) {
                queue.popHead()
                return ComponentResult.Consistent
            }
            queue.advanceHeadPosition(pos)
            val result = deliverWatchedWideLiteral(queue, watches, boolTrail[pos], sourceIndex)
            if (result !is ComponentResult.Consistent) return result
            pos++
            if (pos < queue.headEnd) {
                queue.advanceHeadPosition(pos)
            } else {
                queue.popHead()
                return ComponentResult.Consistent
            }
        }
    }

    private fun deliverWatchedWideLiteral(
        queue: SearchAssertionQueue,
        watches: BooleanWatchIndex,
        literal: Int,
        sourceIndex: Int,
    ): ComponentResult {
        val recipients = assertionRecipients
        val recipientCount = recipients.size
        val variable = literal ushr 1
        while (queue.headNextComponent < recipientCount) {
            val index = queue.headNextComponent
            if (index != sourceIndex && watches.isWatchedByWide(index, variable)) {
                val component = recipients[index]
                activeComponent = component
                val result = component.assertBoolean(literal, this)
                activeComponent = null
                if (result !is ComponentResult.Consistent) {
                    if (result is ComponentResult.Conflict) queue.removeFirst()
                    return noteRootConflict(recordConflict(component, result))
                }
            }
            queue.headNextComponent = index + 1
        }
        return ComponentResult.Consistent
    }

    private fun recipientIndexOf(component: SearchComponent?): Int {
        if (component == null) return -1
        val recipients = assertionRecipients
        for (index in recipients.indices) {
            if (recipients[index] === component) return index
        }
        return -1
    }

    private fun deliverExplicitDecision(decision: SearchDecision, source: SearchComponent?): ComponentResult {
        val registered = (decision as? SearchDecision.Theory)?.decision as? RegisteredTheoryDecision
        val integer = (registered?.payload as? SearchIntegerBound)?.decision()
        val asserted = if (integer != null) {
            val result = updateIntFact(integer, SearchAtomPremise.Asserted(decision))
            if (result !is ComponentResult.Consistent) {
                if (result is ComponentResult.Conflict) trail.pendingAssertions.removeFirst()
                return noteRootConflict(result)
            }
            integer
        } else {
            decision
        }
        return deliverToRecipients(asserted, source)
    }

    private fun deliverToRecipients(asserted: SearchDecision, source: SearchComponent?): ComponentResult {
        val queue = trail.pendingAssertions
        val recipients = assertionRecipients
        while (queue.headNextComponent < recipients.size) {
            val component = recipients[queue.headNextComponent]
            if (component !== source) {
                activeComponent = component
                val result = component.assert(asserted, this)
                activeComponent = null
                if (result !is ComponentResult.Consistent) {
                    if (result is ComponentResult.Conflict) queue.removeFirst()
                    return noteRootConflict(recordConflict(component, result))
                }
            }
            queue.headNextComponent++
        }
        return ComponentResult.Consistent
    }

    private fun deliverBooleanToRecipients(literal: Int, source: SearchComponent?): ComponentResult {
        val queue = trail.pendingAssertions
        val recipients = assertionRecipients
        while (queue.headNextComponent < recipients.size) {
            val component = recipients[queue.headNextComponent]
            if (component !== source) {
                activeComponent = component
                val result = component.assertBoolean(literal, this)
                activeComponent = null
                if (result !is ComponentResult.Consistent) {
                    if (result is ComponentResult.Conflict) queue.removeFirst()
                    return noteRootConflict(recordConflict(component, result))
                }
            }
            queue.headNextComponent++
        }
        return ComponentResult.Consistent
    }

    /** Run all components until each has observed the current shared state once. */
    fun propagate(): ComponentResult {
        checkBindingCurrent()
        rootConflict?.let { return it }
        while (true) {
            selfPublicationsPending = false
            if (trail.pendingAssertions.isNotEmpty()) {
                val delivered = deliverPendingAssertions()
                if (delivered !is ComponentResult.Consistent) return delivered
            }
            val learned = propagateLearnedClauses()
            if (learned !is ComponentResult.Consistent) return noteRootConflict(learned)
            if (trail.pendingAssertions.isNotEmpty()) continue
            val result = runComponents(components, stopOnPublication = true) { it.propagate(this) }
            if (result !is ComponentResult.Consistent) return noteRootConflict(result)
            if (trail.pendingAssertions.isEmpty() && !selfPublicationsPending) {
                owesPropagation = false
                return ComponentResult.Consistent
            }
        }
    }

    internal sealed interface LeafCheckResult {
        data class Check(val result: ComponentCheck) : LeafCheckResult
        data object Rebranch : LeafCheckResult
    }

    /** Complete the candidate leaf, preserving unknown rather than treating it as infeasible. */
    fun check(): ComponentCheck {
        while (true) {
            when (val outcome = checkForRun()) {
                is LeafCheckResult.Check -> return outcome.result
                LeafCheckResult.Rebranch -> {
                    val literal = learning.unassignedPermanentLiteral(trail, cancellationRequested)
                    if (literal >= 0 || literal == FlatLearnedClauseStore.PERMANENT_SCAN_CANCELLED) {
                        return ComponentCheck.Indeterminate
                    }
                }
            }
        }
    }

    internal fun checkForRun(): LeafCheckResult {
        conflictResolver = null
        conflictOwner = null
        rootConflict?.let { return LeafCheckResult.Check(ComponentCheck.Infeasible(it.explanation)) }
        if (trail.pendingAssertions.isNotEmpty() || selfPublicationsPending) {
            return propagateAtLeaf()
        }
        inLeafCheck = true
        leafStateChanged = false
        try {
            for (component in components) {
                activeComponent = component
                val result = try {
                    component.check(this)
                } finally {
                    activeComponent = null
                }
                when (result) {
                    ComponentCheck.Feasible -> {
                        if (leafStateChanged) {
                            inLeafCheck = false
                            return propagateAtLeaf()
                        }
                    }

                    is ComponentCheck.Infeasible -> return LeafCheckResult.Check(result)

                    ComponentCheck.Paused -> return LeafCheckResult.Check(result)

                    ComponentCheck.Indeterminate -> {
                        reportRepresentationDecline()
                        return LeafCheckResult.Check(result)
                    }
                }
            }
        } finally {
            inLeafCheck = false
        }
        val literal = learning.unassignedPermanentLiteral(trail, cancellationRequested)
        if (literal == FlatLearnedClauseStore.PERMANENT_SCAN_CANCELLED) {
            return LeafCheckResult.Check(ComponentCheck.Indeterminate)
        }
        if (literal >= 0) return LeafCheckResult.Rebranch
        return LeafCheckResult.Check(ComponentCheck.Feasible)
    }

    private fun propagateAtLeaf(): LeafCheckResult {
        val propagated = propagate()
        return if (propagated == ComponentResult.Consistent) LeafCheckResult.Rebranch
        else LeafCheckResult.Check(propagated.toCheck())
    }

    internal fun conflictResolution(): SearchConflictResolution? {
        val resolver = conflictResolver ?: return null
        conflictResolver = null
        conflictOwner = null
        return resolver.resolveConflict(this)
    }

    internal val hasPeerComponents: Boolean
        get() = components.size > 1

    internal val hasNativeConflictResolver: Boolean
        get() = conflictResolver?.prefersNativeConflictAnalysis == true

    internal val explanationIsOwnedElsewhere: Boolean
        get() = conflictOwner?.retainsOwnExplanations == true

    // First-UIP analysis of a falsified component explanation (Zhang, Madigan, Moskewicz and Malik,
    // "Efficient Conflict Driven Learning in a Boolean Satisfiability Solver", ICCAD 2001,
    // https://doi.org/10.1109/ICCAD.2001.968634).
    internal fun explainedConflict(explanation: SearchExplanation?): SearchConflictResolution? {
        val raw = namedExplanation(explanation)?.literals ?: return null
        return when (val outcome = conflictAnalyzer.analyze(raw, trail, bindingTop, ::reasonOf)) {
            SearchConflictAnalyzer.Outcome.Invalid -> null
            SearchConflictAnalyzer.Outcome.Stopped -> {
                requestCancellationPoll()
                null
            }
            SearchConflictAnalyzer.Outcome.Exhausted -> {
                if (raw.isNotEmpty()) recordQueryRootConflict(SearchExplanation(IntArray(0)))
                recordRootConflict(ComponentResult.Conflict(SearchExplanation(IntArray(0))))
                SearchConflictResolution.Exhausted
            }
            is SearchConflictAnalyzer.Outcome.Unasserting -> retainUnasserting(outcome.clause)
            is SearchConflictAnalyzer.Outcome.Asserting -> {
                learning.onConflict(asserting = true)
                SearchConflictResolution.Backjump(
                    ExplainedLearnedConflict(SearchExplanation(outcome.clause), outcome.backjump, outcome.levels),
                )
            }
        }
    }

    // A non-asserting resolvent still holds under the root, so it is kept; the caller backtracks
    // chronologically, which cannot loop the way a non-asserting backjump would.
    private fun retainUnasserting(clause: IntArray): SearchConflictResolution {
        learning.onConflict(asserting = false)
        learn(SearchExplanation(clause))
        return SearchConflictResolution.Chronological
    }

    internal fun isFalseLiteral(literal: Int): Boolean = trail.isFalseLiteral(literal)

    // A component-supplied reason is retained so a second resolution through the literal does not rebuild it.
    internal fun reasonOf(variable: Int, implied: Int): SearchExplanation? {
        reasonFor(variable)?.let {
            learning.onReasonUsed(variable, this)
            return it
        }
        val published = namedExplanation(trail.publisherOf(variable)?.reasonFor(implied)) ?: return null
        if (implied !in published.literals) return null
        trail.retainReason(variable, published)
        return published
    }

    private var coordinateOwners: Map<SearchComponent, SearchCoordinateOwnership>? = null

    internal fun restrictCoordinateContributions(owners: Map<SearchComponent, SearchCoordinateOwnership>) {
        check(!initializationStarted) { "coordinate ownership is bound before initialization" }
        check(coordinateOwners == null) { "coordinate ownership is bound once" }
        coordinateOwners = owners.toMap()
    }

    /** Assemble a complete model from the active components at the current shared level. */
    fun model(): AssembledSearchModel {
        val values = LinkedHashMap<TypedSearchValueKey<*>, Any>()
        val model = object : SearchModel {
            override fun <V : Any> contribute(key: TypedSearchValueKey<V>, value: V) {
                val assigned = key is SearchBoolValue && trail.boolValue(key.variable) != null
                check(!assigned && key !in values) { "duplicate model contribution for $key" }
                values[key] = key.capture(value)
            }
        }
        singleComponent?.contributeModel(model, this) ?: coordinateOwners?.let { owners ->
            components.forEach { component ->
                component.contributeModel(owners[component]?.model(model) ?: model, this)
            }
        } ?: components.forEach { it.contributeModel(model, this) }
        return AssembledSearchModel(values, trail.boolTrail.toIntArray())
    }

    internal fun branchAlternatives(kind: SearchBranchKind? = null): List<SearchDecision>? {
        singleComponent?.let { component ->
            proposalAlternatives(component, kind)?.let { return it }
        } ?: components.forEach { component ->
            proposalAlternatives(component, kind)?.let { return it }
        }
        for (brancher in branchers) proposalAlternatives(brancher, kind)?.let { return it }
        for (proposal in proposals) {
            if (kind == null || proposal.branchKind == kind) proposal.nextBranch(this)?.let { return it }
        }
        return null
    }

    private fun proposalAlternatives(component: SearchComponent, kind: SearchBranchKind?): List<SearchDecision>? {
        if (component is SearchBrancher) {
            if (kind == null || ((component as? SearchBranchProposal)?.branchKind ?: SearchBranchKind.Finite) == kind) {
                return component.nextBranch(this)
            }
        } else if (component is SearchBranchProposal && (kind == null || component.branchKind == kind)) {
            return component.nextBranch(this)
        }
        return null
    }

    /** Return to root, notify components, and propagate retained learned clauses. */
    fun restart(): ComponentResult = restartAt(0)

    internal fun restartAt(decisionLevel: Int): ComponentResult {
        popTo(decisionLevel)
        learning.onRestart(cancellationRequested) { executionControls.cancellation.charge(it) }
        if (decisionLevel == 0 && bindingTop == 0) {
            exchangeClausesAtRoot()
        }
        singleComponent?.onRestart(this) ?: components.forEach { it.onRestart(this) }
        return propagate()
    }

    internal fun recordQueryRootConflict(explanation: SearchExplanation?) {
        if (explanation != null) queryRootConflict = explanation
    }

    /**
     * Solve under temporary Boolean [assumptions], retracting cleanly back to decision level zero
     * before returning while retaining learned clauses and theory lemmas across queries.
     *
     * On unsatisfiability, extracts a sound subset of [assumptions] by resolving the refutation
     * conflict backwards to the assumption decisions.
     */
    fun solveWithAssumptions(
        assumptions: IntArray,
        numBoolVars: Int = 0,
        params: SearchSolveParams = SearchSolveParams(),
        candidateHints: SearchCandidateHints = SearchCandidateHints.None,
        booleanBranching: BooleanBranching = BooleanBranching.SourceOrder(numBoolVars),
        observer: SearchRunObserver = SearchRunObserver.None,
        decisionBudget: SearchDecisionBudget = SearchDecisionBudget.Unlimited,
    ): AssumptionSearchResult = openAssumptionQuery(
        assumptions, numBoolVars, params, candidateHints, booleanBranching, observer, decisionBudget,
    ).use { it.next() } ?: AssumptionSearchResult.Indeterminate

    // The resumable form of [solveWithAssumptions]: it can also stop before a decision and go on later.
    internal fun openAssumptionQuery(
        assumptions: IntArray,
        numBoolVars: Int = 0,
        params: SearchSolveParams = SearchSolveParams(),
        candidateHints: SearchCandidateHints = SearchCandidateHints.None,
        booleanBranching: BooleanBranching = BooleanBranching.SourceOrder(numBoolVars),
        observer: SearchRunObserver = SearchRunObserver.None,
        decisionBudget: SearchDecisionBudget = SearchDecisionBudget.Unlimited,
        pauseBeforeDecision: () -> Boolean = { false },
    ): AssumptionQuery = AssumptionQuery(this, assumptions) {
        openConditionedRun(
            numBoolVars = numBoolVars,
            params = params,
            booleanBranching = booleanBranching,
            candidateHints = candidateHints,
            observer = observer,
            decisionBudget = decisionBudget,
        ).also { it.pauseBeforeDecision = pauseBeforeDecision }
    }

    /** Verdict surface over [solve] for callers that use only Boolean decisions. */
    fun solveBoolean(numBoolVars: Int): BooleanSearchResult = when (val result = solve(numBoolVars)) {
        is SearchResult.Satisfied -> BooleanSearchResult.Satisfied(result.model)
        SearchResult.Exhausted -> BooleanSearchResult.Exhausted
        SearchResult.Indeterminate -> BooleanSearchResult.Indeterminate
    }

    /**
     * Drive Boolean and component-provided decisions through one shared search loop.
     *
     * Boolean variables are split first, then a [SearchBrancher] may split its remaining local state. A
     * component with no branch decides its residual in [SearchComponent.check]. [candidateHints] only
     * order the sides of a Boolean split. A heuristic [booleanBranching] is also passed as [observer].
     */
    fun solve(
        numBoolVars: Int,
        params: SearchSolveParams = SearchSolveParams(),
        candidateHints: SearchCandidateHints = SearchCandidateHints.None,
        booleanBranching: BooleanBranching = BooleanBranching.SourceOrder(numBoolVars),
        observer: SearchRunObserver = SearchRunObserver.None,
    ): SearchResult {
        val run = openRun(
            numBoolVars,
            params,
            booleanBranching = booleanBranching,
            observer = observer,
            candidateHints = candidateHints,
        )
        return when (val event = run.next()) {
            is SearchRunEvent.Satisfied -> SearchResult.Satisfied(event.model)
            SearchRunEvent.Exhausted -> SearchResult.Exhausted
            SearchRunEvent.Paused -> SearchResult.Indeterminate
            is SearchRunEvent.Indeterminate -> SearchResult.Indeterminate
        }
    }

    /** Open a resumable traversal over the shared component set, choosing branches by [branchSelection]. */
    fun openRun(
        numBoolVars: Int,
        params: SearchSolveParams = SearchSolveParams(),
        booleanBranching: BooleanBranching = BooleanBranching.SourceOrder(numBoolVars),
        decisionBudget: SearchDecisionBudget = SearchDecisionBudget.Unlimited,
        observer: SearchRunObserver = SearchRunObserver.None,
        modelContinuation: SearchModelContinuation = SearchModelContinuation.Chronological,
        modelPolicy: SearchModelPolicy = SearchModelPolicy.SurfaceAll,
        nodePolicy: SearchNodePolicy = SearchNodePolicy.ExpandAll,
        lifecycle: SearchRunLifecycle = SearchRunLifecycle.None,
        candidateHints: SearchCandidateHints = SearchCandidateHints.None,
        branchSelection: SearchBranchSelection = SearchBranchSelection.Default,
    ): SearchRun = openRunAt(
        numBoolVars, params, booleanBranching, decisionBudget, observer,
        modelContinuation, modelPolicy, nodePolicy, lifecycle, candidateHints, branchSelection, 0,
    )

    internal fun openConditionedRun(
        numBoolVars: Int,
        params: SearchSolveParams = SearchSolveParams(),
        nodePolicy: SearchNodePolicy = SearchNodePolicy.ExpandAll,
        booleanBranching: BooleanBranching = BooleanBranching.SourceOrder(numBoolVars),
        candidateHints: SearchCandidateHints = SearchCandidateHints.None,
        observer: SearchRunObserver = SearchRunObserver.None,
        branchSelection: SearchBranchSelection = SearchBranchSelection.Default,
        decisionBudget: SearchDecisionBudget = SearchDecisionBudget.Unlimited,
    ): SearchRun = openRunAt(
        numBoolVars, params, booleanBranching, decisionBudget,
        observer, SearchModelContinuation.Chronological, SearchModelPolicy.SurfaceAll,
        nodePolicy, SearchRunLifecycle.None, candidateHints, branchSelection, decisionLevel,
    )

    private fun openRunAt(
        numBoolVars: Int,
        params: SearchSolveParams,
        booleanBranching: BooleanBranching,
        decisionBudget: SearchDecisionBudget,
        observer: SearchRunObserver,
        modelContinuation: SearchModelContinuation,
        modelPolicy: SearchModelPolicy,
        nodePolicy: SearchNodePolicy,
        lifecycle: SearchRunLifecycle,
        candidateHints: SearchCandidateHints,
        branchSelection: SearchBranchSelection,
        minimumDecisionLevel: Int,
    ): SearchRun {
        require(atoms == null || numBoolVars in 0..atoms.sourceBooleanCount) {
            "Boolean traversal must stay within the reserved source namespace"
        }
        require(minimumDecisionLevel in 0..decisionLevel) { "run scope must already be asserted" }
        require(minimumDecisionLevel == 0 || modelContinuation == SearchModelContinuation.Chronological) {
            "scoped runs require chronological model continuation"
        }
        beginTraversal()
        val listener: TrailUnassignListener? = when (booleanBranching) {
            is HeuristicBooleanBranching -> TrailUnassignListener(booleanBranching::onUnassignValue)
            is SearchUnassignListener -> TrailUnassignListener { variable, _ -> booleanBranching.onUnassign(variable) }
            else -> null
        }
        val tracksDynamic = (booleanBranching as? HeuristicBooleanBranching)?.tracksDynamicAtoms == true
        observeUnassignments(
            if (atoms != null && listener != null && !tracksDynamic) {
                TrailUnassignListener { variable, value ->
                    if (variable < numBoolVars) listener.onUnassign(variable, value)
                }
            } else {
                listener
            },
        )
        return SearchRun(
            this,
            params,
            booleanBranching.preferring(candidateHints),
            decisionBudget,
            observer,
            modelContinuation,
            modelPolicy,
            nodePolicy,
            lifecycle,
            branchSelection,
            minimumDecisionLevel,
        )
    }

    internal fun openRun(
        numBoolVars: Int,
        policy: SearchTraversalPolicy,
        minimumDecisionLevel: Int = 0,
    ): SearchRun = openRunAt(
        numBoolVars = numBoolVars,
        params = policy.solveParams,
        booleanBranching = policy.booleanBranching,
        decisionBudget = policy.decisionBudget,
        observer = policy.observer,
        modelContinuation = policy.modelContinuation,
        modelPolicy = policy.modelPolicy,
        nodePolicy = policy.nodePolicy,
        lifecycle = policy.lifecycle,
        candidateHints = policy.candidateHints,
        branchSelection = policy.branchSelection,
        minimumDecisionLevel = minimumDecisionLevel,
    ).also {
        it.pauseBeforeDecision = policy.pauseBeforeDecision
        it.restartBeforeBranch = policy.restartBeforeBranch
    }

    internal fun recordModelBlockAtRoot(model: AssembledSearchModel): ComponentResult {
        popTo(0)
        rootConflict?.let { return it }
        val result = runComponents(components) {
            if (it is SearchModelBlocker) it.blockModel(model, this) else ComponentResult.Consistent
        }
        return if (result !is ComponentResult.Consistent) noteRootConflict(result) else ComponentResult.Consistent
    }

    /** Number of sound clause-form explanations retained by the shared Boolean engine. */
    val learnedClauseCount: Int get() = learning.size

    // Distinct learned clauses with literal block distance at most two.
    internal val glueClauseCount: Long get() = learning.glueClauses

    internal val rootFixedCount: Int get() = trail.rootFixedCount
    internal val trailSize: Int get() = trail.size

    internal fun learnedLifecycle(): Map<String, Long> = learning.lifecycle.snapshot()

    /** Snapshot learned-clause telemetry for a completed open-theory solve. */
    fun learnedClauseStats(): OpenTheoryClauseStats = learning.snapshot()

    internal fun releaseLearning() {
        clauseExchange?.onClose()
        learning.release()
        trail.releaseLearning()
        conflictAnalyzer.release()
    }

    /** Retain a sound clause-form explanation for subsequent propagation. */
    fun learn(explanation: SearchExplanation?) {
        val literals = namedExplanation(explanation)?.literals ?: return
        learn(literals)
    }

    private fun learn(literals: IntArray) {
        checkBindingCurrent()
        if (literals.isEmpty()) {
            recordRootConflict(ComponentResult.Conflict(SearchExplanation(IntArray(0))))
            return
        }
        if (bindingTop == 0) {
            val lbd = learning.learn(literals, this)
            if (lbd >= 0 && !importingPeerClause) {
                clauseExchange?.onLearnedClause(literals, lbd)
            }
            return
        }
        // A clause satisfied at or below the binding top holds for the whole binding and teaches nothing under it.
        for (literal in literals) {
            if (isTrueLiteral(literal) && levelOf(literal) <= bindingTop) return
        }
        learning.learn(withoutBindingFacts(literals), this)
    }

    // The shared level of the repair binding in force: facts at or below it are the binding's, so conflict analysis
    // drops them, and every clause learned meanwhile holds only under the binding. Zero outside a binding.
    internal var bindingTop = 0
        private set

    // Set when a retraction removes a binding level while the scope is still open. Analysis would then drop literals
    // that are not binding facts, so nothing may propagate, assert or learn until the scope ends.
    private var bindingStale = false

    private fun checkBindingCurrent() {
        check(!bindingStale) { "a retraction removed the binding while its scope was open" }
    }

    internal fun beginBindingScope() {
        check(bindingTop == 0 && decisionLevel > 0)
        bindingTop = decisionLevel
        learning.beginBindingScope()
    }

    // The caller has already retracted to below the binding top, so no clause learned under it is a reason.
    internal fun endBindingScope() {
        if (bindingTop == 0) return
        check(decisionLevel < bindingTop)
        bindingTop = 0
        bindingStale = false
        learning.endBindingScope()
    }

    private fun withoutBindingFacts(clause: IntArray): IntArray {
        if (bindingTop == 0) return clause
        var kept = 0
        for (literal in clause) if (!isFalseLiteral(literal) || levelOf(literal) > bindingTop) kept++
        if (kept == clause.size) return clause
        val out = IntArray(kept)
        kept = 0
        for (literal in clause) if (!isFalseLiteral(literal) || levelOf(literal) > bindingTop) out[kept++] = literal
        return out
    }

    private fun isTrueLiteral(literal: Int): Boolean {
        val value = boolValue(literal ushr 1) ?: return false
        return value == (literal and 1 == 0)
    }

    private inline fun forEachComponent(targets: List<SearchComponent>, action: (SearchComponent) -> Unit) {
        when {
            singleComponent != null && targets === components -> action(singleComponent)
            targets is RandomAccess -> for (index in targets.indices) action(targets[index])
            else -> targets.forEach(action)
        }
    }

    private inline fun runComponents(
        targets: List<SearchComponent>,
        stopOnPublication: Boolean = false,
        call: (SearchComponent) -> ComponentResult,
    ): ComponentResult {
        forEachComponent(targets) { component ->
            activeComponent = component
            val result = call(component)
            activeComponent = null
            if (result !is ComponentResult.Consistent) return recordConflict(component, result)
            if (stopOnPublication && (trail.pendingAssertions.isNotEmpty() || selfPublicationsPending)) {
                return ComponentResult.Consistent
            }
        }
        return ComponentResult.Consistent
    }

    private fun reportRepresentationDecline() {
        if (!cancelled() && executionControls.stopCause == null) {
            executionControls.reportStop(SearchStopCause.RepresentationDecline)
        }
    }

    private fun recordConflict(component: SearchComponent, result: ComponentResult): ComponentResult {
        if (result == ComponentResult.Indeterminate) reportRepresentationDecline()
        if (result is ComponentResult.Conflict) {
            conflictResolver = component as? SearchConflictResolver
            conflictOwner = component
        }
        return result
    }

    private fun propagateLearnedClauses(): ComponentResult {
        conflictOwner = null
        val stop = executionControls.cancellation
        val bounded = !stop.workScheduled && stop.stopPolling != null
        return learning.propagate(learnedHost, trail, bounded, cancellationRequested)
    }

    override fun truth(literal: Int): Boolean? = trail.truth(literal)

    override fun levelOf(literal: Int): Int = trail.levelOf(literal)

    override fun implied(clause: Int, literal: Int): ComponentResult =
        applyImplication(clause, literal, fromWatch = false)

    private fun applyImplication(clause: Int, literal: Int, fromWatch: Boolean): ComponentResult {
        val unassigned = trail.rawBoolValue(literal ushr 1) == UNASSIGNED
        val result = if (fromWatch && activeComponent == null && unassigned) {
            // Charge at propagation so the work budget is independent of when a reason is read.
            learning.chargeExplanation(clause)
            assignImplied(literal, null)
        } else {
            imply(literal, learning.explanationOf(clause))
        }
        if (unassigned && result is ComponentResult.Consistent) learning.implied(clause, literal)
        return result
    }

    override fun conflicted(clause: Int): ComponentResult {
        learning.consumed(clause)
        return ComponentResult.Conflict(learning.explanationOf(clause))
    }

    private fun assignBool(variable: Int, value: Int, source: SearchComponent?) {
        trail.assignBool(variable, value, source, atoms)
    }

    private fun publishIntFact(
        decision: SearchDecision,
        premise: SearchAtomPremise = SearchAtomPremise.Unavailable,
    ): ComponentResult {
        notePublication(activeComponent)
        return noteRootConflict(trail.publishIntFact(decision, premise, this, activeComponent))
    }

    private fun updateIntFact(
        decision: SearchDecision,
        premise: SearchAtomPremise = SearchAtomPremise.Unavailable,
    ): ComponentResult = trail.updateIntFact(decision, premise, this)

    private companion object {
        const val UNASSIGNED = -1
        const val FALSE = 0
        const val TRUE = 1
        val TAUTOLOGY_CLAUSE = intArrayOf(-1)
    }
}
