package com.eignex.klause.solver.search

import com.eignex.klause.stats.OpenTheoryClauseStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.DynamicBits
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

    private var watchedBooleans: DynamicBits? = null

    // Only a fixed installation where every recipient registers its watches can skip delivery.
    internal fun indexBooleanWatches(vararg recipients: SearchComponent): DynamicBits {
        check(assertionRecipients.size == recipients.size)
        check(recipients.indices.all { recipients[it] === assertionRecipients[it] })
        check(!initializationStarted && watchedBooleans == null)
        return DynamicBits().also { watchedBooleans = it }
    }

    private val singleComponent = this.components.singleOrNull()
    private val trail = SearchTrail()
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
    private var lastQueryRootConflict: SearchExplanation? = null
    private var lastPushCreatedLevel = false

    // True from a retraction in which a component asked for propagation until that propagation is complete. Whatever it
    // derives holds at the level returned to, so it is recorded there and not at the next decision, whose own
    // retraction would undo it for good.
    internal var owesPropagation = false
        private set
    private var retracting = false
    private var settledConflict: ComponentResult.Conflict? = null
    private var unassignListener: TrailUnassignListener? = null
    private val learnedUnassignments = TrailUnassignListener { variable, value ->
        learning.unassigned(variable)
        unassignListener?.onUnassign(variable, value)
    }
    private val conflictAnalyzer = SearchConflictAnalyzer()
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

    override fun registerAtom(positive: SearchTheoryDecision, negative: SearchTheoryDecision): SearchTheoryAtom? =
        if (cancelled()) null else atoms?.register(positive, negative, ::admitDynamicAllocation)

    override fun allocateBoolean(): Int? {
        return allocateBooleanOrElse { return null }
    }

    internal inline fun allocateBooleanOrElse(unavailable: () -> Nothing): Int {
        if (cancelled()) unavailable()
        val registry = atoms ?: unavailable()
        return registry.allocateBoolean({ admitDynamicAllocation() }, unavailable)
    }

    private fun admitDynamicAllocation(): Boolean {
        executionControls.cancellation.charge(DYNAMIC_ATOM_ALLOCATION_WORK)
        return !cancelled()
    }

    override fun addLemma(lemma: SearchExplanation): ComponentResult {
        checkBindingCurrent()
        if (cancelled()) return ComponentResult.Indeterminate
        val raw = lemma.literals
        val clause = normalizeLemmaLiterals(raw) ?: return ComponentResult.Indeterminate
        if (clause === TAUTOLOGY_CLAUSE) return ComponentResult.Consistent
        if (clause.isEmpty()) return ComponentResult.Conflict(SearchExplanation(IntArray(0)))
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
        return result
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

    internal fun unassignedLemmaBranch(): List<SearchDecision>? {
        val literal = learning.unassignedPermanentLiteral(this, ::cancelled)
        if (literal == FlatLearnedClauseStore.PERMANENT_SCAN_CANCELLED) {
            requestCancellationPoll()
            return null
        }
        if (literal < 0) return null
        val positive = atoms?.assertion(literal)
        val negative = atoms?.assertion(literal xor 1)
        return if (positive != null && negative != null) {
            listOf(SearchDecision.Theory(positive), SearchDecision.Theory(negative))
        } else {
            BooleanAlternatives(literal)
        }
    }

    override fun atomLiteral(decision: SearchDecision): Int? = if (atoms == null) {
        (decision as? SearchDecision.Bool)?.literal
    } else {
        atoms.literal(decision)
    }

    private fun acceptsLiteral(literal: Int): Boolean = atoms?.accepts(literal) ?: true

    internal val hasDynamicBooleanNamespace: Boolean get() = atoms == null

    internal fun acceptsBooleanLiteral(literal: Int): Boolean = acceptsLiteral(literal)

    private fun namedExplanation(explanation: SearchExplanation?): SearchExplanation? =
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
                trail.pendingAssertions.addLast(PendingSearchAssertion(decision, activeComponent))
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

            else -> ComponentResult.Conflict(reason)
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
        val result = runComponents(components) { it.initialize(this) }
        if (result !is ComponentResult.Consistent) return result
        exchangeClausesAtRoot()
        return propagate()
    }

    internal fun prepareInitialization(
        initialize: (SearchComponent, SearchContext) -> Iterator<ComponentResult?>,
    ): Iterator<ComponentResult?> = sequence {
        initializationStarted = true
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
                yield(recordConflict(component, result))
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
        if (!owesPropagation) return recordAndDispatch(decision)
        val settled = settleRetraction()
        if (settled !is ComponentResult.Consistent) return settled
        val result = recordAndDispatch(decision)
        // Settling may already have made the decision true, and the caller still has its subtree to search.
        if (result is ComponentResult.Consistent && !lastPushCreatedLevel) enterDecision(decision)
        return result
    }

    // A conflict here refutes the current level, so every decision below it answers the same.
    private fun settleRetraction(): ComponentResult {
        settledConflict?.let { return it }
        return propagate().also { if (it is ComponentResult.Conflict) settledConflict = it }
    }

    internal fun lastPushCreatedLevel(): Boolean = lastPushCreatedLevel

    private fun recordAndDispatch(decision: SearchDecision): ComponentResult {
        conflictResolver = null
        conflictOwner = null
        if (decision !is SearchDecision.Bool) return recordNonBoolean(decision)
        if (!acceptsLiteral(decision.literal)) return ComponentResult.Indeterminate
        val variable = decision.literal ushr 1
        val value = if (decision.literal and 1 == 0) TRUE else FALSE
        when (trail.rawBoolValue(variable)) {
            value -> return ComponentResult.Consistent
            UNASSIGNED -> Unit
            else -> return ComponentResult.Conflict()
        }
        enterDecision(decision)
        assignBool(variable, value, source = null)
        return dispatch(decision)
    }

    private fun recordNonBoolean(decision: SearchDecision): ComponentResult {
        if (atoms != null) {
            val bound = SearchIntegerBound.of(decision)
            if (bound != null) {
                if (cancelled()) return ComponentResult.Indeterminate
                val atom = registerAtom(bound, bound.complement())
                if (atom != null) return recordAndDispatch(SearchDecision.Theory(atom.positive))
                if (cancelled()) return ComponentResult.Indeterminate
            }
        }
        if (decision is SearchDecision.Theory && decision.decision is RegisteredTheoryDecision) {
            val literal = atomLiteral(decision) ?: return ComponentResult.Indeterminate
            return recordAndDispatch(SearchDecision.Bool(literal))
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
        enterDecision(decision)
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

    private fun dispatch(decision: SearchDecision): ComponentResult {
        val result = runComponents(assertionRecipients) { it.assert(decision, this) }
        if (result !is ComponentResult.Consistent) return result
        return propagate()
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

    /** Retract all decisions above [decisionLevel] in reverse trail order. */
    fun popTo(decisionLevel: Int) {
        retractTo(decisionLevel)
    }

    private fun retractTo(decisionLevel: Int) {
        if (decisionLevel == this.decisionLevel) return
        if (bindingTop > 0 && decisionLevel < bindingTop) bindingStale = true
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

    private fun pendingDecision(pending: PendingSearchAssertion): SearchDecision? {
        if (pending.position < 0) return checkNotNull(pending.decision)
        val literal = trail.boolTrail[pending.position]
        // A watch can be registered after the assignment was queued.
        val watches = watchedBooleans
        val variable = literal ushr 1
        if (watches != null && (variable >= watches.size || !watches[variable])) return null
        return pending.decision ?: SearchDecision.Bool(literal).also { pending.decision = it }
    }

    /** Run all components until each has observed the current shared state once. */
    fun propagate(): ComponentResult {
        checkBindingCurrent()
        while (true) {
            selfPublicationsPending = false
            while (trail.pendingAssertions.isNotEmpty()) {
                val pending = trail.pendingAssertions.first()
                val decision = pendingDecision(pending)
                if (decision == null) {
                    trail.pendingAssertions.removeFirst()
                    continue
                }
                val registered = (decision as? SearchDecision.Theory)?.decision as? RegisteredTheoryDecision
                val integer = (registered?.payload as? SearchIntegerBound)?.decision()
                val asserted = integer ?: decision
                if (integer != null) {
                    val result = updateIntFact(integer, SearchAtomPremise.Asserted(decision))
                    if (result !is ComponentResult.Consistent) {
                        if (result is ComponentResult.Conflict) trail.pendingAssertions.removeFirst()
                        return result
                    }
                }
                while (pending.nextComponent < assertionRecipients.size) {
                    val component = assertionRecipients[pending.nextComponent]
                    if (component !== pending.source) {
                        activeComponent = component
                        val result = component.assert(asserted, this)
                        activeComponent = null
                        if (result !is ComponentResult.Consistent) {
                            if (result is ComponentResult.Conflict) trail.pendingAssertions.removeFirst()
                            return recordConflict(component, result)
                        }
                    }
                    pending.nextComponent++
                }
                trail.pendingAssertions.removeFirst()
            }
            val learned = propagateLearnedClauses()
            if (learned !is ComponentResult.Consistent) return learned
            if (trail.pendingAssertions.isNotEmpty()) continue
            val result = runComponents(components, stopOnPublication = true) { it.propagate(this) }
            if (result !is ComponentResult.Consistent) return result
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
                    val literal = learning.unassignedPermanentLiteral(this, ::cancelled)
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
        val literal = learning.unassignedPermanentLiteral(this, ::cancelled)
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
            SearchConflictAnalyzer.Outcome.Exhausted -> {
                if (raw.isNotEmpty()) recordQueryRootConflict(SearchExplanation(IntArray(0)))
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
    private fun reasonOf(variable: Int, implied: Int): SearchExplanation? {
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
        learning.onRestart(::cancelled) { executionControls.cancellation.charge(1L) }
        if (decisionLevel == 0 && bindingTop == 0) {
            exchangeClausesAtRoot()
        }
        singleComponent?.onRestart(this) ?: components.forEach { it.onRestart(this) }
        return propagate()
    }

    internal fun recordQueryRootConflict(explanation: SearchExplanation?) {
        if (explanation != null) lastQueryRootConflict = explanation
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
    ): AssumptionSearchResult {
        check(bindingTop == 0) { "assumption solving requires no active repair binding" }
        var clauseToLearnAtRoot: IntArray? = null

        fun refuted(coreClause: IntArray?, fallback: () -> IntArray): AssumptionSearchResult {
            if (coreClause == null) {
                return if (cancelled()) AssumptionSearchResult.Indeterminate
                else AssumptionSearchResult.Unsatisfiable(fallback())
            }
            clauseToLearnAtRoot = coreClause
            return AssumptionSearchResult.Unsatisfiable(IntArray(coreClause.size) { coreClause[it] xor 1 })
        }

        val result: AssumptionSearchResult = try {
            popTo(0)
            when (propagate()) {
                ComponentResult.Consistent -> Unit
                is ComponentResult.Conflict -> return AssumptionSearchResult.Unsatisfiable(IntArray(0))
                ComponentResult.Indeterminate -> return AssumptionSearchResult.Indeterminate
            }
            val pushedAssumptions = IntArrayList(assumptions.size)
            val assumptionSet = IntHashSet()
            for (lit in assumptions) assumptionSet.add(lit)
            for (index in assumptions.indices) {
                if ((index and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return AssumptionSearchResult.Indeterminate
                val lit = assumptions[index]
                if (!acceptsLiteral(lit)) return AssumptionSearchResult.Indeterminate
                val cur = boolValue(lit ushr 1)
                val positive = (lit and 1) == 0
                if (cur == positive) continue
                if (cur != null) {
                    val level = trail.levelOf(lit)
                    if (level == 0) {
                        return AssumptionSearchResult.Unsatisfiable(intArrayOf(lit))
                    }
                    if ((lit xor 1) in assumptionSet) {
                        return AssumptionSearchResult.Unsatisfiable(intArrayOf(lit xor 1, lit))
                    }
                    return refuted(explainContradictedAssumption(lit, pushedAssumptions, assumptionSet)) {
                        pushedAssumptions.toIntArray() + lit
                    }
                }
                when (val pushed = push(SearchDecision.Bool(lit))) {
                    ComponentResult.Consistent -> {
                        if (lastPushCreatedLevel) pushedAssumptions.add(lit)
                    }

                    ComponentResult.Indeterminate -> return AssumptionSearchResult.Indeterminate

                    is ComponentResult.Conflict -> {
                        if (lastPushCreatedLevel) pushedAssumptions.add(lit)
                        val coreClause = extractAssumptionCoreClause(
                            pushed.explanation,
                            pushedAssumptions,
                            assumptionSet,
                            protectedLiteral = -1,
                        )
                        return refuted(coreClause) { pushedAssumptions.toIntArray() }
                    }
                }
            }
            val assumptionLevel = decisionLevel
            lastQueryRootConflict = null
            val run = openConditionedRun(
                numBoolVars = numBoolVars,
                params = params,
                booleanBranching = booleanBranching,
                candidateHints = candidateHints,
                observer = observer,
                decisionBudget = decisionBudget,
            )
            when (val event = run.next()) {
                is SearchRunEvent.Satisfied -> AssumptionSearchResult.Satisfied(event.model)
                SearchRunEvent.Paused, is SearchRunEvent.Indeterminate -> AssumptionSearchResult.Indeterminate
                SearchRunEvent.Exhausted -> {
                    val rootConflict = lastQueryRootConflict
                    val coreClause = if (rootConflict != null && decisionLevel == assumptionLevel) {
                        extractAssumptionCoreClause(
                            rootConflict,
                            pushedAssumptions,
                            assumptionSet,
                            protectedLiteral = -1,
                        )
                    } else {
                        null
                    }
                    refuted(coreClause) { pushedAssumptions.toIntArray() }
                }
            }
        } finally {
            lastQueryRootConflict = null
            popTo(0)
            clauseToLearnAtRoot?.let { learned ->
                if (learned.isNotEmpty()) learn(SearchExplanation(learned))
            }
        }
        return result
    }

    private fun explainContradictedAssumption(
        contradicted: Int,
        pushedAssumptions: IntArrayList,
        assumptionSet: IntHashSet,
    ): IntArray? {
        val reason = reasonOf(contradicted ushr 1, contradicted xor 1) ?: return null
        return extractAssumptionCoreClause(
            explanation = reason,
            pushedAssumptions = pushedAssumptions,
            assumptionSet = assumptionSet,
            protectedLiteral = contradicted xor 1,
        )
    }

    private fun extractAssumptionCoreClause(
        explanation: SearchExplanation?,
        pushedAssumptions: IntArrayList,
        assumptionSet: IntHashSet,
        protectedLiteral: Int,
    ): IntArray? {
        val raw = namedExplanation(explanation)?.literals ?: return null
        val pushedVars = IntHashSet(pushedAssumptions.size)
        for (i in 0 until pushedAssumptions.size) {
            if ((i and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return null
            pushedVars.add(pushedAssumptions[i] ushr 1)
        }
        val clause = IntHashSet(raw.size)
        var toResolve = 0
        for (i in raw.indices) {
            if ((i and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return null
            val added = addCoreLiteral(raw[i], protectedLiteral, clause, pushedVars)
            if (added < 0) return null
            toResolve += added
        }
        if (toResolve > 0 && decisionLevel > 0) {
            val boolTrail = trail.boolTrail
            var steps = 0
            for (position in boolTrail.size - 1 downTo trail.levelStart(1)) {
                if ((steps++ and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return null
                val assignedLit = boolTrail[position]
                val falsified = assignedLit xor 1
                if (falsified == protectedLiteral || !clause.contains(falsified)) continue
                val variable = assignedLit ushr 1
                if (variable in pushedVars) continue
                val reason = reasonOf(variable, assignedLit) ?: return null
                val delta = resolveCoreLiteral(clause, reason.literals, falsified, protectedLiteral, pushedVars)
                if (delta == Int.MIN_VALUE) return null
                toResolve += delta
                if (toResolve == 0) break
            }
        }
        if (toResolve != 0) return null
        return materializeCoreClause(clause, pushedAssumptions, assumptionSet, protectedLiteral, pushedVars)
    }

    // Returns 1 for a new unresolved non-assumption literal, 0 when skipped or already present, or -1 if invalid.
    private fun addCoreLiteral(
        literal: Int,
        protectedLiteral: Int,
        clause: IntHashSet,
        pushedVars: IntHashSet,
    ): Int {
        if (literal == protectedLiteral) {
            if (clause.contains(literal xor 1)) return -1
            clause.add(literal)
            return 0
        }
        if (!isFalseLiteral(literal)) return -1
        if (levelOf(literal) == 0) return 0
        if (clause.contains(literal xor 1)) return -1
        return if (clause.add(literal) && (literal ushr 1) !in pushedVars) 1 else 0
    }

    // Resolves [pivot] out of [clause] using [reason]; returns the net unresolved-count delta or Int.MIN_VALUE.
    private fun resolveCoreLiteral(
        clause: IntHashSet,
        reason: IntArray,
        pivot: Int,
        protectedLiteral: Int,
        pushedVars: IntHashSet,
    ): Int {
        val complement = pivot xor 1
        var hasComplement = false
        var delta = -1
        clause.remove(pivot)
        for (i in reason.indices) {
            if ((i and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return Int.MIN_VALUE
            val literal = reason[i]
            if (literal == complement) {
                hasComplement = true
                continue
            }
            if (literal == pivot) return Int.MIN_VALUE
            val added = addCoreLiteral(literal, protectedLiteral, clause, pushedVars)
            if (added < 0) return Int.MIN_VALUE
            delta += added
        }
        return if (hasComplement) delta else Int.MIN_VALUE
    }

    private fun materializeCoreClause(
        clause: IntHashSet,
        pushedAssumptions: IntArrayList,
        assumptionSet: IntHashSet,
        protectedLiteral: Int,
        pushedVars: IntHashSet,
    ): IntArray? {
        val out = IntArrayList(clause.size)
        for (i in 0 until pushedAssumptions.size) {
            if ((i and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return null
            val negated = pushedAssumptions[i] xor 1
            if (clause.contains(negated)) out.add(negated)
        }
        if (protectedLiteral >= 0 && clause.contains(protectedLiteral) && (protectedLiteral ushr 1) !in pushedVars) {
            if ((protectedLiteral xor 1) !in assumptionSet) return null
            out.add(protectedLiteral)
        }
        return if (out.size == clause.size) out.toIntArray() else null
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

    internal fun blockModelAtRoot(model: AssembledSearchModel): ComponentResult {
        popTo(0)
        val result = runComponents(components) {
            if (it is SearchModelBlocker) it.blockModel(model, this) else ComponentResult.Consistent
        }
        if (result !is ComponentResult.Consistent) return result
        return propagate()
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
        if (executionControls.stopCause == null) executionControls.reportStop(SearchStopCause.RepresentationDecline)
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
        return learning.propagate(learnedHost, trail, bounded, ::cancelled)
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
        return trail.publishIntFact(decision, premise, this, activeComponent)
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
