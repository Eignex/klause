package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi

/**
 * Stable Boolean names for complementary immutable payloads in one source-root search session.
 *
 * [sourceBooleanCount] reserves every existing Boolean id, including currently unused ids. No new
 * source Booleans may be introduced afterward. A changed source model or root requires a new session
 * and registry; retracts, restarts and physical theory epochs with identical source meaning do not.
 */
class SearchAtomRegistry(
    /** Number of pre-existing source Boolean variables. */
    val sourceBooleanCount: Int,
    private val maxAtoms: Int = Int.MAX_VALUE / 2,
) {
    private val names = HashMap<SearchTheoryDecision, RegisteredTheoryDecision>()
    private val assertions = ArrayList<RegisteredTheoryDecision?>()
    private var dynamicBooleanCount = 0
    private var attached = false

    internal var hasRegisteredTheoryAssertions: Boolean = false
        private set

    /** Total Boolean variable count in this session's namespace, including dynamic allocations. */
    val booleanCount: Int get() = sourceBooleanCount + dynamicBooleanCount

    init {
        require(sourceBooleanCount in 0..MAX_BOOLEAN_COUNT)
        require(maxAtoms in 0..Int.MAX_VALUE / 2)
    }

    @InternalKlauseApi
    fun attach() {
        check(!attached) { "an atom registry belongs to exactly one search session" }
        attached = true
    }

    @InternalKlauseApi
    fun register(
        positive: SearchTheoryDecision,
        negative: SearchTheoryDecision,
        admitAllocation: () -> Boolean = { true },
    ): SearchTheoryAtom? {
        if (positive is RegisteredTheoryDecision || negative is RegisteredTheoryDecision ||
            positive == negative
        ) {
            return null
        }
        val previous = names[positive]
        if (previous != null) {
            val complement = assertions[(previous.literal xor 1) - sourceBooleanCount * 2]
            return if (complement != null && complement.payload == negative) {
                SearchTheoryAtom(previous, complement)
            } else null
        }
        if (negative in names || dynamicBooleanCount >= maxAtoms) return null
        val variable = sourceBooleanCount.toLong() + dynamicBooleanCount
        if (variable >= MAX_BOOLEAN_COUNT || !admitAllocation()) return null
        val targetSlotCount = dynamicBooleanCount * 2
        while (assertions.size < targetSlotCount) assertions.add(null)
        val literal = variable.toInt() shl 1
        val first = RegisteredTheoryDecision(positive, literal, this)
        val second = RegisteredTheoryDecision(negative, literal xor 1, this)
        names[positive] = first
        names[negative] = second
        assertions.add(first)
        assertions.add(second)
        dynamicBooleanCount++
        hasRegisteredTheoryAssertions = true
        return SearchTheoryAtom(first, second)
    }

    @InternalKlauseApi
    fun allocateBoolean(admitAllocation: () -> Boolean = { true }): Int? {
        if (!canAllocateBoolean() || !admitAllocation()) return null
        return allocateBooleanUnchecked()
    }

    internal fun canAllocateBoolean(): Boolean =
        dynamicBooleanCount < maxAtoms && sourceBooleanCount.toLong() + dynamicBooleanCount < MAX_BOOLEAN_COUNT

    internal fun allocateBooleanUnchecked(): Int {
        val variable = sourceBooleanCount + dynamicBooleanCount
        dynamicBooleanCount++
        return variable
    }

    @InternalKlauseApi
    fun accepts(literal: Int): Boolean = literal >= 0 &&
        (literal ushr 1).toLong() < sourceBooleanCount.toLong() + dynamicBooleanCount

    @InternalKlauseApi
    fun assertion(literal: Int): RegisteredTheoryDecision? {
        if (!hasRegisteredTheoryAssertions) return null
        val index = literal.toLong() - sourceBooleanCount.toLong() * 2
        return if (index in 0 until assertions.size.toLong()) assertions[index.toInt()] else null
    }

    @InternalKlauseApi
    fun literal(decision: SearchDecision): Int? = when (decision) {
        is SearchDecision.Bool -> decision.literal.takeIf(::accepts)

        is SearchDecision.Theory -> (decision.decision as? RegisteredTheoryDecision)
            ?.takeIf { it.owner === this }?.literal

        else -> SearchIntegerBound.of(decision)?.let { names[it]?.literal }
    }

    private companion object {
        const val MAX_BOOLEAN_COUNT = 1 shl 30
    }
}

/** An owner-bound assertion delivered inside [SearchDecision.Theory] alongside its Boolean name. */
class RegisteredTheoryDecision internal constructor(
    /** Immutable theory-native assertion, interpreted by its owning component. */
    val payload: SearchTheoryDecision,
    /** Encoded literal valid only in the originating source-root session. */
    val literal: Int,
    @InternalKlauseApi
    val owner: SearchAtomRegistry,
) : SearchTheoryDecision

/** An exhaustive exclusive pair; both alternatives use the shared Boolean trail and clause learning. */
class SearchTheoryAtom internal constructor(
    /** First registered assertion. */
    val positive: RegisteredTheoryDecision,
    /** Its exact complement. */
    val negative: RegisteredTheoryDecision,
) {
    /** Theory alternatives for [SearchBrancher.nextBranch]. */
    fun alternatives(): List<SearchDecision> = listOf(SearchDecision.Theory(positive), SearchDecision.Theory(negative))
}

/** Source antecedents for a component-proved deduction; every leaf must be nameable and active. */
sealed interface SearchAtomPremise {
    /** A source Boolean or owner-bound theory assertion. */
    data class Asserted(
        /** The asserted source fact whose Boolean witness must be active. */
        val decision: SearchDecision,
    ) : SearchAtomPremise

    /** All premises of an independently justified intermediate deduction. Empty means a root axiom. */
    class All private constructor(
        premises: List<SearchAtomPremise>?,
        internal val prefix: SearchTrail.PremisePrefix?,
        private var rebuild: ((SearchSession, SearchPremiseReplayBudget) -> SearchAtomPremise?)?,
    ) : SearchAtomPremise {
        internal var retained = premises
            private set

        constructor(premises: List<SearchAtomPremise>) : this(premises.toList(), null, null)

        @InternalKlauseApi
        constructor(first: SearchAtomPremise, second: SearchAtomPremise) :
            this(listOf(first, second), null, null)

        @InternalKlauseApi
        constructor(
            prefix: SearchTrail.PremisePrefix,
            rebuild: (SearchSession, SearchPremiseReplayBudget) -> SearchAtomPremise?,
        ) : this(null, prefix, rebuild)

        @InternalKlauseApi
        val premises: List<SearchAtomPremise> get() = retained.orEmpty()

        internal fun build(session: SearchSession, budget: SearchPremiseReplayBudget): List<SearchAtomPremise>? {
            if (budget.remaining <= 0) return null
            val proof = rebuild?.invoke(session, budget) ?: return null
            if (proof === Unavailable) return null
            return if (proof is All && proof.prefix == null) proof.premises else listOf(proof)
        }

        internal fun retain(resolved: List<SearchAtomPremise>) {
            retained = resolved
            rebuild = null
        }
    }

    /** A missing witness invalidates the entire explanation. */
    data object Unavailable : SearchAtomPremise
}

@InternalKlauseApi
class SearchPremiseReplayBudget(var remaining: Int) {
    // Whether the publication's historical state no longer reproduces the replayed bound.
    var historyLost = false
        private set

    fun visit(): Boolean {
        if (remaining <= 0) return false
        remaining--
        return true
    }

    // A replay that declines for want of allowance spends the rest, so its reader can tell the allowance stopped it.
    fun exhaust(): Nothing? {
        remaining = 0
        return null
    }

    fun lostHistory(): Nothing? {
        historyLost = true
        return null
    }
}

/**
 * Expand exact source antecedents to a clause, or decline without omitting any premise.
 *
 * The component must prove that [premise] implies [conclusion] (or contradiction when null) under the
 * immutable root. This function checks names and current assertion truth, not the arithmetic proof.
 * Shared conjunctions are expanded once. [maxNodes] bounds visited references, including repeats, and
 * the resulting literal count.
 */
fun SearchContext.explainAtoms(
    premise: SearchAtomPremise,
    conclusion: SearchDecision? = null,
    maxNodes: Int = DEFAULT_ATOM_EXPLANATION_NODES,
): SearchExplanation? {
    if (maxNodes <= 0) return null
    val literals = LinkedHashSet<Int>()
    if (conclusion != null) literals.add(atomLiteral(conclusion) ?: return null)
    if (visitAtomPremises(premise, maxNodes) { literals.add(it) } != AtomPremiseVisit.Complete) return null
    if (literals.size > maxNodes) return null
    return SearchExplanation(literals.toIntArray())
}

@InternalKlauseApi
fun SearchContext.canExplainAtoms(
    premise: SearchAtomPremise,
    maxNodes: Int = DEFAULT_ATOM_EXPLANATION_NODES,
): Boolean =
    visitAtomPremises(premise, maxNodes) {} == AtomPremiseVisit.Complete

// Why an atom premise expansion stopped; [Complete] names every premise.
@InternalKlauseApi
enum class AtomPremiseVisit {
    Complete,
    Limit,
    Unavailable,
    Uncited,
    ReplayOwner,
    ReplayOrder,
    ReplayHistory,
    ReplayBuild,
    Cancelled
}

@InternalKlauseApi
fun SearchContext.atomPremiseVisit(
    premise: SearchAtomPremise,
    maxNodes: Int = DEFAULT_ATOM_EXPLANATION_NODES,
): AtomPremiseVisit =
    visitAtomPremises(premise, maxNodes) {}

private inline fun SearchContext.visitAtomPremises(
    premise: SearchAtomPremise,
    maxNodes: Int,
    literal: (Int) -> Unit,
): AtomPremiseVisit {
    if (maxNodes <= 0) return AtomPremiseVisit.Limit
    when (premise) {
        is SearchAtomPremise.Asserted -> {
            val active = atomLiteral(premise.decision) ?: return AtomPremiseVisit.Uncited
            if (boolValue(active ushr 1) != (active and 1 == 0)) return AtomPremiseVisit.Uncited
            literal(active xor 1)
            return AtomPremiseVisit.Complete
        }

        is SearchAtomPremise.All -> if (premise.prefix == null && premise.premises.isEmpty()) {
            return AtomPremiseVisit.Complete
        }
        SearchAtomPremise.Unavailable -> return AtomPremiseVisit.Unavailable
    }
    val pending = ArrayDeque<SearchAtomPremise>()
    pending.add(premise)
    var pendingOrigins: ArrayDeque<SearchTrail.PremisePrefix?>? = null
    var reconstructed: MutableMap<SearchAtomPremise.All, List<SearchAtomPremise>>? = null
    val search = this as? SearchSession
    val expanded = HashSet<SearchAtomPremise.All>()
    var expandedUnder: HashSet<Pair<SearchAtomPremise.All, SearchTrail.PremisePrefix>>? = null
    var remaining = maxNodes
    while (pending.isNotEmpty()) {
        if (remaining-- <= 0) return AtomPremiseVisit.Limit
        val origin = pendingOrigins?.removeLast()
        if (origin != null && search?.cancelled() != false) return AtomPremiseVisit.Cancelled
        when (val current = pending.removeLast()) {
            is SearchAtomPremise.Asserted -> {
                val active = atomLiteral(current.decision) ?: return AtomPremiseVisit.Uncited
                if (boolValue(active ushr 1) != (active and 1 == 0)) return AtomPremiseVisit.Uncited
                if (origin != null && search?.canCiteFrom(origin, active) != true) return AtomPremiseVisit.Uncited
                literal(active xor 1)
            }

            is SearchAtomPremise.All -> {
                if (origin == null && !expanded.add(current)) continue
                // Citation checks depend only on the node and its replay prefix, so one visit per pair decides them.
                if (origin != null) {
                    val seen = expandedUnder ?: HashSet<Pair<SearchAtomPremise.All, SearchTrail.PremisePrefix>>()
                        .also { expandedUnder = it }
                    if (!seen.add(current to origin)) continue
                }
                val prefix = current.prefix
                val childOrigin = prefix ?: origin
                val children = if (prefix == null) current.premises else {
                    if (search == null) return AtomPremiseVisit.ReplayOwner
                    if (search.cancelled()) return AtomPremiseVisit.Cancelled
                    if (!search.retainsPremise(prefix)) return AtomPremiseVisit.ReplayOwner
                    // A replay can use earlier publications, including on the same Boolean prefix.
                    if (origin != null && (prefix.serial >= origin.serial || prefix.pins > origin.pins)) {
                        return AtomPremiseVisit.ReplayOrder
                    }
                    val budget = SearchPremiseReplayBudget(PREMISE_REPLAY_VISITS)
                    val rebuilt = current.retained ?: reconstructed?.get(current) ?: run {
                        val terms = current.build(search, budget)
                            ?: return when {
                                budget.remaining <= 0 -> AtomPremiseVisit.Limit
                                budget.historyLost -> AtomPremiseVisit.ReplayHistory
                                else -> AtomPremiseVisit.ReplayBuild
                            }
                        val unsettled = reconstructed ?: HashMap<SearchAtomPremise.All, List<SearchAtomPremise>>()
                            .also { reconstructed = it }
                        unsettled[current] = terms
                        terms
                    }
                    if (pendingOrigins == null) {
                        pendingOrigins = ArrayDeque<SearchTrail.PremisePrefix?>(pending.size).apply {
                            repeat(pending.size) { addLast(null) }
                        }
                    }
                    rebuilt
                }
                if (children.size > remaining - pending.size) return AtomPremiseVisit.Limit
                pending.addAll(children)
                pendingOrigins?.let { origins -> repeat(children.size) { origins.addLast(childOrigin) } }
            }

            SearchAtomPremise.Unavailable -> return AtomPremiseVisit.Unavailable
        }
    }
    // Historical validation can reject a currently stronger premise that disappears after backtracking.
    reconstructed?.forEach { (replay, terms) -> replay.retain(terms) }
    return AtomPremiseVisit.Complete
}
