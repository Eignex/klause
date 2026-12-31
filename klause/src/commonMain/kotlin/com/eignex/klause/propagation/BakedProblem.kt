package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.objective.MutableObjectiveBound
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.ir.BooleanSourceLayout
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.ir.defaultIrSemantics
import com.eignex.klause.projection.FactorProjectionOwner
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.Bits
import kotlin.time.Duration
import kotlin.time.TimeSource

/**
 * A `Problem` whose root deductions are established by propagation or presolve, and the only type that owns finite
 * search domains: [rootIntDomain] carries the root-propagation fold for every integer column. Produced only by
 * `Problem.bake` or the presolve pipeline, so handing an un-baked model to a solver is a compile error.
 *
 * A finite domain here may be narrower than the column's `Problem.intBounds`, and its endpoints may have
 * been invented to close a side the source left open. Consumers reasoning about the model rather than
 * enumerating its values read the bounds; consumers that search read the domains.
 */
class BakedProblem internal constructor(
    numBoolVars: Int,
    numIntVars: Int,
    intDomains: Array<IntDomain>,
    factors: Array<Factor>,
    seedDeductions: PropagationResult = PropagationResult.Implied.EMPTY,
    impliedFactorMask: BooleanArray? = null,
    hasSymmetryBreaking: Boolean = false,
    numRealVars: Int = 0,
    realLower: DoubleArray = emptyDoubleArray(),
    realUpper: DoubleArray = emptyDoubleArray(),
    openIntLo: BooleanArray? = null,
    openIntHi: BooleanArray? = null,
    packedOpenIntLo: Bits? = null,
    packedOpenIntHi: Bits? = null,
    modelBounds: IntBounds? = null,
    internal val cancellation: ExecutionControl = ExecutionControl.Never,
    internal val alreadyFolded: Boolean = false,
    settings: ProblemSettings = ProblemSettings(),
    internal val projectionProviders: FactorProjectionProviders? = null,
    private val projectionSelection: ((Problem) -> PreparedFactorProjections)? = null,
    semantics: EffectiveSourceSemantics = defaultIrSemantics,
    // A materialized root can carry the result of declaration intersection with its domains.
    rootDomainRefutation: Boolean? = null,
    trustedRootDeductions: PropagationResult? = null,
    trustedRootBakeComplete: Boolean = trustedRootDeductions != null,
    // Also backs the source declarations, so a narrowing the fold proves lands in one place. The fold rewrites
    // what every reader of this projection sees, so it needs an array of its own. Only a caller handing over
    // already-folded domains keeps the array's identity, which lets a per-firing presolve view share the
    // session's live domains, so nothing outside the fold may write through it.
    internal val foldedIntDomains: Array<IntDomain> = if (alreadyFolded) {
        intDomains
    } else {
        Array(intDomains.size) { intDomains[it].withStorage(settings.storage) }
    },
    skipFactorValidation: Boolean = false,
    booleanLayout: BooleanSourceLayout? = null,
) : Problem(
    settings = settings,
    semantics = semantics,
    numBoolVars = numBoolVars,
    numIntVars = numIntVars,
    declaredIntDomains = SourceIntDomains.ofDomains(
        domains = foldedIntDomains,
        shared = true,
        openLo = openIntLo,
        openHi = openIntHi,
        packedOpenLo = packedOpenIntLo,
        packedOpenHi = packedOpenIntHi,
        modelBounds = modelBounds,
    ),
    factors = factors,
    impliedFactorMask = impliedFactorMask,
    hasSymmetryBreaking = hasSymmetryBreaking,
    numRealVars = numRealVars,
    realLower = realLower,
    realUpper = realUpper,
    skipFactorValidation = skipFactorValidation,
    sourceLayout = booleanLayout,
), FactorProjectionOwner {
    override val isBakedFiniteProjection: Boolean get() = true

    // Only public calls use document ids. Nested searches, including counting cells, share the compact root.
    internal val compactRoot: BakedProblem by lazy {
        if (sourceLayout == null) this else overSameColumns(
            this, rootIntDomainsInPlace, factors,
            trustedRootDeductions = rootDeductions,
            trustedRootBakeComplete = rootBakeComplete,
            projectionSelection = factorProjections?.let { it::projectedOnSameFactors },
        )
    }

    /** The projection selection retained by this finite model, when present. */
    val attachedProjections: Any? get() = factorProjections

    @InternalKlauseApi
    override val factorProjections: PreparedFactorProjections? by lazy {
        projectionSelection?.invoke(this) ?: projectionProviders?.prepare(this)
    }

    internal val rootDomainsRefuted: Boolean = rootDomainRefutation
        ?: (hasEmptyRealDomain() || (!alreadyFolded && modelBounds != null && intersectRootDomains()))

    private fun intersectRootDomains(): Boolean {
        val reader = RootIntDomainReader(this)
        for (variable in foldedIntDomains.indices) foldedIntDomains[variable] = reader.domain(variable)
        return reader.refuted
    }

    private var rootDeductionsSettled: Boolean = false

    private val rootBakeResult: RootBakeOutcome = when {
        rootDomainsRefuted -> RootBakeOutcome(PropagationResult.Unsat(), complete = true)
        trustedRootDeductions != null -> RootBakeOutcome(trustedRootDeductions, complete = trustedRootBakeComplete)
        else -> rootBakeOutcome(this, seedDeductions, cancellation)
    }

    internal val rootDeductions: PropagationResult get() = rootBakeResult.result

    internal val rootBakeComplete: Boolean get() = rootBakeResult.complete

    internal val settledRootDeductions: PropagationResult?
        get() = if (rootDeductionsSettled) rootDeductions else null

    /** Time spent building and folding this propagation projection. */
    val bakeElapsed: Duration

    init {
        rootDeductionsSettled = true
        if (!alreadyFolded) {
            val mark = TimeSource.Monotonic.markNow()
            foldRootDeductionsIntoDomains(rootDeductions)
            bakeElapsed = mark.elapsedNow()
        } else {
            bakeElapsed = Duration.ZERO
        }
    }

    /**
     * Root-propagated finite domain of integer column [v].
     *
     * The root domain, not the live one: `PropagationSession.intDomain` narrows as search descends and is
     * what a propagator, cut, or relaxation reads at a node. Reading a root domain where the live one is
     * meant loses every decision above the node.
     */
    fun rootIntDomain(v: Int): IntDomain = foldedIntDomains[v]

    /**
     * Every root-propagated finite domain, in column order.
     *
     * Copied: this projection owns the array the fold writes into, so a consumer that keeps one gets its
     * own. Read a single column through [rootIntDomain] rather than copying per access.
     */
    fun rootIntDomains(): Array<IntDomain> = foldedIntDomains.copyOf()

    // Uncopied for readers only: a model can declare millions of columns, so per-firing presolve passes and
    // per-probe search seeds must not pay the copy. A consumer that narrows the array takes the copy.
    internal val rootIntDomainsInPlace: Array<IntDomain> get() = foldedIntDomains

    internal companion object {
        fun withObjectiveBound(base: BakedProblem, bound: ObjectiveBoundFactor): BakedProblem {
            val selection = base.factorProjections
            if (selection != null && selection.providers.propagation !== BuiltInPropagationProjectionProvider) {
                return base.withAppendedFactor(bound)
            }
            // Built-in deduction ignores the ratchet, including after local search tightens it.
            return overSameColumns(
                base, base.rootIntDomainsInPlace, base.factors + bound,
                trustedRootDeductions = base.rootDeductions,
                trustedRootBakeComplete = base.rootBakeComplete,
                impliedFactorMask = base.impliedFactorMask?.let { it + false },
                modelBounds = base.intBounds,
                projectionSelection = selection?.let { captured -> { view -> captured.appended(view) } },
            )
        }

        fun fromAugmentedRoot(base: BakedProblem, booleans: Int, factors: Array<Factor>): BakedProblem =
            overSameColumns(
                base, base.rootIntDomainsInPlace, factors,
                // Source deductions remain valid after strengthening. The traversal owns the augmented fixpoint.
                trustedRootDeductions = base.rootDeductions,
                trustedRootBakeComplete = base.rootBakeComplete,
                numBoolVars = booleans,
                projectionSelection = base.factorProjections?.let { captured ->
                    { view -> captured.withAppendedFactors(view) }
                },
            )

        // Holds columns no factor reads at one value, so a search that decides every column spends nothing on them.
        fun withPinnedColumns(base: BakedProblem, bools: IntArray, ints: IntArray): BakedProblem {
            val root = base.rootDeductions as? PropagationResult.Implied ?: return base
            val domains = base.rootIntDomains()
            for (variable in ints) domains[variable] = IntDomain(domains[variable].min, domains[variable].min)
            val ids = bools.filter { root.boolValueOrNull(it) == null }.toIntArray()
            val pins = PropagationResult.Implied(
                ids.sortedArray(), BooleanArray(ids.size), emptyIntArray(), emptyLongArray(),
            )
            return fromPresolvedRoot(
                base, domains, base.factors.asList(), root.merge(pins), base.cancellation,
                impliedFactorMask = base.impliedFactorMask,
                rootBakeComplete = base.rootBakeComplete,
            )
        }

        // Only for presolve's established root state: domains carry integer deductions and the result
        // carries captured Boolean pins or a root conflict, including after their defining factors drop.
        fun fromPresolvedRoot(
            base: BakedProblem,
            domains: Array<IntDomain>,
            factors: List<Factor>,
            deductions: PropagationResult,
            cancellation: ExecutionControl,
            realLower: DoubleArray = base.realLower,
            realUpper: DoubleArray = base.realUpper,
            numBoolVars: Int = base.numBoolVars,
            impliedFactorMask: BooleanArray? = null,
            rootBakeComplete: Boolean = false,
        ): BakedProblem = overSameColumns(
            base, domains, factors.toTypedArray(),
            trustedRootDeductions = deductions,
            trustedRootBakeComplete = rootBakeComplete,
            numBoolVars = numBoolVars,
            impliedFactorMask = impliedFactorMask,
            realLower = realLower,
            realUpper = realUpper,
            cancellation = cancellation,
        )

        // [base] with other factors over the same integer and real columns, so its open-side marks still address
        // them. A side a pass tightened only leaves the LP column wider than needed, which stays sound; dropping
        // the marks would cost the LP its open-range reasoning and the search its cutoff bound. Boolean columns
        // may only be appended. When [alreadyFolded], [domains] carry the root fold and are not copied. Without
        // [trustedRootDeductions] the new problem bakes its own root from [seedDeductions].
        @Suppress("LongParameterList")
        fun overSameColumns(
            base: BakedProblem,
            domains: Array<IntDomain>,
            factors: Array<Factor>,
            seedDeductions: PropagationResult = PropagationResult.Implied.EMPTY,
            trustedRootDeductions: PropagationResult? = null,
            trustedRootBakeComplete: Boolean = trustedRootDeductions != null,
            alreadyFolded: Boolean = trustedRootDeductions != null,
            rootDomainRefutation: Boolean? = if (trustedRootDeductions == null) null else base.rootDomainsRefuted,
            numBoolVars: Int = base.numBoolVars,
            impliedFactorMask: BooleanArray? = null,
            hasSymmetryBreaking: Boolean = base.hasSymmetryBreaking,
            realLower: DoubleArray = base.realLower,
            realUpper: DoubleArray = base.realUpper,
            modelBounds: IntBounds? = null,
            cancellation: ExecutionControl = base.cancellation,
            projectionSelection: ((Problem) -> PreparedFactorProjections)? = base.factorProjections?.let { captured ->
                { view -> captured.forEngineView(view) }
            },
        ): BakedProblem = BakedProblem(
            numBoolVars = numBoolVars,
            numIntVars = base.numIntVars,
            intDomains = domains,
            factors = factors,
            seedDeductions = seedDeductions,
            impliedFactorMask = impliedFactorMask,
            hasSymmetryBreaking = hasSymmetryBreaking,
            numRealVars = base.numRealVars,
            realLower = realLower,
            realUpper = realUpper,
            packedOpenIntLo = base.intBounds.openLowerBits,
            packedOpenIntHi = base.intBounds.openUpperBits,
            modelBounds = modelBounds,
            cancellation = cancellation,
            alreadyFolded = alreadyFolded,
            settings = base.settings,
            projectionProviders = base.projectionProviders,
            projectionSelection = projectionSelection,
            semantics = base.semantics,
            rootDomainRefutation = rootDomainRefutation,
            trustedRootDeductions = trustedRootDeductions,
            trustedRootBakeComplete = trustedRootBakeComplete,
            skipFactorValidation = factors === base.factors && numBoolVars >= base.numBoolVars,
        )
    }
}

internal fun objectiveBoundOverlay(
    problem: BakedProblem,
    objective: LinearObjective,
): Pair<BakedProblem, MutableObjectiveBound>? {
    val bound = MutableObjectiveBound(objective.constant)
    val factor = ObjectiveBoundFactor.of(objective, bound) ?: return null
    return BakedProblem.withObjectiveBound(problem, factor) to bound
}
