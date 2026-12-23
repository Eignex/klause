package com.eignex.klause.propagation

import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.ir.defaultIrSemantics
import com.eignex.klause.ir.withStorage
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.PreparedFactorProjections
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
class BakedProblem private constructor(
    numBoolVars: Int,
    numIntVars: Int,
    // Also backs the source declarations, so a narrowing the fold proves lands in one place. A caller handing
    // over already-folded domains keeps the array's identity, which lets a per-firing presolve view share the
    // session's live domains, so nothing outside the fold may write through it.
    internal val foldedIntDomains: Array<IntDomain>,
    internal val alreadyFolded: Boolean,
    factors: Array<Factor>,
    seedDeductions: PropagationResult,
    impliedFactorMask: BooleanArray?,
    hasSymmetryBreaking: Boolean,
    numRealVars: Int,
    realLower: DoubleArray,
    realUpper: DoubleArray,
    openIntLo: BooleanArray?,
    openIntHi: BooleanArray?,
    packedOpenIntLo: Bits?,
    packedOpenIntHi: Bits?,
    modelBounds: IntBounds?,
    internal val cancellation: ExecutionControl,
    settings: ProblemSettings,
    internal val projectionProviders: FactorProjectionProviders?,
    private val projectionSelection: ((Problem) -> PreparedFactorProjections)?,
    semantics: EffectiveSourceSemantics,
    trustedRootDeductions: PropagationResult? = null,
    // A materialized root can carry the result of declaration intersection with its domains.
    rootDomainRefutation: Boolean? = null,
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
) {
    internal val factorProjections: PreparedFactorProjections? by lazy {
        projectionSelection?.invoke(this) ?: projectionProviders?.prepare(this)
    }

    internal val rootDomainsRefuted: Boolean = rootDomainRefutation
        ?: (!alreadyFolded && modelBounds != null && intersectRootDomains())

    private fun intersectRootDomains(): Boolean {
        val reader = RootIntDomainReader(this)
        for (variable in foldedIntDomains.indices) foldedIntDomains[variable] = reader.domain(variable)
        return reader.refuted
    }

    private var rootDeductionsSettled: Boolean = false

    internal val rootDeductions: PropagationResult = when {
        rootDomainsRefuted -> PropagationResult.Unsat()
        trustedRootDeductions != null -> trustedRootDeductions
        else -> rootBake(this, seedDeductions, cancellation)
    }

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

    internal constructor(
        numBoolVars: Int,
        numIntVars: Int,
        intDomains: Array<IntDomain>,
        factors: Array<Factor>,
        seedDeductions: PropagationResult = PropagationResult.Implied.EMPTY,
        impliedFactorMask: BooleanArray? = null,
        hasSymmetryBreaking: Boolean = false,
        numRealVars: Int,
        realLower: DoubleArray,
        realUpper: DoubleArray,
        openIntLo: BooleanArray? = null,
        openIntHi: BooleanArray? = null,
        packedOpenIntLo: Bits? = null,
        packedOpenIntHi: Bits? = null,
        modelBounds: IntBounds? = null,
        cancellation: ExecutionControl = ExecutionControl.Never,
        alreadyFolded: Boolean = false,
        settings: ProblemSettings = ProblemSettings(),
        projectionProviders: FactorProjectionProviders? = null,
        projectionSelection: ((Problem) -> PreparedFactorProjections)? = null,
        semantics: EffectiveSourceSemantics = defaultIrSemantics,
        rootDomainRefutation: Boolean? = null,
        trustedRootDeductions: PropagationResult? = null,
    ) : this(
        settings = settings,
        semantics = semantics,
        numBoolVars = numBoolVars,
        numIntVars = numIntVars,
        // The fold rewrites what every reader of this projection sees, so it needs an array of its own:
        // only a caller handing over domains that already carry the fold keeps its identity here.
        foldedIntDomains = if (alreadyFolded) {
            intDomains
        } else {
            Array(intDomains.size) { intDomains[it].withStorage(settings.storage) }
        },
        alreadyFolded = alreadyFolded,
        factors = factors,
        seedDeductions = seedDeductions,
        impliedFactorMask = impliedFactorMask,
        hasSymmetryBreaking = hasSymmetryBreaking,
        numRealVars = numRealVars,
        realLower = realLower,
        realUpper = realUpper,
        openIntLo = openIntLo,
        openIntHi = openIntHi,
        packedOpenIntLo = packedOpenIntLo,
        packedOpenIntHi = packedOpenIntHi,
        modelBounds = modelBounds,
        cancellation = cancellation,
        projectionProviders = projectionProviders,
        projectionSelection = projectionSelection,
        rootDomainRefutation = rootDomainRefutation,
        trustedRootDeductions = trustedRootDeductions,
    )

    internal constructor(
        numBoolVars: Int,
        numIntVars: Int,
        intDomains: Array<IntDomain>,
        factors: List<Factor>,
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
        cancellation: ExecutionControl = ExecutionControl.Never,
        alreadyFolded: Boolean = false,
        settings: ProblemSettings = ProblemSettings(),
        projectionProviders: FactorProjectionProviders? = null,
        projectionSelection: ((Problem) -> PreparedFactorProjections)? = null,
        semantics: EffectiveSourceSemantics = defaultIrSemantics,
    ) : this(
        settings = settings,
        semantics = semantics,
        numBoolVars = numBoolVars,
        numIntVars = numIntVars,
        intDomains = intDomains,
        factors = Array(factors.size) { factors[it] },
        seedDeductions = seedDeductions,
        impliedFactorMask = impliedFactorMask,
        hasSymmetryBreaking = hasSymmetryBreaking,
        numRealVars = numRealVars,
        realLower = realLower,
        realUpper = realUpper,
        openIntLo = openIntLo,
        openIntHi = openIntHi,
        packedOpenIntLo = packedOpenIntLo,
        packedOpenIntHi = packedOpenIntHi,
        modelBounds = modelBounds,
        cancellation = cancellation,
        alreadyFolded = alreadyFolded,
        projectionProviders = projectionProviders,
        projectionSelection = projectionSelection,
    )

    internal companion object {
        fun withObjectiveBound(base: BakedProblem, bound: ObjectiveBoundFactor): BakedProblem {
            val selection = base.factorProjections
            if (selection != null && selection.providers.propagation !== BuiltInPropagationProjectionProvider) {
                return base.withAppendedFactor(bound)
            }
            // Built-in deduction ignores the ratchet, including after local search tightens it.
            return BakedProblem(
                numBoolVars = base.numBoolVars,
                numIntVars = base.numIntVars,
                foldedIntDomains = base.rootIntDomainsInPlace,
                alreadyFolded = true,
                factors = base.factors + bound,
                seedDeductions = PropagationResult.Implied.EMPTY,
                impliedFactorMask = base.impliedFactorMask?.let { it + false },
                hasSymmetryBreaking = base.hasSymmetryBreaking,
                numRealVars = base.numRealVars,
                realLower = base.realLower,
                realUpper = base.realUpper,
                openIntLo = null,
                openIntHi = null,
                packedOpenIntLo = base.intBounds.openLowerBits,
                packedOpenIntHi = base.intBounds.openUpperBits,
                modelBounds = base.intBounds,
                cancellation = base.cancellation,
                settings = base.settings,
                projectionProviders = base.projectionProviders,
                projectionSelection = selection?.let { captured -> { view -> captured.appended(view) } },
                semantics = base.semantics,
                trustedRootDeductions = base.rootDeductions,
                rootDomainRefutation = base.rootDomainsRefuted,
            )
        }

        fun fromAugmentedRoot(base: BakedProblem, booleans: Int, factors: Array<Factor>): BakedProblem = BakedProblem(
            numBoolVars = booleans,
            numIntVars = base.numIntVars,
            foldedIntDomains = base.rootIntDomainsInPlace,
            alreadyFolded = true,
            factors = factors,
            seedDeductions = PropagationResult.Implied.EMPTY,
            impliedFactorMask = null,
            hasSymmetryBreaking = base.hasSymmetryBreaking,
            numRealVars = base.numRealVars,
            realLower = base.realLower,
            realUpper = base.realUpper,
            openIntLo = null,
            openIntHi = null,
            packedOpenIntLo = base.intBounds.openLowerBits,
            packedOpenIntHi = base.intBounds.openUpperBits,
            modelBounds = null,
            cancellation = base.cancellation,
            settings = base.settings,
            projectionProviders = base.projectionProviders,
            projectionSelection = base.factorProjections?.let { captured ->
                { view -> captured.withAppendedFactors(view) }
            },
            semantics = base.semantics,
            // Source deductions remain valid after strengthening. The traversal owns the augmented fixpoint.
            trustedRootDeductions = base.rootDeductions,
            rootDomainRefutation = base.rootDomainsRefuted,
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
        ): BakedProblem = BakedProblem(
            numBoolVars = numBoolVars,
            numIntVars = base.numIntVars,
            foldedIntDomains = domains,
            alreadyFolded = true,
            factors = factors.toTypedArray(),
            seedDeductions = PropagationResult.Implied.EMPTY,
            impliedFactorMask = impliedFactorMask,
            hasSymmetryBreaking = base.hasSymmetryBreaking,
            numRealVars = base.numRealVars,
            realLower = realLower,
            realUpper = realUpper,
            openIntLo = null,
            openIntHi = null,
            packedOpenIntLo = base.intBounds.openLowerBits,
            packedOpenIntHi = base.intBounds.openUpperBits,
            modelBounds = null,
            cancellation = cancellation,
            settings = base.settings,
            projectionProviders = base.projectionProviders,
            projectionSelection = base.factorProjections?.let { captured ->
                { view -> captured.forEngineView(view) }
            },
            semantics = base.semantics,
            trustedRootDeductions = deductions,
            rootDomainRefutation = base.rootDomainsRefuted,
        )
    }
}
