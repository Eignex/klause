package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.collections.Bits

/**
 * Read-only logical model and the canonical source of solver projections. Variables come in three id spaces:
 *  - Boolean vars: ids `[0, numBoolVars)`, packed bits in [com.eignex.klause.solution.Assignment].
 *  - Integer vars: ids `[0, numIntVars)`, raw [Long] values in [com.eignex.klause.solution.Assignment].
 *  - Real vars: ids `[0, numRealVars)`, a separate namespace with no finite domain.
 *
 * An integer variable declares the values it may take — a range, possibly with an explicit value set
 * inside it ([declaredIntDomains]). Which engine owns the column is not part of the model:
 * `ComponentPlan` selects that once per solve, and the finite,
 * root-propagated domains a finite engine branches on live on `BakedProblem`.
 * Factors mention Boolean, integer, and real variables in any mix.
 *
 * The model owns its structural arrays. [Problem.of] and the list overload of [withFactors] capture
 * the arrays and lists they receive, once; internal builders transfer ownership of fresh or
 * already-owned arrays without a copy and never write them afterwards, so derived models may share
 * a source's arrays. The arrays read back through [factors], [impliedFactorMask], [realLower] and
 * [realUpper] are that storage, so reads allocate nothing and readers must never write them.
 *
 * Factor payloads are borrowed read-only. A factor, built-in or custom, must keep its payload,
 * membership and structural key unchanged for as long as any model, lazy or resumable search, plan
 * or evidence derived from it is alive. Rewrites construct a fresh model and invalidate
 * source-scoped plans and evidence. Assignment publications and objective coefficients own their
 * captured buffers.
 */
open class Problem @InternalKlauseApi constructor(
    /** Number of Boolean variables; ids occupy `[0, numBoolVars)`. */
    val numBoolVars: Int,
    /** Number of integer variables; ids occupy `[0, numIntVars)`. */
    val numIntVars: Int,
    /** Values the model declares for each integer column. */
    val declaredIntDomains: SourceIntDomains,
    /** The constraints over the variables. */
    val factors: Array<Factor>,
    /**
     * Per-factor flag marking constraints the model declared as redundant or symmetry-breaking, indexed
     * parallel to [factors]; `null` means none. Local search gives these a lower initial violation weight
     * so they don't dominate before the structural constraints are satisfied; they still propagate
     * normally.
     */
    val impliedFactorMask: BooleanArray? = null,
    /**
     * True when the model declared at least one symmetry-breaking constraint. Presolve then skips its own
     * symmetry breaking (`PresolvePass.BREAK_SYMMETRIES`) by default, since
     * stacking the two is redundant and they can interact.
     */
    val hasSymmetryBreaking: Boolean = false,
    /**
     * Number of continuous real variables; ids occupy `[0, numRealVars)` in a namespace separate from
     * the integer and Boolean ones. Continuous state belongs to the selected arithmetic theory or
     * linear completion mechanism. These columns have no finite CP domain or propagation trail.
     */
    val numRealVars: Int = 0,
    /** Lower bound of each real variable (length [numRealVars]); `Double.NEGATIVE_INFINITY` for open. */
    val realLower: DoubleArray = emptyDoubleArray(),
    /** Upper bound of each real variable (length [numRealVars]); `Double.POSITIVE_INFINITY` for open. */
    val realUpper: DoubleArray = emptyDoubleArray(),
    /** Captured resource policy; independent of the logical model semantics. */
    val settings: ProblemSettings = ProblemSettings(),
    /** Declared defaults and effective caller policy captured before source lowering. */
    override val semantics: EffectiveSourceSemantics = defaultIrSemantics,
    // Internal callers that preserve an already-validated factor array over non-shrinking coordinates
    // can bypass re-scanning every factor's variable lists on large clausal models.
    skipFactorValidation: Boolean = false,
    @InternalKlauseApi
    val sourceLayout: BooleanSourceLayout? = null,
) : SourceSemanticsOwner {
    /**
     * Model-level bounds of the integer columns. Either side may be absent when a finite search domain
     * was closed by an invented fallback bound. Consumers that reason over the model rather than
     * enumerate its values must read this state, or explicitly decline open columns, instead of treating
     * the fallback endpoint as a constraint.
     */
    val intBounds: IntBounds get() = declaredIntDomains.bounds

    /**
     * Value set declared for [v], or `null` when the model admits its whole [intBounds] range.
     *
     * A column with an open side declares nothing, whatever finite box a lane materialized for it. The
     * finite, root-propagated domains a search branches on are not read here at all — they belong to
     * `BakedProblem`, which states them in its own type.
     */
    fun intDomainOrNull(v: Int): IntDomain? = declaredIntDomains.declaredOrNull(v)

    // The model-side reading, for use where a projection may not exist yet. A finite engine takes a
    // `BakedProblem` and branches on `rootIntDomain` instead.
    @InternalKlauseApi
    open val isBakedFiniteProjection: Boolean get() = false

    // Attached projection selection carried by a baked view, read by the projection layer without importing it.
    @InternalKlauseApi
    open val attachedProjections: Any? get() = null

    @InternalKlauseApi
    fun finiteIntDomain(v: Int): IntDomain = declaredIntDomains.finiteDomain(v).withStorage(settings.storage)

    // A fresh array, so a caller may narrow the result in place.
    @InternalKlauseApi
    fun finiteIntDomains(): Array<IntDomain> = Array(numIntVars) { finiteIntDomain(it) }

    @InternalKlauseApi
    fun hasEmptyRealDomain(): Boolean {
        for (r in 0 until numRealVars) {
            val lo = realLower[r]
            val hi = realUpper[r]
            if (lo.isNaN() || hi.isNaN() || lo > hi ||
                lo == Double.POSITIVE_INFINITY || hi == Double.NEGATIVE_INFINITY
            ) {
                return true
            }
        }
        return false
    }

    // The fixed scale an absolute feasibility tolerance reads this model's linear rows in, or null once `control` stops
    // it. Built on the first completed read, under that reader's budget, so a model no tolerant reader visits never
    // pays for it; the scale holds only final arrays, so a concurrent reader sees it whole or builds its own.
    @InternalKlauseApi
    fun toleranceRowScale(control: ExecutionControl): ToleranceRowScale? =
        builtToleranceRowScale ?: equilibratedRowScale(control)?.also { builtToleranceRowScale = it }

    private var builtToleranceRowScale: ToleranceRowScale? = null

    init {
        require(numBoolVars in 0..Lit.MAX_BOOL_VARS) {
            "numBoolVars $numBoolVars must be in [0, ${Lit.MAX_BOOL_VARS}]"
        }
        require(declaredIntDomains.size == numIntVars) {
            "integer column count ${declaredIntDomains.size} != numIntVars $numIntVars"
        }
        require(impliedFactorMask == null || impliedFactorMask.size == factors.size) {
            "impliedFactorMask size ${impliedFactorMask?.size} != factors size ${factors.size}"
        }
        require(realLower.size == numRealVars && realUpper.size == numRealVars) {
            "real bound arrays (${realLower.size}/${realUpper.size}) != numRealVars $numRealVars"
        }
        if (!skipFactorValidation) {
            for (factorId in factors.indices) {
                val vars = factors[factorId].variables
                for (variable in vars.boolVars) {
                    require(variable in 0 until numBoolVars) {
                        "factor $factorId references Boolean variable $variable outside [0, $numBoolVars)"
                    }
                }
                for (variable in vars.ints) {
                    require(variable in 0 until numIntVars) {
                        "factor $factorId references integer variable $variable outside [0, $numIntVars)"
                    }
                }
                for (variable in vars.reals) {
                    require(variable in 0 until numRealVars) {
                        "factor $factorId references real variable $variable outside [0, $numRealVars)"
                    }
                }
            }
        }
    }

    // Columns admit their whole range. Adopts every array passed: the caller transfers ownership.
    @InternalKlauseApi
    constructor(
        numBoolVars: Int,
        intBounds: IntBounds,
        factors: Array<Factor>,
        impliedFactorMask: BooleanArray? = null,
        hasSymmetryBreaking: Boolean = false,
        numRealVars: Int = 0,
        realLower: DoubleArray = emptyDoubleArray(),
        realUpper: DoubleArray = emptyDoubleArray(),
        settings: ProblemSettings = ProblemSettings(),
        semantics: EffectiveSourceSemantics = defaultIrSemantics,
    ) : this(
        numBoolVars = numBoolVars,
        numIntVars = intBounds.size,
        declaredIntDomains = SourceIntDomains.ofBounds(intBounds),
        factors = factors,
        impliedFactorMask = impliedFactorMask,
        hasSymmetryBreaking = hasSymmetryBreaking,
        numRealVars = numRealVars,
        realLower = realLower,
        realUpper = realUpper,
        settings = settings,
        semantics = semantics,
    )

    // The open marks flag sides whose endpoint was invented to close an open declaration, so model-level
    // consumers keep reasoning over the true open range. Adopts the arrays: the caller transfers ownership.
    @InternalKlauseApi
    constructor(
        numBoolVars: Int,
        numIntVars: Int,
        intDomains: Array<IntDomain>,
        factors: Array<Factor>,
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
        settings: ProblemSettings = ProblemSettings(),
        semantics: EffectiveSourceSemantics = defaultIrSemantics,
        skipFactorValidation: Boolean = false,
    ) : this(
        numBoolVars = numBoolVars,
        numIntVars = numIntVars,
        declaredIntDomains = SourceIntDomains.ofDomains(
            domains = intDomains,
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
        settings = settings,
        semantics = semantics,
        skipFactorValidation = skipFactorValidation,
    )

    @InternalKlauseApi
    constructor(
        numBoolVars: Int,
        numIntVars: Int,
        intDomains: Array<IntDomain>,
        factors: List<Factor>,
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
        settings: ProblemSettings = ProblemSettings(),
        semantics: EffectiveSourceSemantics = defaultIrSemantics,
    ) : this(
        numBoolVars = numBoolVars,
        numIntVars = numIntVars,
        intDomains = intDomains,
        factors = Array(factors.size) { factors[it] },
        impliedFactorMask = impliedFactorMask,
        hasSymmetryBreaking = hasSymmetryBreaking,
        numRealVars = numRealVars,
        realLower = realLower,
        realUpper = realUpper,
        settings = settings,
        semantics = semantics,
        openIntLo = openIntLo,
        openIntHi = openIntHi,
        packedOpenIntLo = packedOpenIntLo,
        packedOpenIntHi = packedOpenIntHi,
        modelBounds = modelBounds,
    )

    // Shares every array not passed; a passed one is adopted.
    @Suppress("LongParameterList")
    @InternalKlauseApi
    fun copy(
        numBoolVars: Int = this.numBoolVars,
        declaredIntDomains: SourceIntDomains = this.declaredIntDomains,
        factors: Array<Factor> = this.factors,
        impliedFactorMask: BooleanArray? = this.impliedFactorMask,
        numRealVars: Int = this.numRealVars,
        realLower: DoubleArray = this.realLower,
        realUpper: DoubleArray = this.realUpper,
        settings: ProblemSettings = this.settings,
        semantics: EffectiveSourceSemantics = this.semantics,
        sourceLayout: BooleanSourceLayout? = this.sourceLayout?.takeIf { numBoolVars == this.numBoolVars },
    ): Problem = Problem(
        numBoolVars = numBoolVars,
        numIntVars = numIntVars,
        declaredIntDomains = declaredIntDomains,
        factors = factors,
        impliedFactorMask = impliedFactorMask,
        hasSymmetryBreaking = hasSymmetryBreaking,
        numRealVars = numRealVars,
        realLower = realLower,
        realUpper = realUpper,
        settings = settings,
        semantics = semantics,
        sourceLayout = sourceLayout,
        skipFactorValidation = factors === this.factors &&
            numBoolVars >= this.numBoolVars && numRealVars >= this.numRealVars,
    )

    /** Copy the logical model with explicit resource [settings], leaving preparation deferred. */
    fun withSettings(settings: ProblemSettings): Problem = copy(settings = settings)

    @InternalKlauseApi
    fun withSourceSemantics(semantics: EffectiveSourceSemantics): Problem = copy(semantics = semantics)

    /**
     * A copy declaring [newDomains], keeping every other structure.
     *
     * [intBounds] is carried through rather than re-read off [newDomains]: an endpoint invented to narrow
     * a column is an artefact of the finite lane, so the model-level range stays what the source declared.
     */
    fun withIntDomains(newDomains: Array<IntDomain>): Problem = copy(
        declaredIntDomains = SourceIntDomains.ofDomains(newDomains, modelBounds = intBounds),
        // Presolve budgets recognize a measured model by its factor array, so sharing it could change their charges.
        factors = factors.copyOf(),
    )

    /**
     * This model over [newFactors], carrying its declared columns through unchanged. Rebuilding from
     * [intBounds] instead would widen a column that declares a value set into its hull.
     *
     * [newImpliedFactorMask] is indexed by [newFactors]; `null` marks no row implied. Both are captured.
     */
    fun withFactors(newFactors: List<Factor>, newImpliedFactorMask: BooleanArray? = null): Problem =
        withFactors(newFactors.toTypedArray(), newImpliedFactorMask?.copyOf())

    // Adopts newFactors and its mask: the caller transfers ownership.
    @InternalKlauseApi
    fun withFactors(newFactors: Array<Factor>, newImpliedFactorMask: BooleanArray? = null): Problem =
        copy(factors = newFactors, impliedFactorMask = newImpliedFactorMask)

    // This model with `added` after its own factors, none of them implied. The declared marks are kept, so a
    // projection of the model does not depend on whether a round appends rows.
    @InternalKlauseApi
    fun withAppendedFactors(added: List<Factor>): Problem =
        withFactors(factors + added, impliedFactorMask?.let { it + BooleanArray(added.size) })

    @InternalKlauseApi
    fun factorsAt(indices: List<Int>): Array<Factor> = Array(indices.size) { factors[indices[it]] }

    // The implied marks of the factors at `indices`, in that order.
    @InternalKlauseApi
    fun impliedMaskAt(indices: List<Int>): BooleanArray? =
        impliedFactorMask?.let { mask -> BooleanArray(indices.size) { mask[indices[it]] } }

    // Takes rebounded declarations rather than a range, so a range cannot quietly replace a declared value
    // set with its hull.
    @InternalKlauseApi
    fun withDeclaredIntDomains(newDomains: SourceIntDomains): Problem = copy(declaredIntDomains = newDomains)

    @InternalKlauseApi
    fun withRealBounds(newRealLower: DoubleArray, newRealUpper: DoubleArray): Problem =
        copy(realLower = newRealLower, realUpper = newRealUpper)

    @InternalKlauseApi
    fun withAdditionalOpenReals(count: Int): Problem {
        if (count == 0) return this
        val total = numRealVars + count
        val lower = realLower.copyOf(total)
        val upper = realUpper.copyOf(total)
        lower.fill(Double.NEGATIVE_INFINITY, numRealVars)
        upper.fill(Double.POSITIVE_INFINITY, numRealVars)
        return copy(numRealVars = total, realLower = lower, realUpper = upper)
    }

    /** Total number of factors. */
    val numFactors: Int get() = factors.size

    /** Owned construction: every array a caller passes is captured once, so later writes cannot reach the model. */
    companion object {
        /**
         * A source model over the declarations [declaredIntDomains], such as another model's. [factors],
         * [impliedFactorMask], [realLower] and [realUpper] are copied; factor payloads stay borrowed under
         * the stability contract on [Problem].
         */
        fun of(
            numBoolVars: Int,
            numIntVars: Int,
            declaredIntDomains: SourceIntDomains,
            factors: Array<Factor>,
            impliedFactorMask: BooleanArray? = null,
            hasSymmetryBreaking: Boolean = false,
            numRealVars: Int = 0,
            realLower: DoubleArray = emptyDoubleArray(),
            realUpper: DoubleArray = emptyDoubleArray(),
            settings: ProblemSettings = ProblemSettings(),
            semantics: EffectiveSourceSemantics = defaultIrSemantics,
        ): Problem = Problem(
            numBoolVars = numBoolVars,
            numIntVars = numIntVars,
            declaredIntDomains = declaredIntDomains,
            factors = factors.copyOf(),
            impliedFactorMask = impliedFactorMask?.copyOf(),
            hasSymmetryBreaking = hasSymmetryBreaking,
            numRealVars = numRealVars,
            realLower = realLower.copyOf(),
            realUpper = realUpper.copyOf(),
            settings = settings,
            semantics = semantics,
        )

        /**
         * A source model whose integer columns admit their whole [intBounds] range. [factors],
         * [impliedFactorMask], [realLower] and [realUpper] are copied; factor payloads stay borrowed under
         * the stability contract on [Problem].
         */
        fun of(
            numBoolVars: Int,
            intBounds: IntBounds,
            factors: Array<Factor>,
            impliedFactorMask: BooleanArray? = null,
            hasSymmetryBreaking: Boolean = false,
            numRealVars: Int = 0,
            realLower: DoubleArray = emptyDoubleArray(),
            realUpper: DoubleArray = emptyDoubleArray(),
            settings: ProblemSettings = ProblemSettings(),
            semantics: EffectiveSourceSemantics = defaultIrSemantics,
        ): Problem = Problem(
            numBoolVars = numBoolVars,
            intBounds = intBounds,
            factors = factors.copyOf(),
            impliedFactorMask = impliedFactorMask?.copyOf(),
            hasSymmetryBreaking = hasSymmetryBreaking,
            numRealVars = numRealVars,
            realLower = realLower.copyOf(),
            realUpper = realUpper.copyOf(),
            settings = settings,
            semantics = semantics,
        )

        /**
         * A source model whose integer columns declare the value sets [intDomains]. [openIntLo] /
         * [openIntHi] mark sides whose endpoint was invented to close an open declaration. Every array is
         * copied; factor payloads stay borrowed under the stability contract on [Problem].
         */
        fun of(
            numBoolVars: Int,
            numIntVars: Int,
            intDomains: Array<IntDomain>,
            factors: List<Factor>,
            impliedFactorMask: BooleanArray? = null,
            hasSymmetryBreaking: Boolean = false,
            numRealVars: Int = 0,
            realLower: DoubleArray = emptyDoubleArray(),
            realUpper: DoubleArray = emptyDoubleArray(),
            openIntLo: BooleanArray? = null,
            openIntHi: BooleanArray? = null,
            settings: ProblemSettings = ProblemSettings(),
            semantics: EffectiveSourceSemantics = defaultIrSemantics,
        ): Problem = Problem(
            numBoolVars = numBoolVars,
            numIntVars = numIntVars,
            intDomains = intDomains,
            factors = factors.toTypedArray(),
            impliedFactorMask = impliedFactorMask?.copyOf(),
            hasSymmetryBreaking = hasSymmetryBreaking,
            numRealVars = numRealVars,
            realLower = realLower.copyOf(),
            realUpper = realUpper.copyOf(),
            openIntLo = openIntLo,
            openIntHi = openIntHi,
            settings = settings,
            semantics = semantics,
        )

        /** The value-set [of] over a factor array, copied like every other argument. */
        fun of(
            numBoolVars: Int,
            numIntVars: Int,
            intDomains: Array<IntDomain>,
            factors: Array<Factor>,
            impliedFactorMask: BooleanArray? = null,
            hasSymmetryBreaking: Boolean = false,
            numRealVars: Int = 0,
            realLower: DoubleArray = emptyDoubleArray(),
            realUpper: DoubleArray = emptyDoubleArray(),
            openIntLo: BooleanArray? = null,
            openIntHi: BooleanArray? = null,
            settings: ProblemSettings = ProblemSettings(),
            semantics: EffectiveSourceSemantics = defaultIrSemantics,
        ): Problem = of(
            numBoolVars, numIntVars, intDomains, factors.asList(), impliedFactorMask, hasSymmetryBreaking,
            numRealVars, realLower, realUpper, openIntLo, openIntHi, settings, semantics,
        )
    }
}
