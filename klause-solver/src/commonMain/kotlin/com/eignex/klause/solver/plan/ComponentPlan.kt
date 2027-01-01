package com.eignex.klause.solver.plan

import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.ir.RetainedFactors
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.observePreparation
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.CpCountingSupport
import com.eignex.klause.propagation.CpIntId
import com.eignex.klause.propagation.CpRootBakeSupport
import com.eignex.klause.propagation.usesBuiltInPropagation
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.EncodedTheoryFactor
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.EncoderFailure
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.RetainedLinearEncoding
import com.eignex.klause.theory.conditionedLinearSupported
import com.eignex.klause.theory.encoder
import com.eignex.klause.theory.encoderForRequest
import com.eignex.klause.theory.linearTheoryModel
import com.eignex.klause.theory.qflra.supportsExactBooleanRelations
import com.eignex.klause.theory.qflra.supportsExactLira
import com.eignex.klause.theory.qflra.supportsExactLra
import com.eignex.klause.theory.rebindEncoding
import com.eignex.klause.theory.requestEncoders
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.CompactIntList
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.times

/** Ownership of an integer column selected once before a search begins. */
enum class IntVariableOwner {
    /** Finite-domain search owns the column. */
    CP,

    /** An open theory owns the column. */
    THEORY,
}

/** Destination of a source factor in a composed search. */
enum class FactorOwner {
    /** A finite-domain propagator owns the factor. */
    CP,

    /** An open theory owns the factor. */
    THEORY,

    /** The shared Boolean clause component owns the factor. */
    SHARED,
}

/** Finite/linear projection mechanism retained by a [PreparedSourcePlan]. */
class ComponentPlan internal constructor(
    private val source: Problem,
    private val intOwners: Array<IntVariableOwner>,
    private val factorOwners: Array<FactorOwner>?,
    /** Theory route selected from its participating source relations. */
    val theoryPipeline: ProblemPipeline,
    /** What left the model without a route, or null when it has one. */
    val unplaceable: UnplaceableColumn? = null,
    internal val factorProjections: PreparedFactorProjections = (source as? BakedProblem)?.factorProjections
        ?: FactorProjectionProviders.default().prepare(source),
    private val encodingFactors: BooleanArray? = factorOwners?.let { owners ->
        BooleanArray(owners.size) { owners[it] == FactorOwner.THEORY }
    },
    private val installedFragment: Problem? = null,
    internal val encodingDecline: EncoderDecline? = null,
    internal val encodingFailure: EncoderFailure? = null,
    private val installedTarget: EncodingTarget = EncodingTarget.LINEAR,
) {
    init {
        factorProjections.requireSource(source)
    }

    /** Owner of integer column [v]. */
    fun intOwner(v: Int): IntVariableOwner = intOwners[v]

    internal val hasExplicitFactorOwners: Boolean get() = factorOwners != null

    /** Primary enforcing owner of source factor [i]; encoding participation is separate. */
    fun factorOwner(i: Int): FactorOwner = factorOwners?.get(i) ?: if (
        source.factors[i] is Clause && factorProjections.usesBuiltInPropagation(i)
    ) FactorOwner.SHARED else FactorOwner.CP

    /** Whether arithmetic installs this factor alongside its primary enforcing owner. */
    fun factorEncoded(i: Int): Boolean = encodingFactors?.get(i) ?: run {
        if (i !in source.factors.indices) throw IndexOutOfBoundsException("factor $i outside the source")
        false
    }

    internal val encodedFactorIndices: List<Int>
        get() = encodingFactors?.let { mask -> CompactIntList.select(mask.size) { mask[it] } }.orEmpty()

    /** Source integer ids requiring finite domains. */
    val cpIntVars: IntArray get() = intOwners.indices.filter { intOwners[it] == IntVariableOwner.CP }.toIntArray()

    /** Source integer ids that remain symbolic for a theory. */
    val theoryIntVars: IntArray get() = intOwners.indices.filter {
        intOwners[it] == IntVariableOwner.THEORY
    }.toIntArray()

    internal val cpIntIndices: CompactIntList
        get() = CompactIntList.select(intOwners.size) { intOwners[it] == IntVariableOwner.CP }

    internal val theoryIntIndices: CompactIntList
        get() = CompactIntList.select(intOwners.size) { intOwners[it] == IntVariableOwner.THEORY }

    /** Whether the composition has finite-domain state. */
    val hasCpComponent: Boolean get() = intOwners.any { it == IntVariableOwner.CP } ||
        source.factors.indices.any { factorOwner(it) == FactorOwner.CP }

    /** Whether the composition needs a theory component. */
    val hasTheoryComponent: Boolean get() =
        theoryPipeline != ProblemPipeline.FINITE_CP && theoryPipeline != ProblemPipeline.UNSUPPORTED_OPEN

    internal fun requireFullFiniteProjection(spec: Problem) {
        require(!hasTheoryComponent && cpIntVars.size == spec.numIntVars) {
            "a full finite projection requires every integer column to be CP-owned"
        }
        requireBelongsTo(spec)
    }

    // Column ownership and every remaining factor's owner stay as selected, so the finite projection is
    // untouched and the theory fragment only loses a row; a complete theory deciding a fragment decides a
    // subset of it. Retained factors must be the selected source factors by identity, and declarations may
    // only narrow their bounds. The resulting plan is bound to `spec`.
    internal fun withoutAppendedFactor(spec: Problem): ComponentPlan {
        requireSamePrefix(spec, source.numFactors - 1)
        require(spec.factors.size == source.numFactors - 1) {
            "dropping an appended factor needs the model the plan was selected from, minus that factor"
        }
        return ComponentPlan(
            spec,
            intOwners,
            factorOwners?.copyOfRange(0, spec.numFactors),
            theoryPipeline,
            unplaceable,
            factorProjections.projected(spec, IntArray(spec.numFactors) { it }),
            encodingFactors?.copyOfRange(0, spec.numFactors),
            installedFragment?.let { fragment ->
                val kept = fragment.factors.indices.filter { index ->
                    (fragment.factors[index] as EncodedTheoryFactor).attribution.sourceFactorIndex < spec.numFactors
                }
                fragment.rebindEncoding(spec, fragment.factorsAt(kept), fragment.impliedMaskAt(kept))
            },
            installedTarget = installedTarget,
        )
    }

    /** Build the compact finite problem owned by the CP component. */
    fun cpProjection(spec: Problem, cpDomains: Map<Int, IntDomain>): CpProblemProjection =
        requireNotNull(cpProjection(spec, cpDomains, ExecutionControl.Never))

    internal fun cpProjection(
        spec: Problem,
        cpDomains: Map<Int, IntDomain>,
        cancellation: ExecutionControl,
    ): CpProblemProjection? {
        requireBelongsTo(spec)
        if (cancellation()) return null
        val sourceToCp = IntArray(intOwners.size) { -1 }
        val cpToSource = cpIntVars
        for (local in cpToSource.indices) sourceToCp[cpToSource[local]] = local
        val domains = Array(cpToSource.size) { local ->
            cpDomains[cpToSource[local]] ?: spec.declaredIntDomains.finiteDomain(cpToSource[local])
        }
        val boolMap = IntArray(spec.numBoolVars) { it }
        val mapping = VarRemap(boolMap, sourceToCp)
        val factorIds = CompactIntList.select(source.numFactors) { factorOwner(it) == FactorOwner.CP }
        val factors = factorIds.map { factor ->
            if (cancellation()) return null
            val sourceFactor = spec.factors[factor]
            require(sourceFactor.intVars.all { sourceToCp[it] >= 0 }) {
                "CP factor $factor mentions a theory-owned integer column"
            }
            sourceFactor.remap(mapping)
        }
            .toTypedArray()
        val projection = CpProblemProjection(
            BakedProblem(
                settings = spec.settings,
                semantics = spec.semantics,
                numBoolVars = spec.numBoolVars,
                numIntVars = domains.size,
                intDomains = domains,
                factors = factors,
                impliedFactorMask = spec.impliedMaskAt(factorIds),
                hasSymmetryBreaking = spec.hasSymmetryBreaking,
                numRealVars = 0,
                realLower = doubleArrayOf(),
                realUpper = doubleArrayOf(),
                modelBounds = spec.intBounds.projectedBounds(cpToSource),
                cancellation = cancellation,
                projectionProviders = factorProjections.providers,
                projectionSelection = { view -> factorProjections.projected(view, factorIds.toIntArray(), mapping) },
                rootBaker = CpRootBakeSupport,
                countingSupport = CpCountingSupport,
            ),
            sourceToCp,
            cpToSource,
        )
        return projection.takeUnless { cancellation() }
    }

    /**
     * Each CP-owned column's finite domain, materialized from what [spec] declares for it rather than from
     * its bound hull, which would admit values the model excludes. Call after any open-bound closure.
     */
    fun cpSourceDomains(spec: Problem): Map<Int, IntDomain> {
        requireBelongsTo(spec)
        return cpIntVars.associateWith { column -> spec.declaredIntDomains.finiteDomain(column) }
    }

    /** Source view consumed by the selected theory component. */
    fun theoryFragment(spec: Problem): Problem {
        requireBelongsTo(spec)
        val kept = selectedTheoryFactorIndices()
        return spec.withFactors(spec.factorsAt(kept), spec.impliedMaskAt(kept))
    }

    private fun selectedTheoryFactorIndices(): List<Int> = CompactIntList.select(source.numFactors) {
        factorEncoded(it) || (theoryPipeline != ProblemPipeline.FINITE_CP &&
            installedTarget != EncodingTarget.DIFFERENCE &&
            factorOwner(it) == FactorOwner.SHARED)
    }

    internal fun encodedTheoryFragment(spec: Problem): Problem? {
        requireBelongsTo(spec)
        return installedFragment
    }

    // This view is used only when the shared watcher is installed in the same session.
    internal fun composedTheoryFragment(spec: Problem): Problem {
        val fragment = encodedTheoryFragment(spec) ?: return theoryFragment(spec)
        if (factorProjections.providers.encoder !== BuiltInEncoderProvider) return fragment
        val kept = fragment.factors.indices.filterNot { index ->
            val factor = fragment.factors[index] as? EncodedTheoryFactor ?: return@filterNot false
            val origin = factor.attribution.sourceFactorIndex
            factor.source is Clause && origin in source.factors.indices &&
                factorOwner(origin) == FactorOwner.SHARED && spec.factors[origin] === factor.source
        }
        if (kept.size == fragment.numFactors) return fragment
        return fragment.rebindEncoding(spec, fragment.factorsAt(kept), fragment.impliedMaskAt(kept))
    }

    internal fun forObjectiveRound(
        spec: Problem,
        appended: Boolean,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): ComponentPlan {
        val prefix = source.numFactors - if (appended) 1 else 0
        requireSamePrefix(spec, prefix)
        require(spec.numFactors == source.numFactors) { "objective round changed the factor count" }
        if (appended) {
            val selected = source.factors.last()
            val replacement = spec.factors.last()
            require(selected.restates(replacement)) {
                "objective round must retain the planned row's columns and coefficients"
            }
        }
        val selection = if (appended) factorProjections.replacedLast(spec)
        else factorProjections.projected(spec, IntArray(spec.numFactors) { it })
        var decline: EncoderDecline? = null
        var failure: EncoderFailure? = null
        val fragment = if (appended) {
            selection.linearTheoryModel(installedTarget, selectedTheoryFactorIndices(), cancellation = cancellation,
                onDecline = { decline = it }, completeFiniteConditions = true, onFailure = { failure = it })
        } else installedFragment?.let { it.rebindEncoding(spec, it.factors, it.impliedFactorMask) }
        return ComponentPlan(spec, intOwners, factorOwners,
            if (appended && hasTheoryComponent && fragment == null) ProblemPipeline.UNSUPPORTED_OPEN
            else theoryPipeline,
            unplaceable, selection, encodingFactors, fragment, decline, failure, installedTarget)
    }

    private fun requireSamePrefix(spec: Problem, count: Int) {
        require(spec.numBoolVars == source.numBoolVars && spec.numIntVars == source.numIntVars &&
            spec.numRealVars == source.numRealVars && spec.realLower.contentEquals(source.realLower) &&
            spec.realUpper.contentEquals(source.realUpper) && spec.factors.size >= count &&
            (0 until count).all { spec.factors[it] === source.factors[it] }
        ) { "component plan belongs to a different source model" }
        for (v in 0 until source.numIntVars) {
            val before = source.intBounds
            val after = spec.intBounds
            require(!before.hasLower(v) || (after.hasLower(v) && after.lower(v) >= before.lower(v)))
            require(!before.hasUpper(v) || (after.hasUpper(v) && after.upper(v) <= before.upper(v)))
            val declared = source.intDomainOrNull(v)
            val narrowed = spec.intDomainOrNull(v)
            require(declared != null || narrowed == null || narrowed.holeCount == 0L) {
                "objective round must only narrow declared values"
            }
            require(
                declared == null ||
                    (
                        narrowed != null && narrowed.min >= declared.min && narrowed.max <= declared.max &&
                            narrowed == declared.withMinAtLeast(narrowed.min).withMaxAtMost(narrowed.max)
                        ),
            ) {
                "objective round must only narrow declared values"
            }
        }
    }

    internal fun forLinearConditions(
        spec: Problem,
        retainEmptyTheory: Boolean = false,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): ComponentPlan? {
        requireBelongsTo(spec)
        if (unplaceable != null || cancellation()) return null
        if ((theoryPipeline == ProblemPipeline.EXACT_LRA || theoryPipeline == ProblemPipeline.EXACT_LIRA) &&
            installedFragment != null
        ) return this
        if (spec.numIntVars == 0 && spec.numRealVars == 0 && !retainEmptyTheory) return this
        val selected = spec.componentPlan(factorProjections, cancellation = cancellation)
        if (selected.theoryPipeline == ProblemPipeline.UNSUPPORTED_OPEN) return null
        val fragment = factorProjections.linearTheoryModel(EncodingTarget.LINEAR,
            selected.selectedTheoryFactorIndices(), cancellation = cancellation,
            completeFiniteConditions = true) ?: return null
        val route = fragment.exactLinearRoute() ?: return null
        return ComponentPlan(spec, intOwners, selected.factorOwners, route, factorProjections = factorProjections,
            encodingFactors = selected.encodingFactors, installedFragment = fragment)
    }

    internal fun requireSource(spec: Problem) = requireBelongsTo(spec)

    internal fun reusableFor(spec: Problem, projections: PreparedFactorProjections?): Boolean =
        source === spec && factorProjections === projections && hasTheoryComponent &&
            encodingDecline != EncoderDecline.RESOURCE

    internal fun retainedEncoding(
        mapping: RetainedFactors,
        projections: PreparedFactorProjections?,
    ): RetainedLinearEncoding? =
        if (source === mapping.source && factorProjections === projections &&
            projections.providers.isBuiltInDefault && encodingDecline == null &&
            hasTheoryComponent && installedFragment != null
        ) RetainedLinearEncoding(mapping, installedTarget, installedFragment) else null

    private fun requireBelongsTo(spec: Problem) {
        require(spec === source) {
            "component plan belongs to a different source model"
        }
    }
}

/** Mapping between source integer ids and the compact finite CP component. */
class CpProblemProjection internal constructor(
    /** Finite-domain problem passed to the propagation component. */
    val problem: BakedProblem,
    private val sourceToCp: IntArray,
    private val cpToSource: IntArray,
) {
    /** CP location for a source integer, or null when theory-owned. */
    fun cpId(sourceIntVar: SourceIntId): CpIntId? =
        cpId(sourceIntVar.index).takeIf { it >= 0 }?.let(::CpIntId)

    /** Source location for an integer owned by this CP projection. */
    fun sourceId(cpIntVar: CpIntId): SourceIntId = SourceIntId(sourceId(cpIntVar.index))

    /** CP-local id for [sourceIntVar], or `-1` when theory-owned. */
    fun cpId(sourceIntVar: Int): Int = sourceToCp[sourceIntVar]

    /** Source integer id for [cpIntVar]. */
    fun sourceId(cpIntVar: Int): Int = cpToSource[cpIntVar]
}

/** Select component ownership from the source model. */
fun Problem.componentPlan(
    preferFinite: Boolean = false,
    cancellation: ExecutionControl = ExecutionControl.Never,
): ComponentPlan = componentPlan(
    (this as? BakedProblem)?.factorProjections ?: FactorProjectionProviders.default().prepare(this),
    preferFinite, cancellation,
)

/** Select component ownership using the descriptors captured for this canonical source. */
fun Problem.componentPlan(
    projections: PreparedFactorProjections,
    preferFinite: Boolean = false,
    cancellation: ExecutionControl = ExecutionControl.Never,
): ComponentPlan = buildComponentPlan(projections, preferFinite, cancellation)

internal fun Problem.buildComponentPlan(
    projections: PreparedFactorProjections,
    preferFinite: Boolean = false,
    cancellation: ExecutionControl,
    retained: RetainedLinearEncoding? = null,
    preparationBudget: PresolveBudget? = null,
): ComponentPlan {
    projections.requireSource(this)
    if (preferFinite) {
        return ComponentPlan(
            source = this,
            intOwners = Array(numIntVars) { IntVariableOwner.CP },
            factorOwners = null,
            theoryPipeline = ProblemPipeline.FINITE_CP,
            factorProjections = projections,
        )
    }
    val intOwners = Array(numIntVars) { variable ->
        if (intBounds.hasLower(variable) && intBounds.hasUpper(variable)) IntVariableOwner.CP
        else IntVariableOwner.THEORY
    }
    val stop = cancellation.encodingPreparationScope()
    val failures = LinkedHashMap<EncodingTarget, EncoderFailure>()
    fun install(target: EncodingTarget, indices: List<Int>, onDecline: (EncoderDecline) -> Unit): Problem? =
        preparationBudget.observePreparation(PresolvePreparationStage.SOURCE_ROWS, PresolveLane.SOURCE, this, stop) {
                token,
                _,
            ->
            retained?.model(target, indices, token) ?: projections.requestEncoders(
                target, indices, cancellation = token, completeFiniteConditions = true,
                onFailure = { failures[target] = it }, onDecline = onDecline,
            )?.let {
                projections.linearTheoryModel(it, onDecline)
            }
        }
    var initialResourceDecline = false
    var fullLinearDecline: EncoderDecline? = null
    var fullDifferenceDecline: EncoderDecline? = null
    var preparationStopped = false
    val canEncodeLinear = BooleanArray(factors.size)
    var allLinearEligible = true
    for (index in factors.indices) {
        if (stop.stoppedAfter()) {
            preparationStopped = true
            break
        }
        val eligible = projections.encoderForRequest(index, EncodingTarget.LINEAR)?.enforcesSource == true ||
            projections.conditionedLinearSupported(index, stop)
        canEncodeLinear[index] = eligible
        if (!eligible) allLinearEligible = false
    }
    val hasOpenInt = intOwners.any { it == IntVariableOwner.THEORY }
    val customDifference = numRealVars == 0 && projections.providers.encoder != null &&
        projections.providers.encoder !== BuiltInEncoderProvider
    val mayBeJointFinite = !preparationStopped && numRealVars == 0 && !hasOpenInt
    val allFactors = if (mayBeJointFinite && (allLinearEligible || customDifference)) factors.indices.toList() else null
    // Full-model LINEAR encoding is needed only for the pure-finite joint-theory route and only when every factor is
    // eligible; open/real models encode the connected fragment once after BFS.
    val linear = if (allFactors != null && allLinearEligible) {
        install(EncodingTarget.LINEAR, allFactors) {
            fullLinearDecline = it
            if (it == EncoderDecline.RESOURCE) initialResourceDecline = true
        }
    } else null
    val difference = if (allFactors == null || !customDifference || linear.exactLinearRoute() != null) null
    else install(EncodingTarget.DIFFERENCE, allFactors) {
        fullDifferenceDecline = it
        if (it == EncoderDecline.RESOURCE) initialResourceDecline = true
    }
    val completeTheory = linear.exactLinearRoute() ?: difference.exactLinearRoute()
    val factorOwners = Array(factors.size) { index ->
        val factor = factors[index]
        when {
            factor is Clause && projections.usesBuiltInPropagation(index) -> FactorOwner.SHARED
            factor.variables.reals.isEmpty() && factor.intVars.all { intOwners[it] == IntVariableOwner.CP } &&
                projections.capabilities(index).propagation != PropagationCapability.UNSUPPORTED ->
                FactorOwner.CP
            canEncodeLinear[index] -> FactorOwner.THEORY
            else -> FactorOwner.CP
        }
    }
    val relevantIntegers = BooleanArray(numIntVars) { intOwners[it] == IntVariableOwner.THEORY }
    val encoded = BooleanArray(factors.size) { factorOwners[it] == FactorOwner.THEORY }
    val jointFinite = mayBeJointFinite && completeTheory != null
    if (!preparationStopped) {
        if (jointFinite) {
            relevantIntegers.fill(true)
            for (index in factors.indices) {
                if (stop.stoppedAfter()) {
                    preparationStopped = true
                    break
                }
                if (canEncodeLinear[index] && factors[index].intVars.isNotEmpty()) encoded[index] = true
            }
        } else {
            val intQueue = IntArrayList()
            for (v in 0 until numIntVars) {
                if (relevantIntegers[v]) intQueue.add(v)
            }
            for (index in factors.indices) {
                if (stop.stoppedAfter()) {
                    preparationStopped = true
                    break
                }
                if (!canEncodeLinear[index]) continue
                val factor = factors[index]
                if (!encoded[index] && factor.variables.reals.isEmpty()) continue
                encoded[index] = true
                for (variable in factor.intVars) {
                    if (!relevantIntegers[variable]) {
                        relevantIntegers[variable] = true
                        intQueue.add(variable)
                    }
                }
            }
            if (!preparationStopped && intQueue.size > 0) {
                val intVarToFactors = arrayOfNulls<IntArrayList>(numIntVars)
                for (index in factors.indices) {
                    if (stop.stoppedAfter()) {
                        preparationStopped = true
                        break
                    }
                    if (!canEncodeLinear[index] || encoded[index]) continue
                    for (variable in factors[index].intVars) {
                        val list = intVarToFactors[variable] ?: IntArrayList().also { intVarToFactors[variable] = it }
                        list.add(index)
                    }
                }
                var head = 0
                while (!preparationStopped && head < intQueue.size) {
                    val variable = intQueue[head++]
                    val incident = intVarToFactors[variable] ?: continue
                    if (stop.stoppedAfter(incident.size.toLong() + 1L)) {
                        preparationStopped = true
                        break
                    }
                    for (k in 0 until incident.size) {
                        val factorIndex = incident[k]
                        if (encoded[factorIndex]) continue
                        encoded[factorIndex] = true
                        for (nextVar in factors[factorIndex].intVars) {
                            if (!relevantIntegers[nextVar]) {
                                relevantIntegers[nextVar] = true
                                intQueue.add(nextVar)
                            }
                        }
                    }
                }
            }
        }
    }
    val unownedOpenColumn = factors.indices.firstNotNullOfOrNull { index ->
        if (factorOwners[index] != FactorOwner.CP) null
        else factors[index].intVars.firstOrNull { intOwners[it] == IntVariableOwner.THEORY }
    }
    val unownedRealFactor = factors.indices.any { index ->
        factorOwners[index] == FactorOwner.CP && factors[index].variables.reals.isNotEmpty()
    }
    val needsArithmetic = hasOpenInt || encoded.any { it } || numRealVars != 0
    val kept = if (!preparationStopped && needsArithmetic) {
        factors.indices.filter { encoded[it] || factorOwners[it] == FactorOwner.SHARED }
    } else emptyList()
    val differenceKept = if (!preparationStopped && needsArithmetic) {
        kept.filter { factorOwners[it] != FactorOwner.SHARED }
    } else emptyList()
    var linearDecline: EncoderDecline? = null
    var differenceDecline: EncoderDecline? = null
    // These lists are ordered subsets of the original indices; equal size retains the complete scope.
    val fragment = when {
        preparationStopped -> {
            linearDecline = EncoderDecline.RESOURCE
            null
        }
        !needsArithmetic -> null
        !initialResourceDecline && linear != null && kept.size == factors.size -> {
            if (stop.stoppedAfter()) {
                preparationStopped = true
                linearDecline = EncoderDecline.RESOURCE
                null
            } else linear
        }
        else -> install(EncodingTarget.LINEAR, kept) { linearDecline = it }
    }
    val differenceFragment = when {
        preparationStopped -> {
            differenceDecline = EncoderDecline.RESOURCE
            null
        }
        !needsArithmetic || !customDifference || fragment.exactLinearRoute() != null -> null
        !initialResourceDecline && difference != null && kept.size == factors.size -> {
            if (stop.stoppedAfter()) {
                preparationStopped = true
                differenceDecline = EncoderDecline.RESOURCE
                null
            } else difference
        }
        else -> install(EncodingTarget.DIFFERENCE, differenceKept) { differenceDecline = it }
    }
    val installed = fragment?.takeIf { it.exactLinearRoute() != null }
        ?: differenceFragment?.takeIf { it.exactLinearRoute() != null }
    val route = when {
        preparationStopped || stop() -> ProblemPipeline.UNSUPPORTED_OPEN
        unownedOpenColumn != null || unownedRealFactor -> ProblemPipeline.UNSUPPORTED_OPEN
        !needsArithmetic -> ProblemPipeline.FINITE_CP
        else -> installed.exactLinearRoute() ?: ProblemPipeline.UNSUPPORTED_OPEN
    }
    val culprit = factors.indices.firstOrNull { index ->
        factorOwners[index] == FactorOwner.CP && (factors[index].variables.reals.isNotEmpty() ||
            factors[index].intVars.any { intOwners[it] == IntVariableOwner.THEORY })
    }
    if (route == ProblemPipeline.UNSUPPORTED_OPEN && culprit != null && !stop() &&
        failures[EncodingTarget.LINEAR]?.factorIndex != culprit
    ) projections.requestEncoders(EncodingTarget.LINEAR, listOf(culprit), cancellation = stop,
        completeFiniteConditions = true, onFailure = { failures[EncodingTarget.LINEAR] = it })
    return ComponentPlan(this, intOwners, factorOwners, route,
        unownedOpenColumn?.let { unplaceable(it, projections, factorOwners) }, projections, encoded,
        installed?.takeUnless { preparationStopped || stop() },
        if (route != ProblemPipeline.UNSUPPORTED_OPEN) null
        else if (preparationStopped || stop() || linearDecline == EncoderDecline.RESOURCE ||
            differenceDecline == EncoderDecline.RESOURCE) EncoderDecline.RESOURCE
        else linearDecline ?: differenceDecline ?: fullLinearDecline ?: fullDifferenceDecline,
        if (route == ProblemPipeline.UNSUPPORTED_OPEN) failures[EncodingTarget.LINEAR] else null,
        installedTarget = if (installed != null && installed === differenceFragment)
            EncodingTarget.DIFFERENCE else EncodingTarget.LINEAR)
}

// Whether both factors state one row up to its right-hand side and strictness. The least common denominator that
// clears an exact row covers its right-hand side, so its coefficients may be rescaled.
private fun Factor.restates(other: Factor): Boolean = when {
    this is Linear && other is Linear -> {
        val own = constants
        val others = other.constants
        isPlainIntegerRow && other.isPlainIntegerRow && op == other.op && vars.contentEquals(other.vars) &&
            own is IntegralConstants && others is IntegralConstants &&
            vars.indices.all { own.exactCoeff(it) == others.exactCoeff(it) }
    }

    this is ExactSearchRow && other is ExactSearchRow ->
        size == other.size && relation == other.relation && (0 until size).all {
            ref(it) == other.ref(it) && constants.exactCoeff(it) * other.constants.exactCoeff(0) ==
                other.constants.exactCoeff(it) * constants.exactCoeff(0)
        }

    else -> false
}

private fun Problem?.exactLinearRoute(): ProblemPipeline? = when {
    this == null -> null
    supportsExactLra() || supportsExactBooleanRelations() -> ProblemPipeline.EXACT_LRA
    supportsExactLira() -> ProblemPipeline.EXACT_LIRA
    else -> null
}

private fun IntBounds.projectedBounds(columns: IntArray): IntBounds {
    val openLower = if (hasOpenSides) BooleanArray(columns.size) { isOpenLower(columns[it]) } else null
    val openUpper = if (hasOpenSides) BooleanArray(columns.size) { isOpenUpper(columns[it]) } else null
    return IntBounds.fromFiniteBounds(
        lowerBounds = LongArray(columns.size) { if (openLower?.get(it) == true) 0L else lower(columns[it]) },
        upperBounds = LongArray(columns.size) { if (openUpper?.get(it) == true) 0L else upper(columns[it]) },
        openLo = openLower,
        openHi = openUpper,
        packedOpenLo = null,
        packedOpenHi = null,
    )
}

// The column no lane could own, and the first factor that demanded it be finite.
//
// A refusal that names only the model leaves nothing to act on: the column has no bound for CP to index,
// and some factor no theory holds reads it. Which factor that is decides the remedy — bound the column,
// or state a decomposition for that global the theories can take.
private fun unplaceable(
    column: Int,
    projections: PreparedFactorProjections,
    factorOwners: Array<FactorOwner>,
): UnplaceableColumn {
    val factors = projections.problem.factors
    val culprit = factors.indices.firstOrNull { index ->
        factorOwners[index] == FactorOwner.CP && factors[index].variables.ints.any { it == column }
    } ?: -1
    return UnplaceableColumn(
        column,
        culprit.takeIf { it >= 0 },
        factors.getOrNull(culprit)?.let { it::class.simpleName },
    )
}

/** Why a model has no route; see [ComponentPlan.unplaceable]. */
class UnplaceableColumn(
    /** Integer column with no finite bound that a domain-requiring factor reads. */
    val column: Int,
    /** Index of the factor demanding it, or null when none was found. */
    val factorIndex: Int?,
    /** That factor's type name, for a diagnostic that names the constraint. */
    val factorKind: String?,
)
