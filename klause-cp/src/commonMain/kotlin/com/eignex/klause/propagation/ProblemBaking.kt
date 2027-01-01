package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.count.CountingRunner
import com.eignex.klause.count.CountingSupport
import com.eignex.klause.count.LeafCandidateCompleter
import com.eignex.klause.count.countingWith
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.isClausal
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.solver.resources.RootWorkMeter
import com.eignex.klause.solver.resources.rootConstructionEntries
import com.eignex.klause.solver.validation.finite.FinitePointCheck
import com.eignex.klause.util.ExecutionControl
import kotlin.coroutines.cancellation.CancellationException

@InternalKlauseApi
object CpRootBakeSupport : RootBakeSupport {
    override fun bakeRoot(
        problem: Problem,
        seedDeductions: PropagationResult,
        cancellation: ExecutionControl,
    ): RootBakeOutcome = rootBakeOutcome(problem, seedDeductions, cancellation)

    override fun usesCustomPropagation(selection: PreparedFactorProjections): Boolean =
        selection.providers.propagation !== BuiltInPropagationProjectionProvider

    override fun propagate(
        problem: BakedProblem,
        assumptions: Assumptions,
        cancellation: ExecutionControl,
    ): PropagationResult = problem.propagate(assumptions, cancellation)

    override fun isPropagationFactor(factor: Factor): Boolean = factor is Propagator

    override fun openPointChecker(
        problem: Problem,
        selection: PreparedFactorProjections?,
        cancellation: ExecutionControl,
        bake: Boolean,
    ): FinitePointChecker {
        val checked = when {
            selection != null -> problem.bake(selection.forEngineView(problem), cancellation)
            bake -> problem.bake(cancellation)
            else -> problem
        }
        val inner = FinitePointCheck(checked)
        return FinitePointChecker { candidate, control, assumptions ->
            inner.check(candidate, control, assumptions)
        }
    }
}

@InternalKlauseApi
object CpCountingSupport : CountingSupport {
    override fun open(problem: BakedProblem, completer: LeafCandidateCompleter?): CountingRunner =
        problem.countingWith(completer)
}

/**
 * Result of the propagation engine's root bake. A [BakedProblem] retains the deductions that
 * produced its folded domains; an unprojected [Problem] is propagated on demand.
 */
val Problem.baked: PropagationResult
    get() = if (this is BakedProblem) {
        rootDeductions
    } else {
        rootBake(
            this,
            PropagationResult.Implied.EMPTY,
            ExecutionControl.Never,
        )
    }

/**
 * Build the finite, root-propagated projection of this model's declared integer domains.
 *
 * A closed column's root domain is its declared range intersected with its stated values, including holes.
 * An empty intersection refutes the root. Open columns require the caller's finite fallback box.
 */
fun Problem.bake(cancellation: ExecutionControl = ExecutionControl.Never): BakedProblem =
    bakeSelected(null, cancellation, null)

/** Bake a private finite projection using the providers selected for this invocation. */
fun Problem.bake(providers: FactorProjectionProviders, cancellation: ExecutionControl =
    ExecutionControl.Never): BakedProblem =
    bakeSelected(providers, cancellation, null)

/** Bake private engine state while retaining the descriptors captured for this canonical source. */
fun Problem.bake(selection: PreparedFactorProjections, cancellation: ExecutionControl =
    ExecutionControl.Never): BakedProblem {
    selection.requireSource(this)
    return bakeSelected(selection.providers, cancellation, selection)
}

@InternalKlauseApi
fun Problem.bakeOptimizationRoot(
    selection: PreparedFactorProjections,
    cancellation: ExecutionControl,
): BakedProblem {
    selection.requireSource(this)
    return bakeSelected(selection.providers, cancellation, selection, skipQuiescentNativeRoot = true)
}

@InternalKlauseApi
fun BakedProblem.reusesBake(
    providers: FactorProjectionProviders?,
    selection: PreparedFactorProjections?,
): Boolean = (selection == null && (providers == null || projectionProviders === providers)) ||
    (selection != null && selection === factorProjections) ||
    (projectionProviders == null && providers?.isBuiltInDefault == true)

private fun Problem.bakeSelected(
    providers: FactorProjectionProviders?,
    cancellation: ExecutionControl,
    selection: PreparedFactorProjections?,
    skipQuiescentNativeRoot: Boolean = false,
): BakedProblem {
    if (this is BakedProblem && reusesBake(providers, selection)) return this
    val reader = RootIntDomainReader(this)
    val domains = Array(numIntVars, reader::domain)
    val priorDeductions = (this as? BakedProblem)?.rootDeductions ?: PropagationResult.Implied.EMPTY
    val refuted = reader.refuted || hasEmptyRealDomain() || (this as? BakedProblem)?.rootDomainsRefuted == true
    val root = if (
        skipQuiescentNativeRoot && !refuted && selection?.nativePropagation == true &&
        priorDeductions !is PropagationResult.Unsat &&
        (priorDeductions as? PropagationResult.Implied)?.boolKeys?.isEmpty() != false
    ) {
        quiescentNativeRoot(cancellation)
    } else null
    return BakedProblem(
        settings = this.settings,
        semantics = this.semantics,
        numBoolVars = numBoolVars,
        numIntVars = numIntVars,
        intDomains = domains,
        factors = factors,
        seedDeductions = priorDeductions,
        cancellation = cancellation,
        impliedFactorMask = impliedFactorMask,
        hasSymmetryBreaking = hasSymmetryBreaking,
        numRealVars = numRealVars,
        realLower = realLower,
        realUpper = realUpper,
        modelBounds = intBounds,
        rootDomainRefutation = refuted,
        trustedRootDeductions = root,
        projectionProviders = providers,
        projectionSelection = selection?.let { it::projectedOnSameFactors },
        skipFactorValidation = true,
        booleanLayout = sourceLayout,
        rootBaker = CpRootBakeSupport,
        countingSupport = CpCountingSupport,
    )
}

@Suppress("LongParameterList")
@InternalKlauseApi
fun Problem.bakedWithTrustedRoot(
    domains: Array<IntDomain>,
    deductions: PropagationResult,
    complete: Boolean,
    refuted: Boolean = deductions is PropagationResult.Unsat,
    alreadyFolded: Boolean = true,
    cancellation: ExecutionControl = ExecutionControl.Never,
    selection: PreparedFactorProjections? = null,
): BakedProblem = BakedProblem(
    settings = this.settings,
    semantics = this.semantics,
    numBoolVars = numBoolVars,
    numIntVars = numIntVars,
    intDomains = domains,
    factors = factors,
    cancellation = cancellation,
    alreadyFolded = alreadyFolded,
    impliedFactorMask = impliedFactorMask,
    hasSymmetryBreaking = hasSymmetryBreaking,
    numRealVars = numRealVars,
    realLower = realLower,
    realUpper = realUpper,
    modelBounds = intBounds,
    rootDomainRefutation = refuted,
    trustedRootDeductions = deductions,
    trustedRootBakeComplete = complete,
    projectionProviders = selection?.providers,
    projectionSelection = selection?.let { it::projectedOnSameFactors },
    skipFactorValidation = true,
    booleanLayout = sourceLayout,
    rootBaker = CpRootBakeSupport,
    countingSupport = CpCountingSupport,
)

private fun Problem.quiescentNativeRoot(cancellation: ExecutionControl): PropagationResult? {
    if (!isClausal() || factors.any { (it as Clause).literals.size < 2 }) return null
    // Without a unit to seed the trail, no literal can wake a watch at this root.
    val meter = cancellation.accounting as? RootWorkMeter
    if (meter != null && meter.admitsNativeConstruction(this, cancellation)) {
        meter.construction(rootConstructionEntries())
        meter.propagation(2L * numFactors)
    }
    return PropagationResult.Implied.EMPTY
}

/** Run deductive propagation against [assumptions] through the propagation engine. */
fun Problem.propagate(
    assumptions: Assumptions = Assumptions.None,
    cancellation: ExecutionControl = ExecutionControl.Never,
    skipExpensiveBake: Boolean = false,
): PropagationResult {
    val layout = sourceLayout
    val pins = layout?.let { NumberedBooleanScope(it, assumptions).compact } ?: assumptions
    val result = runRootPropagation(this, pins, cancellation, skipExpensiveBake) ?: PropagationResult.Implied.EMPTY
    if (layout == null) return result
    return when (result) {
        is PropagationResult.Implied -> {
            val active = result.boolKeys.indexOfFirst { it >= layout.active }
                .let { if (it < 0) result.numBools else it }
            PropagationResult.Implied(
                IntArray(active) { layout.sourceId(result.boolKeys[it]) },
                result.boolValues.copyOf(active),
                result.intKeys,
                result.intValues,
                result.deductions,
            )
        }
        is PropagationResult.Unsat -> {
            val bools = result.conflictBools
            if (bools.isEmpty()) {
                result
            } else {
                var active = 0
                for (col in bools) if (col in 0 until layout.active) active++
                val mapped = IntArray(active)
                var next = 0
                for (col in bools) if (col in 0 until layout.active) mapped[next++] = layout.sourceId(col)
                PropagationResult.Unsat(
                    conflictBools = mapped,
                    conflictInts = result.conflictInts,
                    conflictLevels = result.conflictLevels,
                    conflictFactors = result.conflictFactors,
                    learnedClause = result.learnedClausePayload,
                )
            }
        }
    }
}

@Suppress("ThrowsCount") // Each preparation stage must finish before the replacement root is published.
@InternalKlauseApi
fun BakedProblem.conditionedRoot(assumptions: Assumptions, token: ExecutionControl): BakedProblem {
    if (token()) throw CancellationException("root preparation cancelled")
    val state = PropagationState(
        PropagationProblem(this),
        (rootDeductions as? PropagationResult.Implied)?.toAssumptions() ?: Assumptions.None,
    )
    val seeded = state.seeded && state.seedAssumptions(assumptions)
    val conflict = if (seeded) state.runToFixpoint(allFactors = true, cancellation = token) else null
    if (state.runCancelled || token()) throw CancellationException("root preparation cancelled")
    val deductions = if (rootDeductions is PropagationResult.Unsat || !seeded || conflict != null) {
        PropagationResult.Unsat()
    } else {
        val keys = (0 until numBoolVars).filter { state.boolValues[it] != null }.toIntArray()
        PropagationResult.Implied(
            boolKeys = keys,
            boolValues = BooleanArray(keys.size) { state.boolValues[keys[it]]!! },
            intKeys = intArrayOf(),
            intValues = longArrayOf(),
        )
    }
    val conditioned = BakedProblem.overSameColumns(
        this, state.intDomains.copyOf(), factors,
        seedDeductions = deductions,
        rootDomainRefutation = rootDomainsRefuted,
        impliedFactorMask = impliedFactorMask,
        modelBounds = intBounds,
        cancellation = token,
        projectionSelection = factorProjections?.let { it::projectedOnSameFactors },
    )
    if (token()) throw CancellationException("root preparation cancelled")
    return conditioned
}
