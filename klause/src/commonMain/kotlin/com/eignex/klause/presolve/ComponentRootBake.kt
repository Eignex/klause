package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.isClausal
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.RootBakeOutcome
import com.eignex.klause.propagation.RootIntDomainReader
import com.eignex.klause.propagation.bakedWithTrustedRoot
import com.eignex.klause.propagation.rootBakeOutcome
import com.eignex.klause.solution.DeducedRestrictions
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.saturatedMul

internal sealed interface ComponentBakeResult {
    class Ready(val baked: BakedProblem) : ComponentBakeResult
    data object Interrupted : ComponentBakeResult
    data object Fallback : ComponentBakeResult
}

internal class ProjectedSubProblem(
    val problem: Problem,
    val bools: IntArray,
    val ints: IntArray,
    val reals: IntArray,
)

internal sealed interface ProbeComponentProjection {
    data object NoneToProbe : ProbeComponentProjection
    class Subset(val projected: ProjectedSubProblem) : ProbeComponentProjection
    data object WholeModel : ProbeComponentProjection
}

private const val CLAUSAL_BCP_POLL_BATCH: Long = CLAUSE_SCAN_POLL_MASK.toLong() + 1L

@Suppress("LargeClass", "TooManyFunctions")
internal object ComponentRootBake {

    private fun exceedsProjectionShare(active: Int, total: Int): Boolean =
        active.toLong() * 100L > total.toLong() * COMPONENT_PROJECTION_MAX_ACTIVE_PERCENT

    fun supportsDefault(selection: PreparedFactorProjections?, problem: Problem): Boolean {
        val defaultSelection = selection == null ||
            (selection.providers === FactorProjectionProviders.Default && !selection.hasEncoderRequirements)
        val defaultBaked = problem !is BakedProblem ||
            problem.projectionProviders == null ||
            problem.projectionProviders === FactorProjectionProviders.Default
        return defaultSelection && defaultBaked
    }

    // Component-aware initial root bake for `FINITE_ROOT_BAKE`: elides quiescent pure-clausal components and
    // unread columns, and runs lean one-shot level-0 BCP on multi-component clausal models instead of building
    // persistent search watchlists across every disconnected component.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    fun bakeRoot(
        prebaked: Problem,
        selected: PreparedFactorProjections?,
        budget: PresolveBudget?,
        token: ExecutionControl,
    ): ComponentBakeResult {
        if (prebaked.numFactors < 2 || !supportsDefault(selected, prebaked)) return ComponentBakeResult.Fallback
        val prior = (prebaked as? BakedProblem)?.rootDeductions
        val reader = RootIntDomainReader(prebaked)
        val domains = Array(prebaked.numIntVars, reader::domain)
        val refuted = reader.refuted || prebaked.hasEmptyRealDomain() ||
            (prebaked as? BakedProblem)?.rootDomainsRefuted == true
        if (refuted || prior is PropagationResult.Unsat) {
            val unsat = (prior as? PropagationResult.Unsat) ?: PropagationResult.Unsat()
            return ComponentBakeResult.Ready(
                prebaked.bakedWithTrustedRoot(
                    domains = domains,
                    deductions = unsat,
                    complete = true,
                    refuted = true,
                    alreadyFolded = false,
                    cancellation = token,
                    selection = selected,
                ),
            )
        }
        val priorImplied = prior as? PropagationResult.Implied
        val clausal = prebaked.isClausal()
        // For mixed/non-clausal models, only quiescent pure-clausal components can be elided at initial bake.
        // Skip component partitioning entirely when too few clauses exist to trim a meaningful share.
        if (!clausal) {
            var clauseCount = 0
            for (f in prebaked.factors) if (f is Clause) clauseCount++
            if (exceedsProjectionShare(prebaked.numFactors - clauseCount, prebaked.numFactors)) {
                return ComponentBakeResult.Fallback
            }
        }
        val partition = partitionComponents(
            problem = prebaked,
            token = token,
            isFactorActive = { _, factor ->
                if (factor is Clause) {
                    factor.literals.size == 1 || hasPinnedBool(factor, priorImplied)
                } else {
                    true
                }
            },
            hasEmptyClause = { factor -> factor is Clause && !factor.tautological && factor.literals.isEmpty() },
        ) ?: return if (token()) ComponentBakeResult.Interrupted else ComponentBakeResult.Fallback

        if (partition.emptyClauseFound) {
            return ComponentBakeResult.Ready(
                prebaked.bakedWithTrustedRoot(
                    domains = domains,
                    deductions = PropagationResult.Unsat(),
                    complete = true,
                    refuted = true,
                    alreadyFolded = false,
                    cancellation = token,
                    selection = selected,
                ),
            )
        }

        // Single-component models keep the ordinary whole-model root bake path unless unread columns are dropped.
        if (partition.componentCount < 2 &&
            partition.activeFactors.size == prebaked.numFactors &&
            partition.usedVars == prebaked.numBoolVars + prebaked.numIntVars + prebaked.numRealVars
        ) {
            return ComponentBakeResult.Fallback
        }

        // Every component is pure-clausal with no unit clauses and no seeded pins.
        if (partition.activeFactors.isEmpty()) {
            if (partition.componentCount < 2) return ComponentBakeResult.Fallback
            return ComponentBakeResult.Ready(
                prebaked.bakedWithTrustedRoot(
                    domains = domains,
                    deductions = priorImplied ?: PropagationResult.Implied.EMPTY,
                    complete = true,
                    refuted = false,
                    alreadyFolded = false,
                    cancellation = token,
                    selection = selected,
                ),
            )
        }

        // Multi-component pure-clausal models run lean one-shot level-0 BCP over active components only.
        if (clausal && partition.componentCount >= 2) {
            val outcome = if (partition.activeFactors.size == prebaked.numFactors &&
                partition.usedVars == prebaked.numBoolVars
            ) {
                clausalRootBake(prebaked.factors, prebaked.numBoolVars, priorImplied, token)
            } else {
                val projected = projectSubset(prebaked, domains, partition.activeFactors, token)
                    ?: return ComponentBakeResult.Interrupted
                val subSeed = projectBoolSeed(priorImplied, projected.bools)
                val subOutcome = clausalRootBake(projected.problem.factors, projected.bools.size, subSeed, token)
                if (!subOutcome.complete) return ComponentBakeResult.Interrupted
                liftOutcome(subOutcome, priorImplied, projected.bools, projected.ints)
            }
            if (!outcome.complete) return ComponentBakeResult.Interrupted
            return ComponentBakeResult.Ready(
                prebaked.bakedWithTrustedRoot(
                    domains = domains,
                    deductions = outcome.result,
                    complete = true,
                    refuted = outcome.result is PropagationResult.Unsat,
                    alreadyFolded = false,
                    cancellation = token,
                    selection = selected,
                ),
            )
        }

        val totalVars = prebaked.numBoolVars + prebaked.numIntVars + prebaked.numRealVars
        if (exceedsProjectionShare(partition.activeFactors.size, prebaked.numFactors) &&
            exceedsProjectionShare(partition.usedVars, totalVars)
        ) {
            return ComponentBakeResult.Fallback
        }

        val projected = projectSubset(prebaked, domains, partition.activeFactors, token)
            ?: return ComponentBakeResult.Interrupted
        if (budget?.admitsRootConstruction(
                projected.problem, token, nativeWatches = projected.problem.isClausal(),
            ) == false
        ) {
            return ComponentBakeResult.Interrupted
        }
        val subSeed = projectBoolSeed(priorImplied, projected.bools)
        val subOutcome = rootBakeOutcome(projected.problem, subSeed, token)
        val lifted = liftOutcome(subOutcome, priorImplied, projected.bools, projected.ints)
        return ComponentBakeResult.Ready(
            prebaked.bakedWithTrustedRoot(
                domains = domains,
                deductions = lifted.result,
                complete = lifted.complete,
                refuted = lifted.result is PropagationResult.Unsat,
                alreadyFolded = false,
                cancellation = token,
                selection = selected,
            ),
        )
    }

    // Dirty-component post-presolve materialization for `FINITE_MATERIALIZATION`: when `base` already reached
    // root fixpoint, only components containing an added/modified factor or a variable whose domain/fixing
    // changed since `base` can derive new deductions. Clean components stay untouched.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    fun materializeDirtyComponents(
        base: BakedProblem,
        materialized: Problem,
        sourceIds: IntArrayList,
        domains: Array<IntDomain>,
        columns: MatrixColumns,
        budget: PresolveBudget?,
        token: ExecutionControl,
        keepProbingEligible: Boolean = false,
    ): ComponentBakeResult {
        if (!base.rootBakeComplete || !supportsDefault(base.factorProjections, base)) {
            return ComponentBakeResult.Fallback
        }
        val priorImplied = base.rootDeductions as? PropagationResult.Implied ?: return ComponentBakeResult.Fallback
        val numFactors = materialized.numFactors
        val numBools = materialized.numBoolVars
        val numInts = materialized.numIntVars
        val numReals = materialized.numRealVars

        val dirtyBool = BooleanArray(numBools)
        var anyDirtyVar = false
        ScanMeter(token).use { scan ->
            for (v in 0 until numBools) {
                if (!scan.visit(1)) return ComponentBakeResult.Interrupted
                if (v >= base.numBoolVars || columns.boolValueOrNull(v) != priorImplied.boolValueOrNull(v)) {
                    dirtyBool[v] = true
                    anyDirtyVar = true
                }
            }
            val dirtyInt = BooleanArray(numInts)
            for (v in 0 until numInts) {
                if (!scan.visit(1)) return ComponentBakeResult.Interrupted
                val cur = domains[v]
                val prev = base.rootIntDomain(v)
                if (cur !== prev && cur != prev) {
                    dirtyInt[v] = true
                    anyDirtyVar = true
                }
            }
            val dirtyReal = BooleanArray(numReals)
            for (r in 0 until numReals) {
                if (!scan.visit(1)) return ComponentBakeResult.Interrupted
                if (materialized.realLower[r] != base.realLower[r] || materialized.realUpper[r] != base.realUpper[r]) {
                    dirtyReal[r] = true
                    anyDirtyVar = true
                }
            }
            val dirtyFactor = BooleanArray(numFactors)
            var anyDirtyFactor = false
            for (fi in 0 until numFactors) {
                if (!scan.visit(1)) return ComponentBakeResult.Interrupted
                val srcId = sourceIds[fi]
                if (srcId !in base.factors.indices || materialized.factors[fi] !== base.factors[srcId]) {
                    dirtyFactor[fi] = true
                    anyDirtyFactor = true
                }
            }
            if (!scan.check()) return ComponentBakeResult.Interrupted

            val rawBoolFixings = columns.boolFixings()
            val boolFixings = rawBoolFixings as? PropagationResult.Implied ?: return ComponentBakeResult.Ready(
                BakedProblem.fromPresolvedRoot(
                    base = base,
                    domains = domains,
                    factors = materialized.factors.asList(),
                    deductions = rawBoolFixings,
                    cancellation = token,
                    realLower = materialized.realLower,
                    realUpper = materialized.realUpper,
                    numBoolVars = numBools,
                    rootBakeComplete = true,
                ),
            )
            if (!anyDirtyFactor && !anyDirtyVar) {
                return ComponentBakeResult.Ready(
                    BakedProblem.overSameColumns(
                        base = base,
                        domains = domains,
                        factors = materialized.factors,
                        trustedRootDeductions = boolFixings,
                        trustedRootBakeComplete = true,
                        alreadyFolded = !keepProbingEligible,
                        numBoolVars = numBools,
                        hasSymmetryBreaking = false,
                        realLower = materialized.realLower,
                        realUpper = materialized.realUpper,
                        cancellation = token,
                    ),
                )
            }

            if (numFactors == 0) {
                return ComponentBakeResult.Ready(
                    BakedProblem.overSameColumns(
                        base = base,
                        domains = domains,
                        factors = emptyArray(),
                        trustedRootDeductions = boolFixings,
                        trustedRootBakeComplete = true,
                        alreadyFolded = !keepProbingEligible,
                        numBoolVars = numBools,
                        hasSymmetryBreaking = false,
                        realLower = materialized.realLower,
                        realUpper = materialized.realUpper,
                        cancellation = token,
                    ),
                )
            }

            val partition = partitionComponents(
                problem = materialized,
                token = token,
                isFactorActive = { fi, factor ->
                    dirtyFactor[fi] || factorTouchesDirty(factor, dirtyBool, dirtyInt, dirtyReal)
                },
                hasEmptyClause = { factor -> factor is Clause && !factor.tautological && factor.literals.isEmpty() },
            ) ?: return if (token()) ComponentBakeResult.Interrupted else ComponentBakeResult.Fallback

            if (partition.emptyClauseFound) {
                return ComponentBakeResult.Ready(
                    BakedProblem.fromPresolvedRoot(
                        base = base,
                        domains = domains,
                        factors = materialized.factors.asList(),
                        deductions = PropagationResult.Unsat(),
                        cancellation = token,
                        realLower = materialized.realLower,
                        realUpper = materialized.realUpper,
                        numBoolVars = numBools,
                        rootBakeComplete = true,
                    ),
                )
            }

            if (partition.activeFactors.isEmpty()) {
                return ComponentBakeResult.Ready(
                    BakedProblem.overSameColumns(
                        base = base,
                        domains = domains,
                        factors = materialized.factors,
                        trustedRootDeductions = boolFixings,
                        trustedRootBakeComplete = true,
                        alreadyFolded = !keepProbingEligible,
                        numBoolVars = numBools,
                        hasSymmetryBreaking = false,
                        realLower = materialized.realLower,
                        realUpper = materialized.realUpper,
                        cancellation = token,
                    ),
                )
            }

            val clausalMulti = materialized.isClausal() && partition.componentCount >= 2
            val totalVars = numBools + numInts + numReals
            if (!clausalMulti &&
                exceedsProjectionShare(partition.activeFactors.size, numFactors) &&
                exceedsProjectionShare(partition.usedVars, totalVars)
            ) {
                return ComponentBakeResult.Fallback
            }

            val projected = projectSubset(materialized, domains, partition.activeFactors, token)
                ?: return ComponentBakeResult.Interrupted
            val subSeed = projectBoolSeedFromColumns(columns, projected.bools)
            val subOutcome = if (projected.problem.isClausal() && partition.componentCount >= 2) {
                clausalRootBake(projected.problem.factors, projected.bools.size, subSeed, token)
            } else {
                if (budget?.admitsRootConstruction(
                        projected.problem, token, nativeWatches = projected.problem.isClausal(),
                    ) == false
                ) {
                    return ComponentBakeResult.Interrupted
                }
                rootBakeOutcome(projected.problem, subSeed, token)
            }
            val lifted = liftOutcome(subOutcome, boolFixings, projected.bools, projected.ints)
            return ComponentBakeResult.Ready(
                BakedProblem.overSameColumns(
                    base = base,
                    domains = domains,
                    factors = materialized.factors,
                    trustedRootDeductions = lifted.result,
                    trustedRootBakeComplete = lifted.complete,
                    alreadyFolded = lifted.result is PropagationResult.Unsat,
                    numBoolVars = numBools,
                    hasSymmetryBreaking = false,
                    realLower = materialized.realLower,
                    realUpper = materialized.realUpper,
                    cancellation = token,
                ),
            )
        }
    }

    // Projects only the components containing at least one unfixed integer variable for bounded integer probing,
    // avoiding construction and fixpoint setup on already-fixed or Boolean-only components.
    @Suppress("ReturnCount")
    fun projectUnfixedIntComponents(
        problem: BakedProblem,
        base: PropagationResult.Implied,
        token: ExecutionControl,
    ): ProbeComponentProjection {
        if (problem.numIntVars == 0) return ProbeComponentProjection.NoneToProbe
        var anyUnfixed = false
        val unfixedInt = BooleanArray(problem.numIntVars) { v ->
            val open = !problem.rootIntDomain(v).isFixed && base.intValueOrNull(v) == null
            if (open) anyUnfixed = true
            open
        }
        if (!anyUnfixed) return ProbeComponentProjection.NoneToProbe
        if (problem.numFactors < 2 || !supportsDefault(problem.factorProjections, problem)) {
            return ProbeComponentProjection.WholeModel
        }
        val partition = partitionComponents(
            problem = problem,
            token = token,
            isFactorActive = { _, factor ->
                var active = false
                for (v in factor.intVars) {
                    if (unfixedInt[v]) {
                        active = true
                        break
                    }
                }
                active
            },
            hasEmptyClause = { false },
        ) ?: return ProbeComponentProjection.WholeModel
        if (partition.activeFactors.isEmpty()) return ProbeComponentProjection.NoneToProbe
        val totalVars = problem.numBoolVars + problem.numIntVars + problem.numRealVars
        if (exceedsProjectionShare(partition.activeFactors.size, problem.numFactors) &&
            exceedsProjectionShare(partition.usedVars, totalVars)
        ) {
            return ProbeComponentProjection.WholeModel
        }
        val projected = projectSubset(problem, problem.rootIntDomainsInPlace, partition.activeFactors, token)
            ?: return ProbeComponentProjection.NoneToProbe
        return ProbeComponentProjection.Subset(projected)
    }

    fun projectProbeSeed(
        base: PropagationResult.Implied,
        localBools: IntArray,
        localInts: IntArray,
        numParentBools: Int,
        numParentInts: Int,
    ): PropagationResult.Implied {
        val boolMap = IntArray(numParentBools) { -1 }
        for (i in localBools.indices) boolMap[localBools[i]] = i
        val intMap = IntArray(numParentInts) { -1 }
        for (i in localInts.indices) intMap[localInts[i]] = i

        val bKeys = IntArrayList()
        val bVals = ArrayList<Boolean>()
        for (i in base.boolKeys.indices) {
            val local = boolMap[base.boolKeys[i]]
            if (local >= 0) {
                bKeys.add(local)
                bVals.add(base.boolValues[i])
            }
        }
        val iKeys = IntArrayList()
        val iVals = LongArrayList()
        for (i in base.intKeys.indices) {
            val local = intMap[base.intKeys[i]]
            if (local >= 0) {
                iKeys.add(local)
                iVals.add(base.intValues[i])
            }
        }
        return PropagationResult.Implied(
            boolKeys = bKeys.toIntArray(),
            boolValues = BooleanArray(bVals.size) { bVals[it] },
            intKeys = iKeys.toIntArray(),
            intValues = iVals.toLongArray(),
            deductions = mapRestrictions(base.deductions, intMap),
        )
    }

    fun liftProbeResult(
        subResult: PropagationResult,
        parentBase: PropagationResult.Implied,
        localBools: IntArray,
        localInts: IntArray,
    ): PropagationResult {
        if (subResult is PropagationResult.Unsat) return subResult
        val implied = subResult as PropagationResult.Implied
        val lifted = PropagationResult.Implied(
            boolKeys = IntArray(implied.boolKeys.size) { localBools[implied.boolKeys[it]] },
            boolValues = implied.boolValues,
            intKeys = IntArray(implied.intKeys.size) { localInts[implied.intKeys[it]] },
            intValues = implied.intValues,
            deductions = liftRestrictions(implied.deductions, localInts),
        )
        return parentBase.merge(lifted)
    }

    private class ComponentPartition(
        val componentCount: Int,
        val activeFactors: IntArray,
        val usedVars: Int,
        val emptyClauseFound: Boolean,
    )

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun partitionComponents(
        problem: Problem,
        token: ExecutionControl,
        isFactorActive: (Int, Factor) -> Boolean,
        hasEmptyClause: (Factor) -> Boolean,
    ): ComponentPartition? {
        val factors = problem.factors
        val numFactors = factors.size
        if (numFactors == 0) return ComponentPartition(0, emptyIntArray(), 0, false)
        val hasInts = problem.numIntVars > 0
        val hasReals = problem.numRealVars > 0
        val sets = IntDisjointSet(numFactors)
        val boolOwner = IntArray(problem.numBoolVars) { -1 }
        val intOwner = IntArray(problem.numIntVars) { -1 }
        val realOwner = IntArray(problem.numRealVars) { -1 }
        val factorActive = BooleanArray(numFactors)
        var components = numFactors
        var usedVars = 0

        fun connect(owners: IntArray, variable: Int, fi: Int) {
            val prev = owners[variable]
            if (prev < 0) {
                owners[variable] = fi
                usedVars++
            } else {
                val r1 = sets.find(fi)
                val r2 = sets.find(prev)
                if (r1 != r2) {
                    sets.union(r1, r2)
                    components--
                }
            }
        }

        ScanMeter(token).use { scan ->
            for (fi in 0 until numFactors) {
                val factor = factors[fi]
                if (factor is Propagator) return null
                if (hasEmptyClause(factor)) return ComponentPartition(components, emptyIntArray(), usedVars, true)
                if (factor is Clause && !factor.tautological) {
                    val lits = factor.literals
                    if (!scan.visit(1L + lits.size)) return null
                    for (k in lits.indices) connect(boolOwner, Lit.variable(lits[k]), fi)
                } else {
                    val bvs = factor.boolVars
                    val ivs = if (hasInts) factor.intVars else emptyIntArray()
                    val rvs = if (hasReals) factor.variables.reals else emptyIntArray()
                    if (!scan.visit(1L + bvs.size + ivs.size + rvs.size)) return null
                    for (v in bvs) connect(boolOwner, v, fi)
                    for (v in ivs) connect(intOwner, v, fi)
                    for (r in rvs) connect(realOwner, r, fi)
                }
                if (isFactorActive(fi, factor)) factorActive[fi] = true
            }
            val activeRoot = BooleanArray(numFactors)
            for (fi in 0 until numFactors) {
                if (!scan.visit(1)) return null
                if (factorActive[fi]) activeRoot[sets.find(fi)] = true
            }
            var activeCount = 0
            for (fi in 0 until numFactors) {
                if (activeRoot[sets.find(fi)]) activeCount++
            }
            val activeFactors = IntArray(activeCount)
            var out = 0
            for (fi in 0 until numFactors) {
                if (activeRoot[sets.find(fi)]) activeFactors[out++] = fi
            }
            if (!scan.check()) return null
            return ComponentPartition(components, activeFactors, usedVars, false)
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun projectSubset(
        source: Problem,
        domains: Array<IntDomain>,
        indices: IntArray,
        token: ExecutionControl,
    ): ProjectedSubProblem? {
        val numBools = source.numBoolVars
        val numInts = source.numIntVars
        val numReals = source.numRealVars
        val boolSeen = BooleanArray(numBools)
        val intSeen = BooleanArray(numInts)
        val realSeen = BooleanArray(numReals)
        val factors = source.factors
        ScanMeter(token).use { scan ->
            for (fi in indices) {
                val factor = factors[fi]
                if (factor is Clause && !factor.tautological) {
                    val lits = factor.literals
                    if (!scan.visit(1L + lits.size)) return null
                    for (lit in lits) boolSeen[Lit.variable(lit)] = true
                } else {
                    val bvs = factor.boolVars
                    val ivs = if (numInts > 0) factor.intVars else emptyIntArray()
                    val rvs = if (numReals > 0) factor.variables.reals else emptyIntArray()
                    if (!scan.visit(1L + bvs.size + ivs.size + rvs.size)) return null
                    for (v in bvs) boolSeen[v] = true
                    for (v in ivs) intSeen[v] = true
                    for (r in rvs) realSeen[r] = true
                }
            }
            if (!scan.visit(numBools.toLong() + numInts + numReals)) return null
            val boolMap = IntArray(numBools) { -1 }
            val localBoolsList = IntArrayList()
            for (v in 0 until numBools) {
                if (boolSeen[v]) {
                    boolMap[v] = localBoolsList.size
                    localBoolsList.add(v)
                }
            }
            val intMap = IntArray(numInts) { -1 }
            val localIntsList = IntArrayList()
            for (v in 0 until numInts) {
                if (intSeen[v]) {
                    intMap[v] = localIntsList.size
                    localIntsList.add(v)
                }
            }
            val realMap = IntArray(numReals) { -1 }
            val localRealsList = IntArrayList()
            for (r in 0 until numReals) {
                if (realSeen[r]) {
                    realMap[r] = localRealsList.size
                    localRealsList.add(r)
                }
            }
            val localBools = localBoolsList.toIntArray()
            val localInts = localIntsList.toIntArray()
            val localReals = localRealsList.toIntArray()
            val remap = VarRemap.borrowed(boolMap, intMap, realMap)
            val subFactors = Array(indices.size) { k ->
                if (!scan.visit(1)) return null
                factors[indices[k]].remap(remap)
            }
            val subDomains = Array(localInts.size) { domains[localInts[it]] }
            val openLo = if (localInts.isEmpty()) null else BooleanArray(localInts.size) {
                !source.intBounds.hasLower(localInts[it])
            }
            val openHi = if (localInts.isEmpty()) null else BooleanArray(localInts.size) {
                !source.intBounds.hasUpper(localInts[it])
            }
            val subProblem = Problem(
                numBoolVars = localBools.size,
                numIntVars = localInts.size,
                declaredIntDomains = SourceIntDomains.ofDomains(
                    domains = subDomains,
                    shared = true,
                    openLo = openLo,
                    openHi = openHi,
                ),
                factors = subFactors,
                impliedFactorMask = source.impliedFactorMask?.let { mask ->
                    BooleanArray(indices.size) { mask[indices[it]] }
                },
                hasSymmetryBreaking = false,
                numRealVars = localReals.size,
                realLower = DoubleArray(localReals.size) { source.realLower[localReals[it]] },
                realUpper = DoubleArray(localReals.size) { source.realUpper[localReals[it]] },
                settings = source.settings,
                semantics = source.semantics,
                skipFactorValidation = true,
            )
            if (!scan.check()) return null
            return ProjectedSubProblem(subProblem, localBools, localInts, localReals)
        }
    }

    // One-shot level-0 two-watched-literal BCP over pure clauses using flat primitive watch lists, avoiding
    // persistent search watchlists, reasons, and learned-clause metadata during presolve root baking.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    internal fun clausalRootBake(
        clauses: Array<Factor>,
        numBoolVars: Int,
        seed: PropagationResult.Implied?,
        control: ExecutionControl,
    ): RootBakeOutcome {
        val truth = ByteArray(numBoolVars)
        val trail = IntArrayList()

        fun isTrue(lit: Int): Boolean = truth[Lit.variable(lit)].toInt() == if (Lit.isPositive(lit)) 2 else 1
        fun isFalse(lit: Int): Boolean = truth[Lit.variable(lit)].toInt() == if (Lit.isPositive(lit)) 1 else 2

        fun assign(lit: Int): Boolean {
            val v = Lit.variable(lit)
            val want: Byte = if (Lit.isPositive(lit)) 2 else 1
            val cur = truth[v]
            if (cur == want) return true
            if (cur.toInt() != 0) return false
            truth[v] = want
            trail.add(lit)
            return true
        }

        if (seed != null) {
            for (i in seed.boolKeys.indices) {
                if (!assign(Lit.make(seed.boolKeys[i], seed.boolValues[i]))) {
                    return RootBakeOutcome(PropagationResult.Unsat(), complete = true)
                }
            }
        }

        var visits = 0L
        fun checkBudget(units: Long): Boolean {
            visits += units
            if (visits < CLAUSAL_BCP_POLL_BATCH) return true
            control.charge(saturatedMul(visits, CLAUSAL_ROOT_BCP_WORK_WEIGHT))
            visits = 0L
            return !control()
        }

        fun flushBudget() {
            if (visits > 0L) {
                control.charge(saturatedMul(visits, CLAUSAL_ROOT_BCP_WORK_WEIGHT))
                visits = 0L
            }
        }

        for (i in clauses.indices) {
            if (!checkBudget(1L)) {
                flushBudget()
                return RootBakeOutcome(seed ?: PropagationResult.Implied.EMPTY, complete = false)
            }
            val clause = clauses[i] as Clause
            if (clause.tautological) continue
            val lits = clause.literals
            when (lits.size) {
                0 -> {
                    flushBudget()
                    return RootBakeOutcome(PropagationResult.Unsat(), complete = true)
                }
                1 -> if (!assign(lits[0])) {
                    flushBudget()
                    return RootBakeOutcome(PropagationResult.Unsat(), complete = true)
                }
            }
        }

        if (trail.isEmpty()) {
            flushBudget()
            return RootBakeOutcome(PropagationResult.Implied.EMPTY, complete = true)
        }

        val activeLits = ArrayList<IntArray>()
        val watchPos0 = IntArrayList()
        val watchPos1 = IntArrayList()
        val watchHead = IntArray(2 * numBoolVars) { -1 }
        val watchEntry = IntArrayList()
        val watchNext = IntArrayList()

        fun linkWatch(lit: Int, cid: Int, slot: Int) {
            val node = watchEntry.size
            watchEntry.add((cid shl 1) or slot)
            watchNext.add(watchHead[lit])
            watchHead[lit] = node
        }

        for (i in clauses.indices) {
            val clause = clauses[i] as Clause
            if (clause.tautological) continue
            val lits = clause.literals
            if (lits.size <= 1) continue
            if (!checkBudget(1L + lits.size)) {
                flushBudget()
                return RootBakeOutcome(exportBools(truth, numBoolVars), complete = false)
            }
            var w0 = -1
            var w1 = -1
            var satisfied = false
            for (k in lits.indices) {
                val lit = lits[k]
                if (isTrue(lit)) {
                    satisfied = true
                    break
                }
                if (!isFalse(lit)) {
                    if (w0 < 0) w0 = k else if (w1 < 0) w1 = k
                }
            }
            if (satisfied) continue
            if (w0 < 0) {
                flushBudget()
                return RootBakeOutcome(PropagationResult.Unsat(), complete = true)
            }
            if (w1 < 0) {
                if (!assign(lits[w0])) {
                    flushBudget()
                    return RootBakeOutcome(PropagationResult.Unsat(), complete = true)
                }
                continue
            }
            val cid = activeLits.size
            activeLits.add(lits)
            watchPos0.add(w0)
            watchPos1.add(w1)
            linkWatch(lits[w0], cid, 0)
            linkWatch(lits[w1], cid, 1)
        }

        var head = 0
        while (head < trail.size) {
            val p = trail[head++]
            val falseLit = Lit.negate(p)
            var prev = -1
            var node = watchHead[falseLit]
            while (node >= 0) {
                val next = watchNext[node]
                if (!checkBudget(1L)) {
                    flushBudget()
                    return RootBakeOutcome(exportBools(truth, numBoolVars), complete = false)
                }
                val entry = watchEntry[node]
                val cid = entry ushr 1
                val slot = entry and 1
                val lits = activeLits[cid]
                val curIdx = if (slot == 0) watchPos0[cid] else watchPos1[cid]
                val otherIdx = if (slot == 0) watchPos1[cid] else watchPos0[cid]
                val otherLit = lits[otherIdx]
                if (isTrue(otherLit)) {
                    prev = node
                    node = next
                    continue
                }
                var replacement = -1
                val len = lits.size
                var offset = 1
                while (offset < len) {
                    if (!checkBudget(1L)) {
                        flushBudget()
                        return RootBakeOutcome(exportBools(truth, numBoolVars), complete = false)
                    }
                    val k = curIdx + offset
                    val idx = if (k < len) k else k - len
                    if (idx != otherIdx && !isFalse(lits[idx])) {
                        replacement = idx
                        break
                    }
                    offset++
                }
                if (replacement >= 0) {
                    if (slot == 0) watchPos0[cid] = replacement else watchPos1[cid] = replacement
                    if (prev < 0) watchHead[falseLit] = next else watchNext[prev] = next
                    val newLit = lits[replacement]
                    watchNext[node] = watchHead[newLit]
                    watchHead[newLit] = node
                    node = next
                    continue
                }
                if (isFalse(otherLit)) {
                    flushBudget()
                    return RootBakeOutcome(PropagationResult.Unsat(), complete = true)
                }
                if (!assign(otherLit)) {
                    flushBudget()
                    return RootBakeOutcome(PropagationResult.Unsat(), complete = true)
                }
                prev = node
                node = next
            }
        }

        flushBudget()
        return RootBakeOutcome(exportBools(truth, numBoolVars), complete = true)
    }

    private fun exportBools(truth: ByteArray, numBoolVars: Int): PropagationResult.Implied {
        var count = 0
        for (v in 0 until numBoolVars) if (truth[v].toInt() != 0) count++
        if (count == 0) return PropagationResult.Implied.EMPTY
        val keys = IntArray(count)
        val vals = BooleanArray(count)
        var out = 0
        for (v in 0 until numBoolVars) {
            val t = truth[v].toInt()
            if (t != 0) {
                keys[out] = v
                vals[out++] = t == 2
            }
        }
        return PropagationResult.Implied(keys, vals, emptyIntArray(), emptyLongArray())
    }

    private fun hasPinnedBool(clause: Clause, prior: PropagationResult.Implied?): Boolean {
        if (prior == null || prior.numBools == 0 || clause.tautological) return false
        for (lit in clause.literals) {
            if (prior.boolValueOrNull(Lit.variable(lit)) != null) return true
        }
        return false
    }

    private fun factorTouchesDirty(
        factor: Factor,
        dirtyBool: BooleanArray,
        dirtyInt: BooleanArray,
        dirtyReal: BooleanArray,
    ): Boolean {
        if (factor is Clause && !factor.tautological) {
            for (lit in factor.literals) if (dirtyBool[Lit.variable(lit)]) return true
            return false
        }
        for (v in factor.boolVars) if (dirtyBool[v]) return true
        for (v in factor.intVars) if (dirtyInt[v]) return true
        for (r in factor.variables.reals) if (dirtyReal[r]) return true
        return false
    }

    private fun projectBoolSeed(prior: PropagationResult.Implied?, localBools: IntArray): PropagationResult.Implied {
        if (prior == null || prior.numBools == 0 || localBools.isEmpty()) return PropagationResult.Implied.EMPTY
        val keys = IntArrayList()
        val vals = ArrayList<Boolean>()
        for (local in localBools.indices) {
            val value = prior.boolValueOrNull(localBools[local]) ?: continue
            keys.add(local)
            vals.add(value)
        }
        if (keys.isEmpty()) return PropagationResult.Implied.EMPTY
        return PropagationResult.Implied(
            keys.toIntArray(), BooleanArray(vals.size) { vals[it] }, emptyIntArray(), emptyLongArray(),
        )
    }

    private fun projectBoolSeedFromColumns(columns: MatrixColumns, localBools: IntArray): PropagationResult.Implied {
        if (localBools.isEmpty()) return PropagationResult.Implied.EMPTY
        val keys = IntArrayList()
        val vals = ArrayList<Boolean>()
        for (local in localBools.indices) {
            val value = columns.boolValueOrNull(localBools[local]) ?: continue
            keys.add(local)
            vals.add(value)
        }
        if (keys.isEmpty()) return PropagationResult.Implied.EMPTY
        return PropagationResult.Implied(
            keys.toIntArray(), BooleanArray(vals.size) { vals[it] }, emptyIntArray(), emptyLongArray(),
        )
    }

    private fun liftOutcome(
        subOutcome: RootBakeOutcome,
        parentBase: PropagationResult.Implied?,
        localBools: IntArray,
        localInts: IntArray,
    ): RootBakeOutcome {
        val result = subOutcome.result
        if (result is PropagationResult.Unsat) return RootBakeOutcome(result, complete = true)
        val implied = result as PropagationResult.Implied
        val lifted = PropagationResult.Implied(
            boolKeys = IntArray(implied.boolKeys.size) { localBools[implied.boolKeys[it]] },
            boolValues = implied.boolValues,
            intKeys = IntArray(implied.intKeys.size) { localInts[implied.intKeys[it]] },
            intValues = implied.intValues,
            deductions = liftRestrictions(implied.deductions, localInts),
        )
        val merged = if (parentBase == null || (parentBase.isEmpty && parentBase.deductions.isEmpty)) {
            lifted
        } else {
            parentBase.merge(lifted)
        }
        return RootBakeOutcome(merged, complete = subOutcome.complete || merged is PropagationResult.Unsat)
    }

    private fun liftRestrictions(deductions: DeducedRestrictions, localInts: IntArray): DeducedRestrictions {
        if (deductions.isEmpty) return DeducedRestrictions()
        return DeducedRestrictions(
            intMinKeys = IntArray(deductions.intMinKeys.size) { localInts[deductions.intMinKeys[it]] },
            intMinValues = deductions.intMinValues,
            intMaxKeys = IntArray(deductions.intMaxKeys.size) { localInts[deductions.intMaxKeys[it]] },
            intMaxValues = deductions.intMaxValues,
            intHoleVarIds = IntArray(deductions.intHoleVarIds.size) { localInts[deductions.intHoleVarIds[it]] },
            intHoleValues = deductions.intHoleValues,
            intSetKeys = IntArray(deductions.intSetKeys.size) { localInts[deductions.intSetKeys[it]] },
            intSetOffsets = deductions.intSetOffsets,
            intSetValues = deductions.intSetValues,
        )
    }

    private fun mapRestrictions(deductions: DeducedRestrictions, intMap: IntArray): DeducedRestrictions {
        if (deductions.isEmpty) return DeducedRestrictions()
        val minK = IntArrayList()
        val minV = LongArrayList()
        for (i in deductions.intMinKeys.indices) {
            val local = intMap[deductions.intMinKeys[i]]
            if (local >= 0) {
                minK.add(local)
                minV.add(deductions.intMinValues[i])
            }
        }
        val maxK = IntArrayList()
        val maxV = LongArrayList()
        for (i in deductions.intMaxKeys.indices) {
            val local = intMap[deductions.intMaxKeys[i]]
            if (local >= 0) {
                maxK.add(local)
                maxV.add(deductions.intMaxValues[i])
            }
        }
        val holeK = IntArrayList()
        val holeV = LongArrayList()
        for (i in deductions.intHoleVarIds.indices) {
            val local = intMap[deductions.intHoleVarIds[i]]
            if (local >= 0) {
                holeK.add(local)
                holeV.add(deductions.intHoleValues[i])
            }
        }
        val setK = IntArrayList()
        val setO = IntArrayList().also { it.add(0) }
        val setV = LongArrayList()
        for (i in deductions.intSetKeys.indices) {
            val local = intMap[deductions.intSetKeys[i]]
            if (local >= 0) {
                setK.add(local)
                for (k in deductions.intSetOffsets[i] until deductions.intSetOffsets[i + 1]) {
                    setV.add(deductions.intSetValues[k])
                }
                setO.add(setV.size)
            }
        }
        return DeducedRestrictions(
            intMinKeys = minK.toIntArray(),
            intMinValues = minV.toLongArray(),
            intMaxKeys = maxK.toIntArray(),
            intMaxValues = maxV.toLongArray(),
            intHoleVarIds = holeK.toIntArray(),
            intHoleValues = holeV.toLongArray(),
            intSetKeys = setK.toIntArray(),
            intSetOffsets = if (setK.isEmpty()) emptyIntArray() else setO.toIntArray(),
            intSetValues = setV.toLongArray(),
        )
    }
}
