package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResource
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.exactInteger
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.requireVariableCounts
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ArithmeticInterrupted
import com.eignex.klause.util.ArithmeticResourceLimit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import com.eignex.klause.util.awaitResult
import com.eignex.klause.util.complete
import com.eignex.klause.util.suppressing
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd

internal data class QfNraParams(
    val cancellation: ExecutionControl = ExecutionControl.Never,
    val maximumWork: Long? = null,
    val polynomialLimits: PolynomialLimits = PolynomialLimits(),
    // The complete search's own tests grant the witness probe and its fast refuters no work, to isolate that search.
    val witnessWork: Long = MAX_WITNESS_WORK,
    val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    init {
        require(maximumWork == null || maximumWork >= 0)
        require(witnessWork >= 0)
    }
}

internal data class QfNraStats(
    val projectedPolynomials: Long,
    val liftedCells: Long,
    val workSpent: Long,
    val dyadicAttempts: Long? = null,
    val dyadicBases: Long? = null,
    val coupledWorkDeclines: Long? = null,
    val dyadicPreExtractionDeclines: Long? = null,
    val booleanTheoryRegions: Long? = null,
    val booleanTheoryAtoms: Long? = null,
    val booleanTheoryConstantRefutations: Long? = null,
    val booleanTheoryResourceRefusals: Long? = null,
    val lastBooleanTheoryResource: PolynomialResource? = null,
    val equationalSections: Long? = null,
    val equationalRootLevels: Long? = null,
    val envelopeQueries: Long = 0,
    val envelopeRefutations: Long = 0,
    val envelopeRefinements: Long = 0,
)

internal fun QfNraStats.followedBy(next: QfNraStats): QfNraStats = QfNraStats(
    projectedPolynomials = saturatedAdd(projectedPolynomials, next.projectedPolynomials),
    liftedCells = saturatedAdd(liftedCells, next.liftedCells),
    workSpent = saturatedAdd(workSpent, next.workSpent),
    dyadicAttempts = addMeasured(dyadicAttempts, next.dyadicAttempts),
    dyadicBases = addMeasured(dyadicBases, next.dyadicBases),
    coupledWorkDeclines = addMeasured(coupledWorkDeclines, next.coupledWorkDeclines),
    dyadicPreExtractionDeclines = addMeasured(dyadicPreExtractionDeclines, next.dyadicPreExtractionDeclines),
    booleanTheoryRegions = addMeasured(booleanTheoryRegions, next.booleanTheoryRegions),
    booleanTheoryAtoms = addMeasured(booleanTheoryAtoms, next.booleanTheoryAtoms),
    booleanTheoryConstantRefutations = addMeasured(
        booleanTheoryConstantRefutations, next.booleanTheoryConstantRefutations,
    ),
    booleanTheoryResourceRefusals = addMeasured(booleanTheoryResourceRefusals, next.booleanTheoryResourceRefusals),
    lastBooleanTheoryResource = next.lastBooleanTheoryResource ?: lastBooleanTheoryResource,
    equationalSections = addMeasured(equationalSections, next.equationalSections),
    equationalRootLevels = addMeasured(equationalRootLevels, next.equationalRootLevels),
    envelopeQueries = saturatedAdd(envelopeQueries, next.envelopeQueries),
    envelopeRefutations = saturatedAdd(envelopeRefutations, next.envelopeRefutations),
    envelopeRefinements = saturatedAdd(envelopeRefinements, next.envelopeRefinements),
)

// Null while neither side measured the quantity.
private fun addMeasured(left: Long?, right: Long?): Long? =
    if (left == null && right == null) null else saturatedAdd(left ?: 0, right ?: 0)

// The next value of a counter that a query has started to measure.
internal fun countOne(count: Long?): Long = saturatedAdd(checkNotNull(count), 1L)

internal enum class QfNraReason { Interrupted, WorkLimit, ResourceLimit }

internal class QfNraAssignment(bools: BooleanArray, reals: List<AlgebraicReal>) {
    private val booleanValues = bools.copyOf()
    private val realValues = reals.toTypedArray()
    val boolCount: Int get() = booleanValues.size
    val realCount: Int get() = realValues.size
    val bools: BooleanArray get() = booleanValues.copyOf()
    val reals: List<AlgebraicReal> get() = realValues.toList()
    fun boolValue(variable: Int): Boolean = booleanValues[variable]
    fun realValue(variable: Int): AlgebraicReal = realValues[variable]
}

internal sealed interface QfNraResult {
    val stats: QfNraStats
    data class Satisfiable(val assignment: QfNraAssignment, override val stats: QfNraStats) : QfNraResult
    data class Unsatisfiable(
        override val stats: QfNraStats,
        val conflictCore: PolynomialConflictCore? = null,
    ) : QfNraResult
    data class Unknown(
        val reason: QfNraReason,
        override val stats: QfNraStats,
        val resource: PolynomialResource? = null,
    ) : QfNraResult

    fun withStats(stats: QfNraStats): QfNraResult = when (this) {
        is Satisfiable -> copy(stats = stats)
        is Unsatisfiable -> copy(stats = stats)
        is Unknown -> copy(stats = stats)
    }
}

@Suppress("LongParameterList")
internal class QfNraQuery(
    formula: PolynomialRealFormula,
    private val boolCount: Int,
    private val realCount: Int,
    params: QfNraParams,
    condition: PolynomialCondition,
    sharedSubresultantCache: ProjectionSubresultantCache? = null,
    private val preparedRoot: PreparedPolynomialRoot? = null,
    private val collectConflictCore: Boolean = false,
    private val integerCoordinates: Set<Int> = emptySet(),
    private val regionIntegerRefuter: ((List<PolynomialAtom>, PolynomialArithmetic) -> Boolean)? = null,
    private val sharedClauses: PolynomialLearnedClauseStore? = null,
) : AutoCloseable {
    init {
        require(sharedClauses == null || sharedClauses.integerCoordinates == integerCoordinates) {
            "shared theory clauses must match the query's integer coordinates"
        }
    }
    private val work = QfNraWork(params)
    private val bnbTuning: BnbTuning = params.bnbTuning
    private val lpEngineTuning: LpEngineTuning = params.lpEngineTuning
    private val arithmetic = PolynomialArithmetic(work, params.polynomialLimits).also {
        work.execution = it.execution
    }
    var reducedRegionObserver: ((List<PolynomialAtom>) -> Unit)? = null
    var partialConflictObserver: ((List<PolynomialAtom>) -> Unit)? = null
    val stats: QfNraStats get() = work.snapshot()
    val progress = PolynomialQueryProgress()
    var probeCompleted: Boolean = false
        private set
    private var result: QfNraResult? = null
    private var envelopePruning: PolynomialLpPruning? = null
    private var envelopeSpent = 0L
    private var regionEnvelopeSpent = 0L
    private var firstAdvance = true
    private var acceptingWitness = false
    private var fallbackFractionalWitness: QfNraAssignment? = null
    val fallbackWitness: QfNraAssignment? get() = fallbackFractionalWitness
    private val ownsSubresultantCache = sharedSubresultantCache == null
    private val subresultantCache = sharedSubresultantCache ?: ProjectionSubresultantCache()
    private class QueryBase(
        val normalized: PolynomialFormula,
        val rootReduction: PolynomialFormulaReduction?,
        val searchBase: PolynomialFormula,
        val searchFixed: Map<Int, BigFraction>,
        val recordRootStages: Boolean,
    )

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun prepareQueryBase(
        formula: PolynomialRealFormula,
        condition: PolynomialCondition,
        fixed: Map<Int, BigFraction>,
        preparedRoot: PreparedPolynomialRoot?,
    ): QueryBase {
        if (preparedRoot == null) {
            val conditioned = condition.apply(formula, boolCount, realCount, arithmetic::step)
            conditioned.requireVariableCounts(boolCount, realCount, arithmetic::step)
            val normalized = PolynomialFormula.normalize(conditioned, arithmetic, fixed)
            return QueryBase(normalized, null, normalized, fixed, recordRootStages = false)
        }
        val delta = condition.deltaFrom(preparedRoot.rootCondition, arithmetic::step)
        val normalized = preparedRoot.normalized.under(delta, boolCount, realCount, arithmetic)
        val savedReduction = preparedRoot.reduction
        if (savedReduction != null) {
            val eliminated = savedReduction.eliminatedVariables
            val filteredFixed = if (eliminated.isEmpty()) fixed else fixed.filterKeys { it !in eliminated }
            val reduced = savedReduction.under(delta, boolCount, realCount, arithmetic, filteredFixed)
            if (reduced != null) {
                return QueryBase(normalized, savedReduction, reduced, filteredFixed, recordRootStages = false)
            }
        }
        val searchBase = preparedRoot.normalized.under(delta, boolCount, realCount, arithmetic, fixed)
        val recordRootStages = savedReduction == null && delta.isEmpty
        return QueryBase(normalized, null, searchBase, fixed, recordRootStages)
    }

    private var preparation: Iterator<QfNraResult?>? = sequence<QfNraResult?> {
        val algebraic = AlgebraicArithmetic(arithmetic)
        try {
            arithmetic.step()
            val fixed = LinkedHashMap<Int, BigFraction>()
            for ((id, value) in condition.lower) {
                arithmetic.step()
                val upper = condition.upper[id]
                if (upper != null) {
                    if (value > upper) {
                        val core = if (collectConflictCore) {
                            PolynomialConflictCore(lower = setOf(id), upper = setOf(id))
                        } else null
                        yield(QfNraResult.Unsatisfiable(work.snapshot(), core))
                        return@sequence
                    }
                    if (upper == value) fixed[id] = value
                }
            }
            suspend fun SequenceScope<QfNraResult?>.finalizeOutcome(outcome: QfNraResult): QfNraResult {
                if (outcome !is QfNraResult.Unsatisfiable || !collectConflictCore) return outcome
                if (condition.isEmpty) return outcome.copy(conflictCore = PolynomialConflictCore.EMPTY)
                val extracted = extractConflictCore(formula, condition, fixed, algebraic)
                return outcome.copy(stats = work.snapshot(), conflictCore = extracted)
            }
            val queryBase = prepareQueryBase(formula, condition, fixed, preparedRoot)
            val normalized = queryBase.normalized
            val rootReduction = queryBase.rootReduction
            val searchBase = queryBase.searchBase
            val searchFixed = queryBase.searchFixed
            val recordRootStages = queryBase.recordRootStages
            val mandatory = searchBase.forcedAtoms(arithmetic)
            envelopePruning = mandatory?.let {
                PolynomialLpPruning(
                    it, realCount, arithmetic, work, params.bnbTuning, params.lpEngineTuning, integerCoordinates,
                )
            }
            yield(null)
            work.equationalSections = 0
            val preparingFormula = PolynomialFormulaReduction.stages(searchBase, realCount, arithmetic) {
                work.equationalSections = countOne(work.equationalSections)
            }
            var reduction = checkNotNull(preparingFormula.next())
            progress.committed(reduction, work.spentWork)
            var searched = reduction
            var searching: Iterator<QfNraResult?>? = null
            var startedSearch = false
            var declined: QfNraResult.Unknown? = null
            while (true) {
                if (!acceptingWitness && probeCompleted && envelopePruning != null && envelopeAllowance() > 0L) {
                    val envelope = advanceEnvelopes(normalized, rootReduction, searchFixed, algebraic,
                        envelopeAllowance())
                    if (envelope != null) {
                        yield(finalizeOutcome(envelope))
                        return@sequence
                    }
                    yield(null)
                    continue
                }
                // Search can start at a committed reduction prefix. Replacing its snapshot
                // discards regional coverage while the work ledger retains every attempt.
                if (!acceptingWitness && !reduction.finished &&
                    (searching == null || progress.rootWork < progress.searchWork)
                ) {
                    val before = work.spentWork
                    val stage = try {
                        preparingFormula.next()
                    } finally {
                        progress.rootWork += work.spentWork - before
                    }
                    if (stage != null) {
                        progress.committed(stage, work.spentWork)
                        reduction = stage
                        if (recordRootStages && preparedRoot != null &&
                            (stage.eliminatedCount > 0 || stage.requiresOriginalCheck)
                        ) {
                            preparedRoot.recordReduction(stage)
                        }
                        if (stage.inconsistent) {
                            arithmetic.step()
                            yield(finalizeOutcome(QfNraResult.Unsatisfiable(work.snapshot())))
                            return@sequence
                        }
                        if ((searching == null && (!startedSearch || stage.formula !== searched.formula)) ||
                            (stage.finished && stage.formula !== searched.formula)
                        ) {
                            searching = search(normalized, stage, rootReduction, searchFixed, condition, algebraic)
                            searched = stage
                            declined = null
                            if (startedSearch) progress.searchRestarts++
                            startedSearch = true
                        }
                    }
                } else if (searching != null) {
                    val before = work.spentWork
                    val completed = try {
                        searching.next()
                    } catch (stop: PolynomialResourceLimit) {
                        QfNraResult.Unknown(QfNraReason.ResourceLimit, work.snapshot(), stop.resource)
                    } finally {
                        progress.searchWork += work.spentWork - before
                    }
                    if (completed is QfNraResult.Unknown) {
                        declined = completed
                        searching = null
                        if (reduction.formula !== searched.formula) {
                            searching = search(normalized, reduction, rootReduction, searchFixed, condition, algebraic)
                            searched = reduction
                            declined = null
                            progress.searchRestarts++
                        }
                    } else if (completed != null) {
                        yield(finalizeOutcome(completed))
                        return@sequence
                    }
                } else {
                    arithmetic.step()
                    yield(checkNotNull(declined).copy(stats = work.snapshot()))
                    return@sequence
                }
                yield(null)
            }
        } catch (_: PolynomialInterrupted) {
            yield(work.interrupted())
        } catch (stop: PolynomialResourceLimit) {
            yield(QfNraResult.Unknown(QfNraReason.ResourceLimit, work.snapshot(), stop.resource))
        }
    }.iterator()

    private fun envelopeAllowance(): Long = (work.spentWork - envelopeSpent - envelopeSpent).coerceAtLeast(0L)

    private fun regionEnvelopeAllowance(): Long {
        val nonLpWork = (work.spentWork - regionEnvelopeSpent).coerceAtLeast(0L)
        return (QFNRA_REGION_LP_INITIAL_WORK + nonLpWork - regionEnvelopeSpent).coerceAtLeast(0L)
    }

    @Suppress("LongParameterList")
    private suspend fun SequenceScope<QfNraResult?>.advanceEnvelopes(
        normalized: PolynomialFormula,
        rootReduction: PolynomialFormulaReduction?,
        fixed: Map<Int, BigFraction>,
        algebraic: AlgebraicArithmetic,
        allowance: Long,
    ): QfNraResult? {
        val pruning = envelopePruning ?: return null
        val start = work.spentWork
        return try {
            fun check(point: List<BigFraction>): QfNraAssignment? {
                val baseCoords = (0 until realCount).associateWith { algebraic.rational(fixed[it] ?: point[it]) }
                val coordinates = if (rootReduction != null && rootReduction.requiresOriginalCheck) {
                    rootReduction.prepareReconstruction(baseCoords, arithmetic, algebraic).complete()
                } else baseCoords
                return checkSample(normalized, coordinates, boolCount, arithmetic, algebraic)
            }
            when (val step = pruning.advance(allowance)) {
                PolynomialLpStep.Pending -> null
                PolynomialLpStep.Unavailable -> {
                    envelopePruning = null
                    null
                }
                PolynomialLpStep.Refuted -> QfNraResult.Unsatisfiable(work.snapshot())
                is PolynomialLpStep.Proposal -> {
                    val centering = (allowance - (work.spentWork - start)).coerceAtLeast(0L)
                    val accepted = acceptWitness {
                        val baseCoords = (0 until realCount).associateWith {
                            algebraic.rational(fixed[it] ?: step.point[it])
                        }
                        val coordinates = if (rootReduction != null && rootReduction.requiresOriginalCheck) {
                            awaitResult(rootReduction.prepareReconstruction(baseCoords, arithmetic, algebraic))
                        } else baseCoords
                        awaitResult(prepareSampleCheck(normalized, coordinates, boolCount, arithmetic, algebraic))
                            .assignment
                    } ?: return null
                    val witness = pruning.centeredWitness(accepted, centering, ::check)
                    arithmetic.step()
                    if (isIntegralOn(witness, algebraic)) {
                        QfNraResult.Satisfiable(witness, work.snapshot())
                    } else {
                        if (fallbackFractionalWitness == null) fallbackFractionalWitness = witness
                        pruning.close()
                        envelopePruning = null
                        null
                    }
                }
            }
        } catch (_: PolynomialResourceLimit) {
            pruning.close()
            envelopePruning = null
            null
        } finally {
            envelopeSpent += work.spentWork - start
        }
    }

    private fun isIntegralOn(assignment: QfNraAssignment, algebraic: AlgebraicArithmetic): Boolean {
        if (integerCoordinates.isEmpty()) return true
        for (coord in integerCoordinates) {
            arithmetic.step()
            if (algebraic.exactInteger(assignment.realValue(coord)) == null) return false
        }
        return true
    }

    override fun close() {
        envelopePruning?.close()
        envelopePruning = null
        if (ownsSubresultantCache) subresultantCache.clear()
        preparation = null
        acceptingWitness = false
    }

    @Suppress("LongParameterList")
    private fun search(
        normalized: PolynomialFormula,
        formulaReduction: PolynomialFormulaReduction,
        rootReduction: PolynomialFormulaReduction?,
        fixed: Map<Int, BigFraction>,
        condition: PolynomialCondition,
        algebraic: AlgebraicArithmetic,
    ): Iterator<QfNraResult?> = sequence<QfNraResult?> {
        if (formulaReduction.inconsistent) {
            arithmetic.step()
            yield(QfNraResult.Unsatisfiable(work.snapshot()))
            return@sequence
        }
        val reducedFormula = formulaReduction.formula
        var refuted = false
        val witness = work.probe {
            val conjuncts = reducedFormula.conjunctiveAtoms(arithmetic, MAX_WITNESS_ATOMS)
            refuted = (conjuncts != null &&
                preparePolynomialSignRefutation(conjuncts, realCount, arithmetic).complete()) ||
                refutePolynomialConsequences(reducedFormula, arithmetic, MAX_WITNESS_ATOMS, MAX_WITNESS_TERMS,
                    MAX_WITNESS_BITS) ||
                reducedFormula.refuteBooleans(arithmetic, MAX_WITNESS_ATOMS, MAX_WITNESS_TERMS, MAX_WITNESS_BITS)
            if (refuted) null else WitnessProbe(reducedFormula, boolCount, arithmetic, algebraic, work)
                .probeWitness(realCount, fixed, work::coupled)
        }
        probeCompleted = true
        if (refuted || witness != null) {
            val checked = witness?.let {
                if (!formulaReduction.requiresOriginalCheck && rootReduction?.requiresOriginalCheck != true) {
                    it
                } else acceptWitness {
                    restoreSourceWitness(it, normalized, formulaReduction, rootReduction, algebraic)
                }
            }
            arithmetic.step()
            if (refuted) {
                yield(QfNraResult.Unsatisfiable(work.snapshot()))
                return@sequence
            }
            if (checked != null) {
                if (isIntegralOn(checked, algebraic)) {
                    yield(QfNraResult.Satisfiable(checked, work.snapshot()))
                    return@sequence
                }
                if (fallbackFractionalWitness == null) fallbackFractionalWitness = checked
            }
        }
        yield(null)
        initRegionStats()
        val (eliminatedVariables, forwardSub) = forwardSubstitution(rootReduction, formulaReduction)
        val regionSearch = reducedFormula.booleanRegionSearch(
            arithmetic,
            progress,
            onConflict = {
                partialConflictObserver?.let { observer -> arithmetic.execution.handoff { observer(it) } }
            },
            sharedClauses = sharedClauses,
            fixed = fixed,
            condition = condition,
            onSignConflictCore = sharedClauses?.let { store ->
                { coreAtoms -> store.record(coreAtoms, emptyMap(), arithmetic) }
            },
            eliminatedVariables = eliminatedVariables,
            substituteForward = forwardSub,
        )
        val outcome = awaitResult(
            exploreRegions(
                regionSearch = regionSearch,
                reducedFormula = reducedFormula,
                fixed = fixed,
                algebraic = algebraic,
                verifyPoint = { region, point ->
                    acceptWitness {
                        val assignment = awaitResult(prepareSampleCheck(reducedFormula, point,
                            boolCount, arithmetic, algebraic, region)).assignment ?: return@acceptWitness null
                        restoreSourceWitness(assignment, normalized, formulaReduction, rootReduction, algebraic)
                    }
                },
            ),
        )
        yield(outcome)
    }.iterator()

    private fun forwardSubstitution(
        rootReduction: PolynomialFormulaReduction?,
        formulaReduction: PolynomialFormulaReduction,
    ): Pair<Set<Int>, ((Polynomial) -> Polynomial)?> {
        val rootElim = rootReduction?.eliminatedVariables.orEmpty()
        val nodeElim = formulaReduction.eliminatedVariables
        return when {
            rootElim.isEmpty() && nodeElim.isEmpty() -> Pair(emptySet(), null)
            rootElim.isEmpty() -> Pair(nodeElim) { poly -> formulaReduction.substituteForward(poly, arithmetic) }
            nodeElim.isEmpty() -> {
                val root = checkNotNull(rootReduction)
                Pair(rootElim) { poly -> root.substituteForward(poly, arithmetic) }
            }
            else -> {
                val root = checkNotNull(rootReduction)
                val merged = HashSet<Int>(rootElim.size + nodeElim.size).apply {
                    addAll(rootElim)
                    addAll(nodeElim)
                }
                Pair(merged) { poly ->
                    formulaReduction.substituteForward(root.substituteForward(poly, arithmetic), arithmetic)
                }
            }
        }
    }

    private fun initRegionStats() {
        work.equationalRootLevels = work.equationalRootLevels ?: 0
        work.booleanTheoryRegions = work.booleanTheoryRegions ?: 0
        work.booleanTheoryAtoms = work.booleanTheoryAtoms ?: 0
        work.booleanTheoryConstantRefutations = work.booleanTheoryConstantRefutations ?: 0
        work.booleanTheoryResourceRefusals = work.booleanTheoryResourceRefusals ?: 0
    }

    @Suppress("LongMethod", "CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    private suspend fun SequenceScope<QfNraResult?>.extractConflictCore(
        formula: PolynomialRealFormula,
        condition: PolynomialCondition,
        fixed: Map<Int, BigFraction>,
        algebraic: AlgebraicArithmetic,
    ): PolynomialConflictCore? {
        val budget = maxOf(INITIAL_POLYNOMIAL_BOUND_WORK, work.spentWork)
        val deadline = work.spentWork + minOf(budget, Long.MAX_VALUE - work.spentWork)
        fun withinBudget(): Boolean = !work() && work.spentWork < deadline
        if (!withinBudget()) {
            return null
        }
        try {
            val baseNormalized = if (preparedRoot != null && preparedRoot.rootCondition.isEmpty) {
                preparedRoot.normalized
            } else {
                PolynomialFormula.normalize(formula, arithmetic)
            }
            val assumptions = baseNormalized.conditionedAssumptions(condition, arithmetic)
            yield(null)
            if (!withinBudget()) {
                return null
            }
            val forced = when (val result = assumptions.forcedAtomsWithAssumptions(arithmetic)) {
                is ForcedAssumptionState.Conflict -> {
                    return result.core
                }
                is ForcedAssumptionState.Consistent -> result
            }
            assumptions.refuteBooleanWithCore(arithmetic)?.let { core ->
                return core
            }
            if (forced.atoms.isNotEmpty() && withinBudget()) {
                val signProp = PolynomialSignPropagation(realCount, arithmetic)
                if (awaitResult(signProp.prepare(forced.atoms))) {
                    return assumptions.coreForAtomIndices(forced, signProp.conflictCoreTags())
                }
                val lpAllowance = minOf(INITIAL_POLYNOMIAL_BOUND_WORK, (deadline - work.spentWork).coerceAtLeast(0L))
                val lpCore = work.envelope(lpAllowance) {
                    checkExactPolynomialRegionInfeasibleCore(
                        forced.atoms, realCount, arithmetic, work, bnbTuning, lpEngineTuning,
                    )
                }
                if (lpCore != null) {
                    return assumptions.coreForAtomIndices(forced, lpCore)
                }
            }
            if (!withinBudget()) {
                return null
            }
            work.equationalSections = work.equationalSections ?: 0
            initRegionStats()
            val regionSearch = assumptions.regionSearch(arithmetic, progress)
            val exploring = exploreRegions(
                regionSearch = regionSearch,
                reducedFormula = assumptions.formula,
                fixed = fixed,
                algebraic = algebraic,
                verifyPoint = { region, point ->
                    acceptWitness {
                        awaitResult(prepareSampleCheck(assumptions.formula, point,
                            boolCount, arithmetic, algebraic, region)).assignment
                    }
                },
                buildUnsatCore = { assumptions.coreFromIndices(regionSearch.conflictAssumptionIndices()) },
            )
            while (exploring.hasNext()) {
                if (!withinBudget()) {
                    return null
                }
                when (val step = exploring.next()) {
                    null -> yield(null)
                    is QfNraResult.Unsatisfiable -> {
                        return step.conflictCore
                    }
                    else -> {
                        return null
                    }
                }
            }
            return null
        } catch (_: PolynomialInterrupted) {
            return null
        } catch (_: PolynomialResourceLimit) {
            return null
        }
    }

    @Suppress("LongMethod", "CyclomaticComplexMethod", "NestedBlockDepth")
    private fun exploreRegions(
        regionSearch: PolynomialBooleanRegions,
        reducedFormula: PolynomialFormula,
        fixed: Map<Int, BigFraction>,
        algebraic: AlgebraicArithmetic,
        verifyPoint: suspend SequenceScope<QfNraResult?>.(
            PolynomialBooleanRegion,
            Map<Int, AlgebraicReal>,
        ) -> QfNraAssignment?,
        buildUnsatCore: (() -> PolynomialConflictCore)? = null,
    ): Iterator<QfNraResult?> = sequence<QfNraResult?> {
        val regions = regionSearch.prepare()
        val componentCache = if (reducedRegionObserver == null) {
            HashMap<ComponentSignature, RegionComponentOutcome>()
        } else {
            null
        }
        var incomplete: PolynomialResource? = null
        var unverifiedRegion = false
        while (true) {
            if (!regions.hasNext()) break
            val region = regions.next()
            if (region == null) {
                yield(null)
                continue
            }
            work.booleanTheoryRegions = countOne(work.booleanTheoryRegions)
            work.booleanTheoryAtoms = saturatedAdd(checkNotNull(work.booleanTheoryAtoms), region.atoms.size.toLong())
            try {
                val regionAtomIds = IntArray(region.atoms.size)
                val regionalAtoms = ArrayList<PolynomialAtom>(region.atoms.size)
                var pos = 0
                var failedConstant = -1
                for ((id, truth) in region.atoms) {
                    arithmetic.step()
                    regionAtomIds[pos++] = id
                    val signedAtom = reducedFormula.atoms[id].asserted(truth)
                    regionalAtoms.add(signedAtom)
                    if (failedConstant < 0 && signedAtom.polynomial.variables.isEmpty() &&
                        !signedAtom.constantTruth()
                    ) failedConstant = id
                }
                if (failedConstant >= 0) {
                    work.booleanTheoryConstantRefutations = countOne(work.booleanTheoryConstantRefutations)
                    regionSearch.rejectLastRegion(intArrayOf(failedConstant))
                    continue
                }
                val components = splitRegionComponents(regionalAtoms)
                val outcome = if (components.size <= 1) {
                    solveRegionComponent(reducedFormula, region, regionAtomIds, regionalAtoms, fixed, algebraic)
                } else {
                    solveComponents(
                        components, reducedFormula, region, regionAtomIds, regionalAtoms, fixed, algebraic,
                        componentCache,
                    )
                }
                when (outcome) {
                    is RegionComponentOutcome.Feasible -> {
                        val checked = verifyPoint(region, outcome.point)
                        if (checked != null) {
                            arithmetic.step()
                            yield(QfNraResult.Satisfiable(checked, work.snapshot()))
                            return@sequence
                        }
                        unverifiedRegion = true
                    }
                    RegionComponentOutcome.Unverified -> unverifiedRegion = true
                    is RegionComponentOutcome.Refuted -> regionSearch.rejectLastRegion(outcome.coreAtomIds)
                }
            } catch (stop: PolynomialResourceLimit) {
                // An incomplete region can be skipped for SAT search, but withholds source exhaustion.
                if (incomplete == null) incomplete = stop.resource
                work.booleanTheoryResourceRefusals = countOne(work.booleanTheoryResourceRefusals)
                work.lastBooleanTheoryResource = stop.resource
                yield(null)
            }
        }
        arithmetic.step()
        yield(
            if (incomplete == null && !unverifiedRegion) {
                QfNraResult.Unsatisfiable(work.snapshot(), buildUnsatCore?.invoke())
            } else {
                fallbackFractionalWitness?.let { QfNraResult.Satisfiable(it, work.snapshot()) }
                    ?: QfNraResult.Unknown(QfNraReason.ResourceLimit, work.snapshot(), incomplete)
            },
        )
    }.iterator()

    // Solves components that share no variable one by one, and joins their points over the whole region.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private suspend fun SequenceScope<QfNraResult?>.solveComponents(
        components: List<IntArray>,
        reducedFormula: PolynomialFormula,
        region: PolynomialBooleanRegion,
        regionAtomIds: IntArray,
        regionalAtoms: List<PolynomialAtom>,
        fixed: Map<Int, BigFraction>,
        algebraic: AlgebraicArithmetic,
        componentCache: MutableMap<ComponentSignature, RegionComponentOutcome>?,
    ): RegionComponentOutcome {
        val signatures = if (componentCache != null) {
            Array(components.size) { idx ->
                val comp = components[idx]
                val lits = IntArray(comp.size) { i ->
                    arithmetic.step()
                    val atomId = regionAtomIds[comp[i]]
                    (atomId shl 1) or if (region.atoms.getValue(atomId)) 1 else 0
                }
                lits.sort()
                ComponentSignature(lits)
            }
        } else {
            null
        }
        if (componentCache != null && signatures != null) {
            for (sig in signatures) {
                val cached = componentCache[sig]
                if (cached is RegionComponentOutcome.Refuted) return cached
            }
        }
        val componentPoints = ArrayList<Map<Int, AlgebraicReal>>(components.size)
        for (idx in components.indices) {
            val sig = signatures?.get(idx)
            val cached = if (componentCache != null && sig != null) componentCache[sig] else null
            if (cached is RegionComponentOutcome.Feasible) {
                componentPoints.add(cached.point)
                continue
            }
            val comp = components[idx]
            val compAtomIds = IntArray(comp.size) { regionAtomIds[comp[it]] }
            val compAtoms = ArrayList<PolynomialAtom>(comp.size)
            val compRegionAtoms = LinkedHashMap<Int, Boolean>(comp.size)
            for (i in comp.indices) {
                arithmetic.step()
                compAtoms.add(regionalAtoms[comp[i]])
                compRegionAtoms[compAtomIds[i]] = region.atoms.getValue(compAtomIds[i])
            }
            val compRegion = PolynomialBooleanRegion(compRegionAtoms, region.bools)
            val outcome = solveRegionComponent(reducedFormula, compRegion, compAtomIds, compAtoms, fixed, algebraic)
            if (outcome !is RegionComponentOutcome.Feasible) {
                if (outcome is RegionComponentOutcome.Refuted && componentCache != null && sig != null &&
                    componentCache.size < QFNRA_REGION_COMPONENT_CACHE_LIMIT
                ) {
                    componentCache[sig] = outcome
                }
                return outcome
            }
            val localPoint = HashMap<Int, AlgebraicReal>()
            for (atom in compAtoms) {
                for (v in atom.polynomial.variables) {
                    arithmetic.step()
                    outcome.point[v]?.let { localPoint[v] = it }
                }
            }
            if (componentCache != null && sig != null && componentCache.size < QFNRA_REGION_COMPONENT_CACHE_LIMIT) {
                componentCache[sig] = RegionComponentOutcome.Feasible(localPoint)
            }
            componentPoints.add(localPoint)
        }
        val zero = algebraic.rational(BigFraction.ZERO)
        val combinedPoint = HashMap<Int, AlgebraicReal>(realCount)
        for (variable in 0 until realCount) {
            arithmetic.step()
            val fixedVal = fixed[variable]
            combinedPoint[variable] = if (fixedVal != null) algebraic.rational(fixedVal) else zero
        }
        for (localPoint in componentPoints) {
            for ((v, value) in localPoint) {
                arithmetic.step()
                combinedPoint[v] = value
            }
        }
        return RegionComponentOutcome.Feasible(combinedPoint)
    }

    private class ComponentSignature(private val literals: IntArray) {
        private val hash = literals.contentHashCode()
        override fun hashCode(): Int = hash
        override fun equals(other: Any?): Boolean =
            this === other || (other is ComponentSignature && literals.contentEquals(other.literals))
    }

    private fun recordSharedCore(
        reducedFormula: PolynomialFormula,
        region: PolynomialBooleanRegion,
        coreAtomIds: IntArray,
        usedFixed: Map<Int, BigFraction> = emptyMap(),
    ) {
        val store = sharedClauses ?: return
        if (coreAtomIds.isEmpty()) return
        val coreAtoms = ArrayList<PolynomialAtom>(coreAtomIds.size)
        for (i in coreAtomIds.indices) {
            arithmetic.step()
            val id = coreAtomIds[i]
            val truth = region.atoms[id] ?: return
            coreAtoms.add(reducedFormula.atoms[id].asserted(truth))
        }
        store.record(coreAtoms, usedFixed, arithmetic)
    }

    @Suppress("LongMethod", "CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    private suspend fun SequenceScope<QfNraResult?>.solveRegionComponent(
        reducedFormula: PolynomialFormula,
        region: PolynomialBooleanRegion,
        regionAtomIds: IntArray,
        regionalAtoms: List<PolynomialAtom>,
        fixed: Map<Int, BigFraction>,
        algebraic: AlgebraicArithmetic,
    ): RegionComponentOutcome {
        val activeRegionalAtoms: List<PolynomialAtom>
        var tightenedChanged = false
        val tightenedAtomIds: IntArrayList?
        if (integerCoordinates.isNotEmpty()) {
            val tightened = ArrayList<PolynomialAtom>(regionalAtoms.size)
            val ids = IntArrayList(regionalAtoms.size)
            for (idx in regionalAtoms.indices) {
                val raw = regionalAtoms[idx]
                when (val step = tightenPureIntegerAtom(raw, integerCoordinates, arithmetic)) {
                    PureIntegerAtomTightening.Infeasible -> {
                        val core = intArrayOf(regionAtomIds[idx])
                        recordSharedCore(reducedFormula, region, core)
                        return RegionComponentOutcome.Refuted(core)
                    }
                    PureIntegerAtomTightening.Tautology -> tightenedChanged = true
                    PureIntegerAtomTightening.Unchanged -> {
                        tightened.add(raw)
                        ids.add(regionAtomIds[idx])
                    }
                    is PureIntegerAtomTightening.Tightened -> {
                        tightenedChanged = true
                        tightened.add(step.atom)
                        ids.add(regionAtomIds[idx])
                    }
                }
            }
            activeRegionalAtoms = if (tightenedChanged) tightened else regionalAtoms
            tightenedAtomIds = if (tightenedChanged) ids else null
        } else {
            activeRegionalAtoms = regionalAtoms
            tightenedAtomIds = null
        }
        val beforeLp = work.spentWork
        val lpCore = try {
            work.envelope(regionEnvelopeAllowance()) {
                checkExactPolynomialRegionInfeasibleCore(
                    atoms = activeRegionalAtoms,
                    variables = realCount,
                    arithmetic = arithmetic,
                    work = work,
                    bnbTuning = bnbTuning,
                    lpEngineTuning = lpEngineTuning,
                    integerColumns = integerCoordinates,
                    requireProducts = integerCoordinates.isEmpty(),
                )
            }
        } finally {
            regionEnvelopeSpent += work.spentWork - beforeLp
        }
        if (lpCore != null) {
            work.envelopeRefutations++
            val mapped = if (tightenedAtomIds != null) {
                IntArray(lpCore.size) { tightenedAtomIds[lpCore[it]] }
            } else {
                IntArray(lpCore.size) { regionAtomIds[lpCore[it]] }
            }
            recordSharedCore(reducedFormula, region, mapped)
            return RegionComponentOutcome.Refuted(mapped)
        }
        val regionFormula = if (tightenedChanged) {
            PolynomialFormula.rawConjunction(activeRegionalAtoms, arithmetic)
        } else reducedFormula
        if (regionFormula.isConstantFalse) {
            return RegionComponentOutcome.Refuted(regionAtomIds)
        }
        val regionForSearch = if (tightenedChanged) {
            conjunctionRegion(regionFormula, region)
        } else region
        if (!regionFeasible(regionFormula, regionForSearch, emptyMap(), arithmetic, algebraic)) {
            work.booleanTheoryConstantRefutations = countOne(work.booleanTheoryConstantRefutations)
            return RegionComponentOutcome.Refuted(regionAtomIds)
        }
        if (regionIntegerRefuter != null && regionIntegerRefuter.invoke(activeRegionalAtoms, arithmetic)) {
            return RegionComponentOutcome.Refuted(regionAtomIds)
        }
        val initialSources = tightenedAtomIds?.toIntArray() ?: regionAtomIds
        val reducing = PolynomialAffineReduction.prepare(
            regionFormula, regionForSearch, realCount, arithmetic, initialAtomIds = initialSources,
        ) {
            work.equationalSections = countOne(work.equationalSections)
        }
        val reduction = awaitResult(reducing)
        if (reduction.inconsistent) {
            val core = reduction.conflictCore?.takeIf { it.isNotEmpty() } ?: regionAtomIds
            recordSharedCore(reducedFormula, region, core)
            return RegionComponentOutcome.Refuted(core)
        }
        reducedRegionObserver?.let { observer -> arithmetic.execution.handoff { observer(reduction.atoms) } }
        var postAtoms = reduction.atoms
        var postSources = reduction.atomSources
        var postChanged = reduction.changed
        if (reduction.changed && postAtoms.isNotEmpty()) {
            if (integerCoordinates.isNotEmpty()) {
                val tightened = ArrayList<PolynomialAtom>(postAtoms.size)
                val tightenedSources = ArrayList<IntArray>(postAtoms.size)
                var postTightened = false
                for (idx in postAtoms.indices) {
                    val raw = postAtoms[idx]
                    val src = postSources[idx]
                    when (val step = tightenPureIntegerAtom(raw, integerCoordinates, arithmetic)) {
                        PureIntegerAtomTightening.Infeasible -> {
                            val core = src.takeIf { it.isNotEmpty() } ?: regionAtomIds
                            recordSharedCore(reducedFormula, region, core)
                            return RegionComponentOutcome.Refuted(core)
                        }
                        PureIntegerAtomTightening.Tautology -> postTightened = true
                        PureIntegerAtomTightening.Unchanged -> {
                            tightened.add(raw)
                            tightenedSources.add(src)
                        }
                        is PureIntegerAtomTightening.Tightened -> {
                            postTightened = true
                            tightened.add(step.atom)
                            tightenedSources.add(src)
                        }
                    }
                }
                if (postTightened) {
                    postAtoms = tightened
                    postSources = tightenedSources
                    postChanged = true
                }
            }
            if (postAtoms.isNotEmpty()) {
                val beforePostLp = work.spentWork
                val postLpCore = try {
                    work.envelope(regionEnvelopeAllowance()) {
                        checkExactPolynomialRegionInfeasibleCore(
                            atoms = postAtoms,
                            variables = realCount,
                            arithmetic = arithmetic,
                            work = work,
                            bnbTuning = bnbTuning,
                            lpEngineTuning = lpEngineTuning,
                            integerColumns = integerCoordinates,
                            requireProducts = integerCoordinates.isEmpty(),
                        )
                    }
                } finally {
                    regionEnvelopeSpent += work.spentWork - beforePostLp
                }
                if (postLpCore != null) {
                    work.envelopeRefutations++
                    var mapped = EMPTY_ATOM_SOURCES
                    for (idx in postLpCore) {
                        arithmetic.step()
                        mapped = mergeSortedAtomIds(mapped, postSources[idx])
                    }
                    val core = mapped.takeIf { it.isNotEmpty() } ?: regionAtomIds
                    recordSharedCore(reducedFormula, region, core)
                    return RegionComponentOutcome.Refuted(core)
                }
            }
        }
        val activeFormula = if (postChanged) {
            PolynomialFormula.rawConjunction(postAtoms, arithmetic)
        } else regionFormula
        if (activeFormula.isConstantFalse) {
            return RegionComponentOutcome.Refuted(regionAtomIds)
        }
        val activeRegion = if (postChanged) {
            conjunctionRegion(activeFormula, region)
        } else regionForSearch
        val searchResult = awaitResult(
            prepareSingleCellCadSearch(
                formula = activeFormula,
                region = activeRegion,
                realCount = realCount,
                arithmetic = arithmetic,
                algebraic = algebraic,
                work = work,
                fixed = fixed,
                subresultantCache = subresultantCache,
                integerCoordinates = integerCoordinates,
            ),
        )
        val candidate = searchResult.point
        if (candidate != null) {
            val point = if (!postChanged) candidate else {
                val assignment = awaitResult(prepareSampleCheck(activeFormula,
                    candidate, boolCount, arithmetic, algebraic, activeRegion)).assignment
                if (assignment == null) {
                    return RegionComponentOutcome.Unverified
                }
                awaitResult(reduction.prepareReconstruction(assignment, arithmetic, algebraic))
            }
            return RegionComponentOutcome.Feasible(point)
        }
        val cadCore = searchResult.conflictCoreAtoms
        val finalCore = if (cadCore != null && cadCore.isNotEmpty()) {
            when {
                postChanged -> {
                    var mapped = EMPTY_ATOM_SOURCES
                    for (idx in cadCore) {
                        arithmetic.step()
                        mapped = mergeSortedAtomIds(mapped, postSources[idx])
                    }
                    mapped.takeIf { it.isNotEmpty() } ?: regionAtomIds
                }
                tightenedAtomIds != null -> IntArray(cadCore.size) { tightenedAtomIds[cadCore[it]] }
                else -> cadCore
            }
        } else {
            regionAtomIds
        }
        recordSharedCore(reducedFormula, region, finalCore, usedFixed = fixed)
        return RegionComponentOutcome.Refuted(finalCore)
    }

    private fun conjunctionRegion(conjunction: PolynomialFormula, region: PolynomialBooleanRegion) =
        PolynomialBooleanRegion(conjunction.atoms.indices.associateWith {
            arithmetic.step()
            true
        }, region.bools)

    private fun splitRegionComponents(atoms: List<PolynomialAtom>): List<IntArray> {
        val m = atoms.size
        if (m <= 1 || realCount <= 1) return listOf(IntArray(m) { it })
        val sets = IntDisjointSet(m)
        val varOwner = IntArray(realCount) { -1 }
        for (i in 0 until m) {
            arithmetic.step()
            for (v in atoms[i].polynomial.variables) {
                arithmetic.step()
                val owner = varOwner[v]
                if (owner < 0) varOwner[v] = i else sets.union(owner, i)
            }
        }
        val groups = LinkedHashMap<Int, IntArrayList>()
        for (i in 0 until m) {
            arithmetic.step()
            if (atoms[i].polynomial.variables.isEmpty()) continue
            groups.getOrPut(sets.find(i)) { IntArrayList() }.add(i)
        }
        if (groups.size <= 1) return listOf(IntArray(m) { it })
        val list = ArrayList<IntArray>(groups.size)
        for (group in groups.values) list.add(group.toIntArray())
        list.sortBy { it.size }
        return list
    }

    private sealed interface RegionComponentOutcome {
        class Feasible(val point: Map<Int, AlgebraicReal>) : RegionComponentOutcome
        data object Unverified : RegionComponentOutcome
        class Refuted(val coreAtomIds: IntArray) : RegionComponentOutcome
    }

    @Suppress("LongParameterList")
    private suspend fun SequenceScope<QfNraResult?>.restoreSourceWitness(
        assignment: QfNraAssignment,
        normalized: PolynomialFormula,
        reduction: PolynomialFormulaReduction,
        rootReduction: PolynomialFormulaReduction?,
        algebraic: AlgebraicArithmetic,
    ): QfNraAssignment? {
        val needsNode = reduction.requiresOriginalCheck
        val needsRoot = rootReduction != null && rootReduction.requiresOriginalCheck
        if (!needsNode && !needsRoot) return assignment
        var point: Map<Int, AlgebraicReal> = (0 until assignment.realCount).associateWith {
            arithmetic.step()
            assignment.realValue(it)
        }
        if (needsNode) {
            point = awaitResult(reduction.prepareReconstruction(point, arithmetic, algebraic))
        }
        if (needsRoot) {
            point = awaitResult(checkNotNull(rootReduction).prepareReconstruction(point, arithmetic, algebraic))
        }
        val checked = awaitResult(prepareSampleCheck(normalized, point, boolCount, arithmetic, algebraic))
        return checked.assignment
    }

    private suspend fun <T> SequenceScope<QfNraResult?>.acceptWitness(
        check: suspend SequenceScope<QfNraResult?>.() -> T,
    ): T {
        acceptingWitness = true
        try {
            yield(null)
            return check()
        } finally {
            acceptingWitness = false
        }
    }

    fun next(): QfNraResult? {
        result?.let { return it }
        val cursor = checkNotNull(preparation) { "polynomial query is closed" }
        val next = try {
            arithmetic.execution.operation {
                val initial = firstAdvance
                firstAdvance = false
                val started = work.spentWork
                val snapshot = progress.snapshots
                val probeFinished = probeCompleted
                val witnessPending = acceptingWitness
                var next = cursor.next()
                var pauses = 1
                while (!initial && !witnessPending && next == null && progress.snapshots == snapshot &&
                    probeCompleted == probeFinished &&
                    acceptingWitness == witnessPending &&
                    pauses < QFNRA_STEP_MAX_PAUSES && work.spentWork - started < QFNRA_STEP_MAX_WORK
                ) {
                    next = cursor.next()
                    pauses++
                }
                next
            }
        } catch (_: PolynomialInterrupted) {
            work.interrupted()
        }
        return next?.withStats(work.snapshot()).also {
            result = it
            if (it != null) close()
        }
    }
}

internal val ArithmeticBudget.interruptionReason: QfNraReason
    get() = if (limitReached) QfNraReason.WorkLimit else QfNraReason.Interrupted

@Suppress("TooGenericExceptionCaught") // cleanup must retain the primary arithmetic or observer failure
internal class QfNraWork(params: QfNraParams) : ArithmeticBudget(params.cancellation, params.maximumWork) {
    private val witnessWork = params.witnessWork
    private val containing = params.cancellation
    private val ownPolling = StopPolling()

    // Certification beneath a relaxation observes the containing stop chain at bounded checkpoints. Quotas move only
    // when polynomial arithmetic charges them, and that arithmetic checks them directly.
    override val stopPolling: StopPolling get() = containing.stopPolling ?: ownPolling

    var envelopeQueries: Long = 0
    var envelopeRefutations: Long = 0
    var envelopeRefinements: Long = 0
    var projectedPolynomials: Long = 0
    var liftedCells: Long = 0
    var dyadicAttempts: Long = 0
    var dyadicBases: Long = 0
    var dyadicPreExtraction = false
    var booleanTheoryRegions: Long? = null
    var booleanTheoryAtoms: Long? = null
    var booleanTheoryConstantRefutations: Long? = null
    var booleanTheoryResourceRefusals: Long? = null
    var lastBooleanTheoryResource: PolynomialResource? = null
    var equationalSections: Long? = null
    var equationalRootLevels: Long? = null
    private var coupledWorkDeclines: Long = 0
    private var dyadicPreExtractionDeclines: Long = 0
    val spentWork: Long get() = spent
    private var probeEnd: Long? = null
    private var coupledEnd: Long? = null
    private var envelopeEnd: Long? = null
    private var envelopeParentStopped = false
    private var probeStart: Long = 0
    private var probeSpent: Long = 0
    private var probeParentStopped = false
    override fun isCancelled(): Boolean {
        val stopped = super.isCancelled()
        if (probeEnd != null && stopped) probeParentStopped = true
        if (envelopeEnd != null && stopped) envelopeParentStopped = true
        return stopped || probeEnd?.let { spent >= it } == true || coupledEnd?.let { spent >= it } == true ||
            envelopeEnd?.let { spent >= it } == true
    }
    override val exhausted get() = limitReached || probeEnd?.let { spent >= it } == true ||
        coupledEnd?.let { spent >= it } == true || envelopeEnd?.let { spent >= it } == true
    override val reservationLimit get() =
        (minOf(probeEnd ?: Long.MAX_VALUE, coupledEnd ?: Long.MAX_VALUE,
            envelopeEnd ?: Long.MAX_VALUE) - spent).coerceAtLeast(0L)

    fun <T> envelope(allowance: Long, block: () -> T): T? {
        execution?.flush()
        check(envelopeEnd == null)
        if (allowance == 0L) return null
        envelopeEnd = spent + minOf(allowance, Long.MAX_VALUE - spent)
        envelopeParentStopped = false
        val result = bounded({ envelopeParentStopped }, release = { envelopeEnd = null }) {
            try {
                block()
            } catch (stop: ArithmeticInterrupted) {
                throw if (stop is PolynomialInterrupted) stop else PolynomialInterrupted()
            } catch (_: ArithmeticResourceLimit) {
                null
            }
        }
        if (envelopeParentStopped) throw PolynomialInterrupted()
        return result
    }
    fun probe(block: () -> QfNraAssignment?): QfNraAssignment? {
        execution?.flush()
        check(probeEnd == null)
        val remaining = (witnessWork - probeSpent).coerceAtLeast(0)
        if (remaining == 0L) return null
        probeStart = spent
        probeEnd = spent + minOf(remaining, Long.MAX_VALUE - spent)
        probeParentStopped = false
        return bounded({ probeParentStopped }, release = {
            probeSpent += minOf(spent - probeStart, Long.MAX_VALUE - probeSpent)
            probeEnd = null
        }) {
            try {
                block()
            } catch (_: PolynomialResourceLimit) {
                null
            }
        }
    }
    fun coupled(block: () -> QfNraAssignment?): QfNraAssignment? {
        execution?.flush()
        check(probeEnd != null && coupledEnd == null)
        coupledEnd = probeStart + minOf(witnessWork / 2, Long.MAX_VALUE - probeStart)
        return bounded({ probeParentStopped }, release = {
            coupledEnd = null
            dyadicPreExtraction = false
        }) {
            try {
                block()
            } catch (stop: PolynomialInterrupted) {
                if (!probeParentStopped && coupledEnd?.let { spent >= it } == true) {
                    coupledWorkDeclines += minOf(1L, Long.MAX_VALUE - coupledWorkDeclines)
                    if (dyadicPreExtraction) {
                        dyadicPreExtractionDeclines += minOf(1L, Long.MAX_VALUE - dyadicPreExtractionDeclines)
                    }
                }
                throw stop
            }
        }
    }

    // Runs one bounded phase. Its own end declines with null, while an enclosing stop stays terminal even if its
    // predicate later clears.
    private inline fun <T> bounded(parentStopped: () -> Boolean, release: () -> Unit, block: () -> T?): T? {
        var failure: Throwable? = null
        return try {
            block()
        } catch (stop: PolynomialInterrupted) {
            if (parentStopped()) {
                failure = stop
                throw stop
            }
            null
        } catch (caught: Throwable) {
            failure = caught
            throw caught
        } finally {
            failure.suppressing {
                try {
                    execution?.flush()
                } finally {
                    release()
                }
                if (failure == null && !parentStopped()) execution?.resume()
            }
        }
    }
    fun interrupted(): QfNraResult.Unknown = QfNraResult.Unknown(interruptionReason, snapshot())
    fun snapshot(): QfNraStats = QfNraStats(projectedPolynomials, liftedCells, spent,
        dyadicAttempts, dyadicBases, coupledWorkDeclines, dyadicPreExtractionDeclines,
        booleanTheoryRegions, booleanTheoryAtoms, booleanTheoryConstantRefutations,
        booleanTheoryResourceRefusals, lastBooleanTheoryResource, equationalSections, equationalRootLevels,
        envelopeQueries, envelopeRefutations, envelopeRefinements)
}
