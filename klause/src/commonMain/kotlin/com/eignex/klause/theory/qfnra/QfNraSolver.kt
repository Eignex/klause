package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResource
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.requireVariableCounts
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import com.eignex.klause.util.awaitResult
import com.eignex.klause.util.suppressing
import com.eignex.util.collections.IntArrayList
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
}

internal fun solveQfNra(
    formula: PolynomialRealFormula,
    boolCount: Int,
    realCount: Int,
    params: QfNraParams = QfNraParams(),
    condition: PolynomialCondition = PolynomialCondition(),
): QfNraResult {
    val query = QfNraQuery(formula, boolCount, realCount, params, condition)
    try {
        while (true) query.next()?.let { return it }
    } finally {
        query.close()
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
    preparedRoot: PreparedPolynomialRoot? = null,
    private val collectConflictCore: Boolean = false,
) : AutoCloseable {
    private val work = QfNraWork(params)
    private val bnbTuning: BnbTuning = params.bnbTuning
    private val lpEngineTuning: LpEngineTuning = params.lpEngineTuning
    private val arithmetic = PolynomialArithmetic(work, params.polynomialLimits).also {
        work.execution = it.execution
    }
    var projectionObserver: ((Int, List<Polynomial>, Polynomial?) -> Unit)? = null
    var reducedRegionObserver: ((List<PolynomialAtom>) -> Unit)? = null
    var partialConflictObserver: ((List<PolynomialAtom>) -> Unit)? = null
    val stats: QfNraStats get() = work.snapshot()
    val progress = PolynomialQueryProgress()
    var probeCompleted: Boolean = false
        private set
    private var result: QfNraResult? = null
    private var envelopePruning: PolynomialLpPruning? = null
    private var envelopeSpent = 0L
    private var firstAdvance = true
    private var acceptingWitness = false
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
        val normalized = if (delta.isEmpty) {
            preparedRoot.normalized
        } else {
            preparedRoot.normalized.conjoinCondition(delta, boolCount, realCount, arithmetic)
        }
        val savedReduction = preparedRoot.reduction
        if (savedReduction == null) {
            val searchBase = if (delta.isEmpty) {
                preparedRoot.normalized
            } else {
                preparedRoot.normalized.conjoinCondition(delta, boolCount, realCount, arithmetic, fixed)
            }
            return QueryBase(normalized, null, searchBase, fixed, recordRootStages = delta.isEmpty)
        }
        val eliminated = savedReduction.eliminatedVariables
        val filteredFixed = if (eliminated.isEmpty()) fixed else fixed.filterKeys { it !in eliminated }
        val reduced = if (delta.isEmpty) {
            savedReduction.formula
        } else {
            try {
                savedReduction.formula.conjoinCondition(
                    delta, boolCount, realCount, arithmetic, filteredFixed,
                ) { savedReduction.substituteForward(it, arithmetic) }
            } catch (_: PolynomialResourceLimit) {
                null
            }
        }
        return if (reduced != null) {
            QueryBase(normalized, savedReduction, reduced, filteredFixed, recordRootStages = false)
        } else {
            val fallback = preparedRoot.normalized.conjoinCondition(delta, boolCount, realCount, arithmetic, fixed)
            QueryBase(normalized, null, fallback, fixed, recordRootStages = false)
        }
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
                val extracted = awaitResult(extractConflictCore(formula, condition, fixed, algebraic)).core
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
                PolynomialLpPruning(it, realCount, arithmetic, work, params.bnbTuning, params.lpEngineTuning)
            }
            yield(null)
            work.equationalSections = 0
            val preparingFormula = PolynomialFormulaReduction.stages(searchBase, realCount, arithmetic) {
                val sections = checkNotNull(work.equationalSections)
                work.equationalSections = sections + minOf(1L, Long.MAX_VALUE - sections)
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
                            searching = search(normalized, stage, rootReduction, searchFixed, algebraic)
                            searched = stage
                            declined = null
                            progress.started(stage)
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
                            searching = search(normalized, reduction, rootReduction, searchFixed, algebraic)
                            searched = reduction
                            declined = null
                            progress.started(reduction)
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
            val reason = if (work.limitReached) QfNraReason.WorkLimit else QfNraReason.Interrupted
            yield(QfNraResult.Unknown(reason, work.snapshot()))
        } catch (stop: PolynomialResourceLimit) {
            yield(QfNraResult.Unknown(QfNraReason.ResourceLimit, work.snapshot(), stop.resource))
        }
    }.iterator()

    private fun envelopeAllowance(): Long = (work.spentWork - envelopeSpent - envelopeSpent).coerceAtLeast(0L)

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
                    val iter = rootReduction.prepareReconstruction(baseCoords, arithmetic, algebraic)
                    var reconstructed: Map<Int, AlgebraicReal>? = null
                    while (reconstructed == null) reconstructed = iter.next()
                    reconstructed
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
                    QfNraResult.Satisfiable(witness, work.snapshot())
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
            refuted = refutePolynomialSigns(reducedFormula, arithmetic, MAX_WITNESS_ATOMS, MAX_WITNESS_TERMS) ||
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
            yield(
                if (refuted) {
                    QfNraResult.Unsatisfiable(work.snapshot())
                } else {
                    QfNraResult.Satisfiable(checkNotNull(checked), work.snapshot())
                },
            )
            return@sequence
        }
        yield(null)
        initRegionStats()
        val regionSearch = reducedFormula.booleanRegionSearch(
            arithmetic,
            progress,
            onConflict = {
                partialConflictObserver?.let { observer -> arithmetic.execution.handoff { observer(it) } }
            },
        )
        val outcome = awaitResult(
            exploreRegions(
                regionSearch = regionSearch,
                reducedFormula = reducedFormula,
                fixed = fixed,
                algebraic = algebraic,
                verifyPoint = { region, point ->
                    val checked = acceptWitness {
                        val assignment = checkNotNull(awaitResult(prepareSampleCheck(reducedFormula, point,
                            boolCount, arithmetic, algebraic, region)).assignment)
                        restoreSourceWitness(assignment, normalized, formulaReduction, rootReduction, algebraic)
                    }
                    checked
                },
            ),
        )
        yield(outcome)
    }.iterator()

    private fun initRegionStats() {
        work.equationalRootLevels = work.equationalRootLevels ?: 0
        work.booleanTheoryRegions = work.booleanTheoryRegions ?: 0
        work.booleanTheoryAtoms = work.booleanTheoryAtoms ?: 0
        work.booleanTheoryConstantRefutations = work.booleanTheoryConstantRefutations ?: 0
        work.booleanTheoryResourceRefusals = work.booleanTheoryResourceRefusals ?: 0
    }

    @Suppress("LongMethod", "CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    private fun extractConflictCore(
        formula: PolynomialRealFormula,
        condition: PolynomialCondition,
        fixed: Map<Int, BigFraction>,
        algebraic: AlgebraicArithmetic,
    ): Iterator<ConflictCoreResult?> = sequence<ConflictCoreResult?> {
        val budget = maxOf(INITIAL_POLYNOMIAL_BOUND_WORK, work.spentWork)
        val deadline = work.spentWork + minOf(budget, Long.MAX_VALUE - work.spentWork)
        fun withinBudget(): Boolean = !work() && work.spentWork < deadline
        if (!withinBudget()) {
            yield(ConflictCoreResult(null))
            return@sequence
        }
        try {
            val baseNormalized = PolynomialFormula.normalize(formula, arithmetic)
            val assumptions = baseNormalized.conditionedAssumptions(condition, arithmetic)
            yield(null)
            if (!withinBudget()) {
                yield(ConflictCoreResult(null))
                return@sequence
            }
            val forced = when (val result = assumptions.forcedAtomsWithAssumptions(arithmetic)) {
                is ForcedAssumptionState.Conflict -> {
                    yield(ConflictCoreResult(result.core))
                    return@sequence
                }
                is ForcedAssumptionState.Consistent -> result
            }
            assumptions.refuteBooleanWithCore(arithmetic)?.let { core ->
                yield(ConflictCoreResult(core))
                return@sequence
            }
            if (forced.atoms.isNotEmpty() && withinBudget()) {
                val signProp = PolynomialSignPropagation(realCount, arithmetic)
                if (awaitResult(signProp.prepare(forced.atoms))) {
                    yield(ConflictCoreResult(assumptions.coreForAtomIndices(forced, signProp.conflictCoreTags())))
                    return@sequence
                }
                val lpAllowance = minOf(INITIAL_POLYNOMIAL_BOUND_WORK, (deadline - work.spentWork).coerceAtLeast(0L))
                val lpCore = work.envelope(lpAllowance) {
                    checkExactPolynomialRegionInfeasibleCore(
                        forced.atoms, realCount, arithmetic, work, bnbTuning, lpEngineTuning,
                    )
                }
                if (lpCore != null) {
                    yield(ConflictCoreResult(assumptions.coreForAtomIndices(forced, lpCore)))
                    return@sequence
                }
            }
            if (!withinBudget()) {
                yield(ConflictCoreResult(null))
                return@sequence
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
                        checkNotNull(awaitResult(prepareSampleCheck(assumptions.formula, point,
                            boolCount, arithmetic, algebraic, region)).assignment)
                    }
                },
                buildUnsatCore = { assumptions.coreFromIndices(regionSearch.conflictAssumptionIndices()) },
            )
            while (exploring.hasNext()) {
                if (!withinBudget()) {
                    yield(ConflictCoreResult(null))
                    return@sequence
                }
                when (val step = exploring.next()) {
                    null -> yield(null)
                    is QfNraResult.Unsatisfiable -> {
                        yield(ConflictCoreResult(step.conflictCore))
                        return@sequence
                    }
                    else -> {
                        yield(ConflictCoreResult(null))
                        return@sequence
                    }
                }
            }
            yield(ConflictCoreResult(null))
        } catch (_: PolynomialInterrupted) {
            yield(ConflictCoreResult(null))
        } catch (_: PolynomialResourceLimit) {
            yield(ConflictCoreResult(null))
        }
    }.iterator()

    private class ConflictCoreResult(val core: PolynomialConflictCore?)

    @Suppress("LongMethod", "CyclomaticComplexMethod", "NestedBlockDepth")
    private fun exploreRegions(
        regionSearch: PolynomialBooleanRegions,
        reducedFormula: PolynomialFormula,
        fixed: Map<Int, BigFraction>,
        algebraic: AlgebraicArithmetic,
        verifyPoint: suspend SequenceScope<QfNraResult?>.(
            PolynomialBooleanRegion,
            Map<Int, AlgebraicReal>,
        ) -> QfNraAssignment,
        buildUnsatCore: (() -> PolynomialConflictCore)? = null,
    ): Iterator<QfNraResult?> = sequence<QfNraResult?> {
        val regions = regionSearch.prepare()
        var incomplete: PolynomialResource? = null
        while (true) {
            if (!regions.hasNext()) break
            val region = regions.next()
            if (region == null) {
                yield(null)
                continue
            }
            progress.enteredRegion(work.spentWork)
            val count = checkNotNull(work.booleanTheoryRegions)
            work.booleanTheoryRegions = count + minOf(1L, Long.MAX_VALUE - count)
            val atomTotal = checkNotNull(work.booleanTheoryAtoms)
            work.booleanTheoryAtoms = atomTotal + minOf(region.atoms.size.toLong(), Long.MAX_VALUE - atomTotal)
            try {
                val regionAtomIds = IntArray(region.atoms.size)
                val regionalAtoms = ArrayList<PolynomialAtom>(region.atoms.size)
                var pos = 0
                var failedConstant = -1
                for ((id, truth) in region.atoms) {
                    arithmetic.step()
                    regionAtomIds[pos++] = id
                    val signedAtom = reducedFormula.atoms[id].let { if (truth) it else it.complemented() }
                    regionalAtoms.add(signedAtom)
                    if (failedConstant < 0 && signedAtom.polynomial.variables.isEmpty()) {
                        val sign = signedAtom.polynomial.terms.firstOrNull()?.coefficient?.signum() ?: 0
                        if (!signedAtom.holds(sign)) failedConstant = id
                    }
                }
                if (failedConstant >= 0) {
                    val constants = checkNotNull(work.booleanTheoryConstantRefutations)
                    work.booleanTheoryConstantRefutations = constants + minOf(1L, Long.MAX_VALUE - constants)
                    regionSearch.rejectLastRegion(intArrayOf(failedConstant))
                    continue
                }
                val components = splitRegionComponents(regionalAtoms)
                if (components.size <= 1) {
                    val outcome = awaitResult(
                        solveRegionComponent(
                            reducedFormula = reducedFormula,
                            region = region,
                            regionAtomIds = regionAtomIds,
                            regionalAtoms = regionalAtoms,
                            fixed = fixed,
                            algebraic = algebraic,
                            useReducedFormulaDirectly = true,
                        ),
                    )
                    when (outcome) {
                        is RegionComponentOutcome.Feasible -> {
                            val checked = verifyPoint(region, outcome.point)
                            arithmetic.step()
                            yield(QfNraResult.Satisfiable(checked, work.snapshot()))
                            return@sequence
                        }
                        is RegionComponentOutcome.Refuted -> {
                            regionSearch.rejectLastRegion(outcome.coreAtomIds)
                            continue
                        }
                    }
                } else {
                    val combinedPoint = HashMap<Int, AlgebraicReal>()
                    for (variable in 0 until realCount) {
                        arithmetic.step()
                        combinedPoint[variable] = algebraic.rational(fixed[variable] ?: BigFraction.ZERO)
                    }
                    var refutedCore: IntArray? = null
                    for (comp in components) {
                        val compAtomIds = IntArray(comp.size) { regionAtomIds[comp[it]] }
                        val compAtoms = ArrayList<PolynomialAtom>(comp.size)
                        val compRegionAtoms = LinkedHashMap<Int, Boolean>(comp.size)
                        for (i in comp.indices) {
                            arithmetic.step()
                            val idx = comp[i]
                            compAtoms.add(regionalAtoms[idx])
                            val atomId = regionAtomIds[idx]
                            compRegionAtoms[atomId] = region.atoms.getValue(atomId)
                        }
                        val compRegion = PolynomialBooleanRegion(compRegionAtoms, region.bools)
                        val outcome = awaitResult(
                            solveRegionComponent(
                                reducedFormula = reducedFormula,
                                region = compRegion,
                                regionAtomIds = compAtomIds,
                                regionalAtoms = compAtoms,
                                fixed = fixed,
                                algebraic = algebraic,
                                useReducedFormulaDirectly = true,
                            ),
                        )
                        when (outcome) {
                            is RegionComponentOutcome.Feasible -> {
                                for (atom in compAtoms) {
                                    for (v in atom.polynomial.variables) {
                                        arithmetic.step()
                                        outcome.point[v]?.let { combinedPoint[v] = it }
                                    }
                                }
                            }
                            is RegionComponentOutcome.Refuted -> {
                                refutedCore = outcome.coreAtomIds
                                break
                            }
                        }
                    }
                    if (refutedCore != null) {
                        regionSearch.rejectLastRegion(refutedCore)
                        continue
                    }
                    val checked = verifyPoint(region, combinedPoint)
                    arithmetic.step()
                    yield(QfNraResult.Satisfiable(checked, work.snapshot()))
                    return@sequence
                }
            } catch (stop: PolynomialResourceLimit) {
                // An incomplete region can be skipped for SAT search, but withholds source exhaustion.
                if (incomplete == null) incomplete = stop.resource
                val refusals = checkNotNull(work.booleanTheoryResourceRefusals)
                work.booleanTheoryResourceRefusals = refusals + minOf(1L, Long.MAX_VALUE - refusals)
                work.lastBooleanTheoryResource = stop.resource
                yield(null)
            }
        }
        arithmetic.step()
        yield(
            if (incomplete == null) {
                QfNraResult.Unsatisfiable(work.snapshot(), buildUnsatCore?.invoke())
            } else {
                QfNraResult.Unknown(QfNraReason.ResourceLimit, work.snapshot(), incomplete)
            },
        )
    }.iterator()

    @Suppress("LongMethod", "CyclomaticComplexMethod", "NestedBlockDepth")
    private fun solveRegionComponent(
        reducedFormula: PolynomialFormula,
        region: PolynomialBooleanRegion,
        regionAtomIds: IntArray,
        regionalAtoms: List<PolynomialAtom>,
        fixed: Map<Int, BigFraction>,
        algebraic: AlgebraicArithmetic,
        @Suppress("UNUSED_PARAMETER") useReducedFormulaDirectly: Boolean,
    ): Iterator<RegionComponentOutcome?> = sequence {
        val beforeLp = work.spentWork
        val lpCore = try {
            work.envelope(envelopeAllowance()) {
                checkExactPolynomialRegionInfeasibleCore(
                    regionalAtoms, realCount, arithmetic, work, bnbTuning, lpEngineTuning,
                )
            }
        } finally {
            envelopeSpent += work.spentWork - beforeLp
        }
        if (lpCore != null) {
            work.envelopeRefutations++
            val mapped = IntArray(lpCore.size) { regionAtomIds[lpCore[it]] }
            yield(RegionComponentOutcome.Refuted(mapped))
            return@sequence
        }
        if (!regionFeasible(reducedFormula, region, emptyMap(), arithmetic, algebraic)) {
            val constants = checkNotNull(work.booleanTheoryConstantRefutations)
            work.booleanTheoryConstantRefutations = constants + minOf(1L, Long.MAX_VALUE - constants)
            yield(RegionComponentOutcome.Refuted(regionAtomIds))
            return@sequence
        }
        val reducing = PolynomialAffineReduction.prepare(reducedFormula, region, realCount, arithmetic) {
            val sections = checkNotNull(work.equationalSections)
            work.equationalSections = sections + minOf(1L, Long.MAX_VALUE - sections)
        }
        val reduction = awaitResult(reducing)
        if (reduction.inconsistent) {
            yield(RegionComponentOutcome.Refuted(regionAtomIds))
            return@sequence
        }
        reducedRegionObserver?.let { observer -> arithmetic.execution.handoff { observer(reduction.atoms) } }
        val activeFormula = if (reduction.changed) {
            PolynomialFormula.conjunction(reduction.atoms, arithmetic)
        } else reducedFormula
        if (activeFormula.isConstantFalse) {
            yield(RegionComponentOutcome.Refuted(regionAtomIds))
            return@sequence
        }
        val activeRegion = if (reduction.changed) {
            PolynomialBooleanRegion(activeFormula.atoms.indices.associateWith {
                arithmetic.step()
                true
            }, region.bools)
        } else region
        val nonzero = ArrayList<Polynomial>()
        val nonzeroAtomIds = IntArrayList()
        val fixedAtomIds = IntArrayList()
        val polynomials = activeRegion.atoms.map { (index, truth) ->
            arithmetic.step()
            val atom = activeFormula.atoms[index]
            if (atom.holds(0) != truth) {
                nonzero.add(atom.polynomial)
                nonzeroAtomIds.add(index)
            }
            if (fixed.isNotEmpty() && atom.polynomial.variables.size == 1 &&
                atom.polynomial.variables[0] in fixed
            ) {
                fixedAtomIds.add(index)
            }
            atom.polynomial
        }
        val equationAtomIds = IntArrayList()
        val equations = activeRegion.atoms.mapNotNull { (index, truth) ->
            arithmetic.step()
            val atom = activeFormula.atoms[index]
            if ((atom.relation == PolynomialRelation.EQ && truth) ||
                (atom.relation == PolynomialRelation.NE && !truth)
            ) {
                equationAtomIds.add(index)
                atom.polynomial
            } else null
        }
        val order = polynomialVariableOrder(polynomials, realCount, arithmetic)
        val ordered = ArrayList<Polynomial>()
        val distinct = HashSet<Polynomial>()
        for (polynomial in polynomials) {
            arithmetic.step()
            if (distinct.add(polynomial)) ordered.add(polynomial)
        }
        val family = LinkedHashSet<Polynomial>()
        var included = 0
        var finishProjection = false
        var complete: Boolean
        var finalCore = regionAtomIds
        do {
            arithmetic.step()
            if (finishProjection) {
                while (included < ordered.size) {
                    arithmetic.step()
                    family.add(ordered[included++])
                }
            } else if (included < ordered.size) {
                family.add(ordered[included++])
            }
            complete = included == ordered.size
            try {
                val selected = family.map {
                    arithmetic.step()
                    it
                }
                val required = equations.filter {
                    arithmetic.step()
                    it in family
                }
                val exclusions = nonzero.filter {
                    arithmetic.step()
                    it in family
                }
                val pending = PolynomialProjection.prepare(
                    selected,
                    realCount,
                    arithmetic,
                    required,
                    order,
                    nonzeroPolynomials = exclusions,
                    onElimination = { variable, operands, root ->
                        projectionObserver?.let { observer ->
                            arithmetic.execution.handoff { observer(variable, operands, root) }
                        }
                    },
                    onRootSection = {
                        val roots = checkNotNull(work.equationalRootLevels)
                        work.equationalRootLevels = roots + minOf(1L, Long.MAX_VALUE - roots)
                    },
                    subresultantCache = subresultantCache,
                ) {
                    val sections = checkNotNull(work.equationalSections)
                    work.equationalSections = sections + minOf(1L, Long.MAX_VALUE - sections)
                }
                val projection = awaitResult(pending)
                if (projection.inconsistentEquations) {
                    if (!reduction.changed) {
                        val core = IntArrayList()
                        val seen = BooleanArray(activeFormula.atoms.size)
                        fun addIfInFamily(id: Int) {
                            if (!seen[id] && activeFormula.atoms[id].polynomial in family) {
                                seen[id] = true
                                core.add(id)
                            }
                        }
                        for (i in 0 until equationAtomIds.size) addIfInFamily(equationAtomIds[i])
                        for (i in 0 until nonzeroAtomIds.size) addIfInFamily(nonzeroAtomIds[i])
                        if (core.size > 0) finalCore = core.toIntArray()
                    }
                    break
                }
                work.projectedPolynomials += minOf(
                    projection.polynomialCount,
                    Long.MAX_VALUE - work.projectedPolynomials,
                )
                yield(null)
                val lifting = prepareCellSearch(activeFormula, activeRegion, projection,
                    arithmetic, algebraic, work, fixed, if (complete) null else family)
                val searchResult = awaitResult(lifting)
                val candidate = searchResult.point
                if (candidate != null) {
                    val point = if (!reduction.changed) candidate else {
                        val assignment = checkNotNull(awaitResult(prepareSampleCheck(activeFormula,
                            candidate, boolCount, arithmetic, algebraic, activeRegion)).assignment)
                        awaitResult(reduction.prepareReconstruction(assignment, arithmetic, algebraic))
                    }
                    yield(RegionComponentOutcome.Feasible(point))
                    return@sequence
                }
                if (complete && !reduction.changed) {
                    val rejected = searchResult.rejectedAtoms
                    if (rejected != null) {
                        val merged = IntArrayList(
                            rejected.size + equationAtomIds.size + nonzeroAtomIds.size + fixedAtomIds.size,
                        )
                        val seen = BooleanArray(activeFormula.atoms.size)
                        fun addCoreAtom(id: Int) {
                            if (!seen[id]) {
                                seen[id] = true
                                merged.add(id)
                            }
                        }
                        for (i in 0 until equationAtomIds.size) addCoreAtom(equationAtomIds[i])
                        for (i in 0 until nonzeroAtomIds.size) addCoreAtom(nonzeroAtomIds[i])
                        for (i in 0 until fixedAtomIds.size) addCoreAtom(fixedAtomIds[i])
                        for (i in rejected.indices) addCoreAtom(rejected[i])
                        if (merged.size > 0) finalCore = merged.toIntArray()
                    }
                }
            } catch (stop: PolynomialResourceLimit) {
                if (complete) throw stop
                // A larger required family can admit a section that avoids the refused projection.
                finishProjection = true
            }
            // A partial projection's rejected samples do not exhaust the source region.
            yield(null)
        } while (!complete)
        yield(RegionComponentOutcome.Refuted(finalCore))
    }.iterator()

    private fun splitRegionComponents(atoms: List<PolynomialAtom>): List<IntArray> {
        val m = atoms.size
        if (m <= 1 || realCount <= 1) return listOf(IntArray(m) { it })
        val parent = IntArray(m) { it }
        fun find(x: Int): Int {
            var cur = x
            while (parent[cur] != cur) {
                parent[cur] = parent[parent[cur]]
                cur = parent[cur]
            }
            return cur
        }
        fun union(a: Int, b: Int) {
            val ra = find(a)
            val rb = find(b)
            if (ra != rb) parent[rb] = ra
        }
        val varOwner = IntArray(realCount) { -1 }
        for (i in 0 until m) {
            arithmetic.step()
            for (v in atoms[i].polynomial.variables) {
                arithmetic.step()
                val owner = varOwner[v]
                if (owner < 0) varOwner[v] = i else union(owner, i)
            }
        }
        val groups = LinkedHashMap<Int, IntArrayList>()
        for (i in 0 until m) {
            arithmetic.step()
            if (atoms[i].polynomial.variables.isEmpty()) continue
            val root = find(i)
            groups.getOrPut(root) { IntArrayList() }.add(i)
        }
        if (groups.size <= 1) return listOf(IntArray(m) { it })
        val list = ArrayList<IntArray>(groups.size)
        for (group in groups.values) list.add(group.toIntArray())
        list.sortBy { it.size }
        return list
    }

    private sealed interface RegionComponentOutcome {
        class Feasible(val point: Map<Int, AlgebraicReal>) : RegionComponentOutcome
        class Refuted(val coreAtomIds: IntArray) : RegionComponentOutcome
    }

    @Suppress("LongParameterList")
    private suspend fun SequenceScope<QfNraResult?>.restoreSourceWitness(
        assignment: QfNraAssignment,
        normalized: PolynomialFormula,
        reduction: PolynomialFormulaReduction,
        rootReduction: PolynomialFormulaReduction?,
        algebraic: AlgebraicArithmetic,
    ): QfNraAssignment {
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
        return checkNotNull(checked.assignment)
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
            QfNraResult.Unknown(
                if (work.limitReached) QfNraReason.WorkLimit else QfNraReason.Interrupted,
                work.snapshot(),
            )
        }
        return when (next) {
            is QfNraResult.Satisfiable -> next.copy(stats = work.snapshot())
            is QfNraResult.Unsatisfiable -> next.copy(stats = work.snapshot())
            is QfNraResult.Unknown -> next.copy(stats = work.snapshot())
            null -> null
        }.also {
            result = it
            if (it != null) close()
        }
    }
}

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

    @Suppress("ThrowingExceptionFromFinally", "ThrowsCount") // cleanup preserves primary failures
    fun <T> envelope(allowance: Long, block: () -> T): T? {
        execution?.flush()
        check(envelopeEnd == null)
        if (allowance == 0L) return null
        envelopeEnd = spent + minOf(allowance, Long.MAX_VALUE - spent)
        envelopeParentStopped = false
        var failure: Throwable? = null
        return try {
            block()
        } catch (stop: PolynomialInterrupted) {
            if (envelopeParentStopped) {
                failure = stop
                throw stop
            }
            null
        } catch (_: TranscendentalInterrupted) {
            if (envelopeParentStopped) {
                val stop = PolynomialInterrupted()
                failure = stop
                throw stop
            }
            null
        } catch (_: PolynomialResourceLimit) {
            null
        } catch (_: TranscendentalResourceLimit) {
            null
        } catch (caught: Throwable) {
            failure = caught
            throw caught
        } finally {
            failure.suppressing {
                try {
                    execution?.flush()
                } finally {
                    envelopeEnd = null
                }
                if (failure == null) {
                    if (envelopeParentStopped) throw PolynomialInterrupted()
                    execution?.resume()
                }
            }
        }
    }
    fun probe(block: () -> QfNraAssignment?): QfNraAssignment? {
        execution?.flush()
        check(probeEnd == null)
        val remaining = (witnessWork - probeSpent).coerceAtLeast(0)
        if (remaining == 0L) return null
        probeStart = spent
        probeEnd = spent + minOf(remaining, Long.MAX_VALUE - spent)
        probeParentStopped = false
        var failure: Throwable? = null
        return try {
            block()
        } catch (stop: PolynomialInterrupted) {
            // An enclosing stop remains terminal even if its predicate later clears.
            if (probeParentStopped) {
                failure = stop
                throw stop
            }
            null
        } catch (_: PolynomialResourceLimit) {
            null
        } catch (caught: Throwable) {
            failure = caught
            throw caught
        } finally {
            failure.suppressing {
                try {
                    execution?.flush()
                } finally {
                    probeSpent += minOf(spent - probeStart, Long.MAX_VALUE - probeSpent)
                    probeEnd = null
                }
                if (failure == null && !probeParentStopped) execution?.resume()
            }
        }
    }
    fun coupled(block: () -> QfNraAssignment?): QfNraAssignment? {
        execution?.flush()
        check(probeEnd != null && coupledEnd == null)
        coupledEnd = probeStart + minOf(witnessWork / 2, Long.MAX_VALUE - probeStart)
        var failure: Throwable? = null
        return try {
            block()
        } catch (stop: PolynomialInterrupted) {
            if (probeParentStopped) {
                failure = stop
                throw stop
            }
            if (coupledEnd?.let { spent >= it } == true) {
                coupledWorkDeclines += minOf(1L, Long.MAX_VALUE - coupledWorkDeclines)
                if (dyadicPreExtraction) {
                    dyadicPreExtractionDeclines += minOf(1L, Long.MAX_VALUE - dyadicPreExtractionDeclines)
                }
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
                    coupledEnd = null
                    dyadicPreExtraction = false
                }
                if (failure == null && !probeParentStopped) execution?.resume()
            }
        }
    }
    fun snapshot(): QfNraStats = QfNraStats(projectedPolynomials, liftedCells, spent,
        dyadicAttempts, dyadicBases, coupledWorkDeclines, dyadicPreExtractionDeclines,
        booleanTheoryRegions, booleanTheoryAtoms, booleanTheoryConstantRefutations,
        booleanTheoryResourceRefusals, lastBooleanTheoryResource, equationalSections, equationalRootLevels,
        envelopeQueries, envelopeRefutations, envelopeRefinements)
}
