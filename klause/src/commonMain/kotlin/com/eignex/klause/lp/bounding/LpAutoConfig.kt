package com.eignex.klause.lp.bounding

import com.eignex.klause.bound.BOUND_WORK_PER_CHECK
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.arithmetic.estimatedLpRows
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.scheduling.prepareSchedulingViews
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.lp.ElementLpChoices
import com.eignex.klause.lp.HullFamily
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.RootBoxes
import com.eignex.klause.lp.cut.schedulingEndpoint
import com.eignex.klause.lp.lpHullFamily
import com.eignex.klause.lp.prepareLpHull
import com.eignex.klause.lp.prepareRootBoxes
import com.eignex.klause.lp.prepareStatesBothBounds
import com.eignex.klause.lp.relaxation.CumulativeRelaxation
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.lp.relaxation.TimeIndexedWindowAccumulator
import com.eignex.klause.lp.relaxation.prepareCandidateArcCount
import com.eignex.klause.lp.rootDomainOf
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.CONSTRUCTION_BATCH_SIZE
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul

internal data class LpAdmission(
    val estimatedRows: Long,
    val estimatedColumns: Long,
    val estimatedCells: Long,
    val structurallyApplicable: Boolean,
    val boundingPermitted: Boolean,
    val explicitBounding: Boolean,
    val plan: LpPlan,
    val elementIndexes: Set<Int>? = null,
)

/**
 * Structural auto-configuration of the LP-relaxation family. Each technique is enabled only when the
 * problem contains the structure it targets and the [LpConfig] emphasis permits its cost tier:
 *
 *  - **[LpPlan.bounding]**: LP-emittable rows ([Linear], ...) or a global whose
 *    relaxation or cuts need the LP. With it come objective propagation, Farkas learning
 *    ([LpPlan.learn]) and the LP-rounding probe ([LpPlan.probe]).
 *  - **[LpPlan.cuts]**: LP bounding is active and the cost tier permits separation.
 *  - **Hulls** ([LpPlan.circuit], [LpPlan.element], [LpPlan.table], [LpPlan.nValue], ...): the
 *    matching global ([Circuit], [Element], [Table], [NValue], ...) is present.
 *  - **[LpPlan.lagrangian]**: an [AllDifferent] is present.
 *  - **[LpPlan.energeticReasoning]**: a [Cumulative] is present. When this path enables it,
 *    [LpPlan.energeticEvery] is derived from the task counts so the window scan stays within
 *    [ENERGETIC_OPS_PER_CHECK] per check.
 *  - **[LpPlan.cumulative]**: [CumulativeRelaxation] proves a makespan link for a scheduling global.
 *
 * Optional expanded hulls compete smallest-first for [KlauseConfig.lpMaxTableauCells]; linear rows
 * are admitted regardless of this hull budget. The Lagrangian and scheduling bounds fund themselves
 * from the solve's per-check work cadence. Every flag is OR-ed onto `base`, so an explicit caller
 * setting bypasses the guard and is never turned off.
 */
object LpAutoConfig {

    /**
     * Per-check operation budget the auto-derived [LpPlan.energeticEvery] normalises to:
     * `cadence = ceil(Σ tasksᵢ³ / budget)`.
     */
    const val ENERGETIC_OPS_PER_CHECK: Long = BOUND_WORK_PER_CHECK

    /**
     * At [LpEmphasis.DEFAULT] an [LpTiming.EXHAUSTIVE] hull is still admitted when its estimated added
     * `cols + rows` stay at most this: the per-node simplex already pays for an LP, and a small hull only
     * tightens it. The size budget still caps the admitted stack.
     */
    const val SMALL_HULL_DIM: Long = 128L

    /** [resolve] at the [LpEmphasis.AGGRESSIVE] ceiling. */
    fun recommend(problem: Problem, base: LpPlan = LpPlan()): LpPlan = resolve(problem, LpConfig.AGGRESSIVE, base)

    /**
     * `base` with each LP technique enabled where [problem]'s structure makes it applicable and [config]
     * permits it. Flags are OR-ed onto `base`, so an explicit caller setting is never turned off.
     */
    @Suppress("CyclomaticComplexMethod")
    fun resolve(problem: Problem, config: LpConfig, base: LpPlan = LpPlan()): LpPlan {
        var result: LpPlan? = null
        sequence<Unit> { result = prepare(problem, config, base) }.forEach { }
        return checkNotNull(result)
    }

    internal fun resolve(
        problem: Problem,
        config: LpConfig,
        base: LpPlan,
        objective: LinearObjective?,
        tuning: LpTuning = LpTuning.DEFAULT,
    ): LpPlan {
        var result: LpPlan? = null
        sequence<Unit> { result = prepare(problem, config, base, objective, tuning = tuning) }.forEach { }
        return checkNotNull(result)
    }

    internal fun admission(
        problem: Problem,
        config: LpConfig,
        base: LpPlan,
        tuning: LpTuning = LpTuning.DEFAULT,
    ): LpAdmission {
        var result: LpAdmission? = null
        sequence { prepare(problem, config, base, tuning = tuning) { result = it } }.forEach { }
        return checkNotNull(result)
    }

    private class FactorSummary {
        var lpEmittable = false
        var allDifferent = false
        var globalCardinality = false
        var cumulative = false
        var completionCuts = false
        var energeticOps = 0L
        var pseudoBoolean = false
        var circuit = false
        var constArrayElement = false
        var table = false
        var nValue = false
        var mdd = false
        var gccCount = false
        var diffn = false
        var arrayMinMax = false
        var product = false
        var rows = 0L
    }

    private suspend fun SequenceScope<Unit>.scanFactors(problem: Problem, binaryIntegerView: Boolean): FactorSummary {
        val scan = FactorSummary()
        var visits = 0
        for (f in problem.factors) {
            if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
            if (f is Linear) {
                scan.lpEmittable = true
                scan.rows += f.estimatedLpRows
                continue
            }
            when (f) {
                is ReifiedPseudoBoolean, is ReifiedCardinality -> {
                    if (f is ReifiedPseudoBoolean && !permitsLongPseudoBoolean(f.constants)) continue
                    scan.lpEmittable = true
                    scan.rows += 2
                }

                is Cardinality -> {
                    if (binaryIntegerView) scan.lpEmittable = true
                    scan.rows += f.impliedLinearRows.size
                }

                is Clause -> {
                    if (binaryIntegerView) scan.lpEmittable = true
                    scan.rows += 1
                }

                is AllDifferent -> if (!f.isAffine) scan.allDifferent = true

                is GlobalCardinality -> {
                    scan.globalCardinality = true
                    if (f.countVars != null && f.presents.isEmpty()) scan.gccCount = true
                }

                is Cumulative -> {
                    scan.cumulative = true
                    scan.completionCuts = scan.completionCuts || f.starts.size >= 2
                    val t = f.starts.size.toLong()
                    scan.energeticOps = saturatedAdd(scan.energeticOps, saturatedMul(saturatedMul(t, t), t))
                }

                is PseudoBoolean -> {
                    if (!permitsLongPseudoBoolean(f.constants)) continue
                    scan.pseudoBoolean = true
                    scan.rows += 1
                }

                is Circuit -> scan.circuit = true

                // A variable-array Element builds the big-M form of the hull.
                is Element -> if (!f.isReal) scan.constArrayElement = true

                is ArrayMinMax -> if (!f.isReal) scan.arrayMinMax = true

                is Product -> if (f.isInteger) scan.product = true

                is Table -> scan.table = true

                is NValue -> scan.nValue = true

                is Mdd -> scan.mdd = true

                is Diffn -> scan.diffn = true

                else -> Unit
            }
        }
        return scan
    }

    internal suspend fun SequenceScope<Unit>.prepare(
        problem: Problem,
        config: LpConfig,
        base: LpPlan,
        objective: LinearObjective? = null,
        sourcePreparation: LpSourcePreparation = config.sourcePreparation ?: base.sourcePreparation,
        tuning: LpTuning = LpTuning.DEFAULT,
        observe: ((LpAdmission) -> Unit)? = null,
    ): LpPlan {
        val scan = scanFactors(problem, objective?.binaryIntegerSource != null)
        suspend fun SequenceScope<Unit>.planCount(diffn: Boolean): Int {
            val owner = CumulativeRelaxation(
                problem, includeCumulative = !diffn, includeDiffn = diffn, deferred = true, tuning = tuning.relaxation,
            )
            owner.preparation().forEach { yield(Unit) }
            return owner.plans.size
        }

        // Count Diffn separately because it has its own admission policy.
        val makespanPlans = if (scan.cumulative) planCount(diffn = false) else 0
        val diffnPlans = if (scan.diffn) planCount(diffn = true) else 0
        val rows = scan.rows + makespanPlans + diffnPlans
        val baseCols = problem.numIntVars.toLong() + problem.numBoolVars.toLong() + problem.numRealVars.toLong()
        val baseCap = problem.settings.lpMaxTableauCells
        val cells = tableauCells(rows, baseCols)

        val cutEligible = scan.allDifferent || scan.globalCardinality
        val schedulingCutEligible = scan.completionCuts && base.schedulingCompletionCuts &&
            (base.cuts || config.resolved(LpTechnique.CUTS)) && config.resolved(LpTechnique.SCHEDULING_COMPLETION) &&
            !base.realResidual && !problem.intBounds.hasOpenSides
        val structApplicable =
            scan.lpEmittable || cutEligible || scan.pseudoBoolean || scan.circuit || scan.constArrayElement ||
                scan.table || scan.nValue || scan.mdd || makespanPlans > 0 || diffnPlans > 0 ||
                scan.arrayMinMax || scan.product ||
                (schedulingCutEligible && objective != null && hasSchedulingObjectivePair(problem, objective))
        val baseFits = cells <= baseCap
        val boundingPermitted = config.resolved(LpTechnique.BOUNDING)
        val lpActive = structApplicable && boundingPermitted

        val makespanLp = lpActive && makespanPlans > 0
        val diffnLp = lpActive && diffnPlans > 0

        // Each estimate honours its hull's own MAX_* cap exactly as the builder does. Skip root-box
        // materialization whenever the base relaxation already exceeds the optional hull budget.
        val candidates = if (!lpActive || !baseFits) {
            emptyList()
        } else {
            buildList {
                fun admit(e: HullEstimate?) = e?.let { if (hullAdmitted(config, it)) add(it) }
                // The root-box reading copies the whole table, so it is materialized once, on the first
                // family that needs it.
                var boxes: RootBoxes? = null
                suspend fun SequenceScope<Unit>.rootBoxes(): RootBoxes =
                    boxes ?: prepareRootBoxes(problem, tuning).also { boxes = it }
                if (scan.circuit) admit(circuitEstimate(problem, tuning.relaxation.hullCompactMaxColumns))
                if (scan.constArrayElement) {
                    for (estimate in elementEstimates(problem, rootBoxes())) admit(estimate)
                }
                if (scan.table) admit(hullEstimate(problem, rootBoxes(), LpTechnique.TABLE, HullFamily.TABLE))
                if (scan.nValue) admit(hullEstimate(problem, rootBoxes(), LpTechnique.NVALUE, HullFamily.NVALUE))
                if (scan.mdd) admit(hullEstimate(problem, rootBoxes(), LpTechnique.MDD, HullFamily.MDD))
                if (scan.gccCount) {
                    admit(hullEstimate(problem, rootBoxes(), LpTechnique.GCC_COUNT, HullFamily.GCC_COUNT))
                }
                if (scan.cumulative) admit(timeIndexedEstimate(problem, tuning.relaxation.maxTiHorizon,
                    tuning.relaxation.hullExpandedMaxColumns))
            }
        }
        val selection = acceptUnderBudget(rows, baseCols, candidates, baseCap)
        val acceptedHulls = selection.techniques

        val cuts = lpActive && config.resolved(LpTechnique.CUTS)
        val structuralCuts = cuts && (cutEligible || scan.pseudoBoolean)
        val energetic = scan.cumulative && config.resolved(LpTechnique.ENERGETIC)
        val plan = base.copy(
            sourcePreparation = sourcePreparation,
            bounding = base.bounding || lpActive,
            cuts = base.cuts || cuts,
            schedulingCompletionCuts = schedulingCutEligible,
            // The objective-bound reason reuses the exact basis certificate the bounding solve computes.
            learn = base.learn || lpActive,
            probe = base.probe || lpActive,
            circuit = base.circuit || (LpTechnique.CIRCUIT in acceptedHulls),
            element = base.element || (LpTechnique.ELEMENT in acceptedHulls),
            table = base.table || (LpTechnique.TABLE in acceptedHulls),
            nValue = base.nValue || (LpTechnique.NVALUE in acceptedHulls),
            mdd = base.mdd || (LpTechnique.MDD in acceptedHulls),
            gccCount = base.gccCount || (LpTechnique.GCC_COUNT in acceptedHulls),
            cumulative = base.cumulative || makespanLp,
            diffn = base.diffn || (diffnLp && config.resolved(LpTechnique.DIFFN)),
            cumulativeTimeIndexed = base.cumulativeTimeIndexed ||
                (LpTechnique.CUMULATIVE_TIME_INDEXED in acceptedHulls),
            cumulativeFlow = base.cumulativeFlow ||
                (scan.cumulative && config.resolved(LpTechnique.CUMULATIVE_FLOW)),
            linMaxTightFace = base.linMaxTightFace ||
                (lpActive && scan.arrayMinMax && config.resolved(LpTechnique.LINMAX_TIGHT)),
            productMcCormick = base.productMcCormick ||
                (lpActive && scan.product && config.resolved(LpTechnique.PRODUCT_MCCORMICK)),
            impliedBoundCuts = base.impliedBoundCuts ||
                (structuralCuts && problem.numBoolVars > 0 && config.resolved(LpTechnique.IMPLIED_BOUND)),
            flowCoverCuts = base.flowCoverCuts || (structuralCuts && config.resolved(LpTechnique.FLOW_COVER)),
            booleanRlt = base.booleanRlt || (structuralCuts && config.resolved(LpTechnique.BOOLEAN_RLT)),
            lagrangian = base.lagrangian || (scan.allDifferent && config.resolved(LpTechnique.LAGRANGIAN)),
            energeticReasoning = base.energeticReasoning || energetic,
            // An explicit caller enablement keeps the caller's cadence.
            energeticEvery = if (energetic && !base.energeticReasoning) {
                maxOf(base.energeticEvery.toLong(), 1L + (scan.energeticOps - 1L) / ENERGETIC_OPS_PER_CHECK)
                    .coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
            } else {
                base.energeticEvery
            },
        )
        observe?.invoke(LpAdmission(rows, baseCols, cells, structApplicable, boundingPermitted, base.bounding, plan,
            if (base.element) null else selection.elementIndexes.toSet()))
        return plan
    }

    // Size proxy, not an allocation: m rows times n structural columns plus m slacks and the rhs.
    private fun tableauCells(rows: Long, cols: Long): Long {
        if (rows <= 0L) return 0L
        val width = saturatedAdd(saturatedAdd(cols, rows), 1L)
        if (width <= 0L || rows > Long.MAX_VALUE / width) return Long.MAX_VALUE
        return rows * width
    }

    private suspend fun SequenceScope<Unit>.hasSchedulingObjectivePair(
        problem: Problem,
        objective: LinearObjective,
    ): Boolean {
        var visits = 0
        val coefficients = objective.intCoefficientValues
        for (factor in problem.factors) {
            if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
            if (factor !is Cumulative || factor.presents.isNotEmpty()) continue
            val bounds = problem.intBounds
            val capacity = if (factor.capacityVar < 0) factor.capacity
            else bounds.schedulingEndpoint(factor.capacityVar, upper = true) ?: continue
            if (capacity <= 0L) continue
            var first = -1
            for (index in factor.starts.indices) {
                if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
                val start = factor.starts[index]
                if (coefficients.getOrElse(start) { 0L } == 0L || !bounds.hasLower(start)) continue
                val duration = if (factor.durationVars.isEmpty()) factor.durations[index]
                else bounds.schedulingEndpoint(factor.durationVars[index]) ?: continue
                val demand = if (factor.resourceVars.isEmpty()) factor.resources[index]
                else bounds.schedulingEndpoint(factor.resourceVars[index]) ?: continue
                if (duration <= 0L || demand <= 0L || demand > capacity) continue
                if (first >= 0 && first != start) return true
                first = start
            }
        }
        return false
    }

    private class HullEstimate(
        val key: LpTechnique,
        val cols: Long,
        val rows: Long,
        val elementIndex: Int? = null,
    )

    private class HullSelection(val techniques: Set<LpTechnique>, val elementIndexes: Set<Int>)

    private fun hullAdmitted(config: LpConfig, h: HullEstimate): Boolean {
        config.overrides[h.key]?.let { return it }
        if (h.key.timing in config.emphasis.timings) return true
        return LpTiming.MEDIUM in config.emphasis.timings && h.cols + h.rows <= SMALL_HULL_DIM
    }

    // Smallest-first, so a stack of hulls sheds its largest members instead of pushing the per-node LP
    // past the budget.
    private fun acceptUnderBudget(
        baseRows: Long,
        baseCols: Long,
        candidates: List<HullEstimate>,
        maxCells: Long,
    ): HullSelection {
        var r = baseRows
        var c = baseCols
        val accepted = HashSet<LpTechnique>()
        val elementIndexes = LinkedHashSet<Int>()
        for (h in candidates.sortedWith(compareBy<HullEstimate> { it.cols + it.rows }.thenBy { it.elementIndex })) {
            val nextRows = saturatedAdd(r, h.rows)
            val nextCols = saturatedAdd(c, h.cols)
            if (tableauCells(nextRows, nextCols) <= maxCells) {
                r = nextRows
                c = nextCols
                accepted.add(h.key)
                h.elementIndex?.let(elementIndexes::add)
            }
        }
        return HullSelection(accepted, elementIndexes)
    }

    private suspend fun SequenceScope<Unit>.elementEstimates(problem: Problem, boxes: RootBoxes): List<HullEstimate> {
        var visits = 0
        val groups = LinkedHashMap<Int, MutableList<Element>>()
        for (factor in problem.factors) {
            if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
            if (factor is Element && !factor.isReal) groups.getOrPut(factor.idx) { ArrayList() }.add(factor)
        }
        val estimates = ArrayList<HullEstimate>()
        for ((index, factors) in groups) {
            val choices = ElementLpChoices()
            var cols = 0L
            var rows = 0L
            var complete = true
            for (factor in factors) {
                if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
                val estimate = prepareLpHull(factor, boxes, choices)
                if (estimate == null) {
                    complete = false
                    break
                }
                cols += estimate.cols
                rows += estimate.rows
            }
            if (complete) estimates.add(HullEstimate(LpTechnique.ELEMENT, cols, rows, index))
        }
        return estimates
    }

    // Mirrors `CpToLpRelaxation.buildArcModel`.
    private suspend fun SequenceScope<Unit>.circuitEstimate(problem: Problem, maxCircuitArcs: Int): HullEstimate? {
        var visits = 0
        var cols = 0L
        var rows = 0L
        var any = false
        for (f in problem.factors) {
            if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
            val circuitFactor = f as? Circuit ?: continue
            val succ = circuitFactor.succ
            val selfLoops = circuitFactor.subcircuit
            val n = succ.size
            if (n < 2) continue
            // The build declines an open-sided successor.
            if (!prepareStatesBothBounds(problem, succ)) continue
            val arcs = prepareCandidateArcCount(
                succ, selfLoops, maxCircuitArcs, problem::rootDomainOf,
            )
            if (arcs == 0 || arcs > maxCircuitArcs) continue
            any = true
            cols += arcs
            rows += 3L * n // out-degree + channel + in-degree rows (upper bound)
        }
        return if (any) HullEstimate(LpTechnique.CIRCUIT, cols, rows) else null
    }

    // Sums the per-factor estimate the build also uses, so gating cannot drift from the emitted rows.
    private suspend fun SequenceScope<Unit>.hullEstimate(
        problem: Problem,
        boxes: RootBoxes,
        technique: LpTechnique,
        family: HullFamily,
    ): HullEstimate? {
        var visits = 0
        var cols = 0L
        var rows = 0L
        var any = false
        for (f in problem.factors) {
            if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
            if (f.lpHullFamily() != family) continue
            val e = prepareLpHull(f, boxes) ?: continue
            cols += e.cols
            rows += e.rows
            any = true
        }
        return if (any) HullEstimate(technique, cols, rows) else null
    }

    // Mirrors `buildCumulativeTimeIndexed`, including its horizon and column caps.
    private suspend fun SequenceScope<Unit>.timeIndexedEstimate(
        problem: Problem,
        maxTiHorizon: Int,
        maxTiCols: Int,
    ): HullEstimate? {
        var visits = 0
        var cols = 0L
        var rows = 0L
        var any = false
        for (v in prepareSchedulingViews(problem)) {
            if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
            // The build declines a view with an open-sided start.
            if (!prepareStatesBothBounds(problem, v.starts)) continue
            val n = v.starts.size
            val sizing = TimeIndexedWindowAccumulator(maxTiHorizon, maxTiCols)
            var ok = true
            for (i in 0 until n) {
                if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
                val dom = problem.rootDomainOf(v.starts[i])
                if (!sizing.add(dom.min, dom.max, v.durations[i])) {
                    ok = false
                    break
                }
            }
            val window = if (ok) sizing.finish() else null
            if (window == null) continue
            any = true
            cols += window.cols
            rows += window.horizon + 2L * n // H resource rows + assignment + channel per task
        }
        return if (any) HullEstimate(LpTechnique.CUMULATIVE_TIME_INDEXED, cols, rows) else null
    }
}
