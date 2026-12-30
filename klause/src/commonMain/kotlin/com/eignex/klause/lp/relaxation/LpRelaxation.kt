package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.klause.lp.Contribution
import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.lp.cut.CircuitArcModel
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.CutAuxiliaryDefinition
import com.eignex.klause.lp.engine.FloatLpRecession
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpLayoutRemap
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.solveAndCertify
import com.eignex.klause.lp.hasCompleteLpCompletion
import com.eignex.klause.lp.rootDomainOf
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.DomainView
import com.eignex.klause.solver.validation.floatingOptimumAcceptance
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.unscaledOptimumAcceptance
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.util.CONSTRUCTION_BATCH_SIZE
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction

internal class LpAssemblyCancelled : RuntimeException()

// Maps each LP column back to its CP variable so reduced-cost fixing can turn a column reduction into a
// domain reduction. The LP objective omits objectiveConstant; add it before comparing against an incumbent.
internal class LpRelaxation(
    val model: LpModel,
    val colVarId: IntArray,
    val colIsBool: BooleanArray,
    val objectiveConstant: Long,
    // Variable id → LP column, -1 if none.
    val intColOf: IntArray,
    val boolColOf: IntArray,
    val circuitArcs: List<CircuitArcModel> = emptyList(),
    // The layout stays fixed across nodes and column bounds follow a trail: no row's coefficients depend on
    // live domains and every column derives from the session (through a CP domain or a colReq presence rule)
    // or is a continuous column whose root bounds remain fixed.
    val persistentEligible: Boolean = false,
    // Flat (intVar, value) membership pairs: an auxiliary column reaches colPresentUpper only while every
    // named value stays live. Null for CP-var columns and for aux columns without a rule, which make the
    // relaxation persistent-ineligible.
    val colReq: Array<LongArray?> = arrayOfNulls(model.n),
    val colPresentUpper: LongArray = LongArray(model.n),
    /** Factors that emitted a [Contribution.HULL] row, in factor order: the root pruner's candidates. */
    val hullFactorIds: IntArray = emptyIntArray(),
    // Real variable id per column, -1 for integer, Boolean and auxiliary columns.
    val colRealId: IntArray = IntArray(model.n) { -1 },
    // -1 for the negative part of a split lower-unbounded real x = x⁺ − x⁻, which keeps huge lower shifts
    // out of the rhs doubles.
    val colRealSign: IntArray = IntArray(model.n) { 1 },
    // Pure-real models only. Each reified real atom emits its row and its complement with true rhs, so the
    // structure never changes across nodes and a persistent simplex keeps its factorization; a node only
    // marks which rows it enforces.
    val gatedRows: IntArray = emptyIntArray(),
    val gatedAux: IntArray = emptyIntArray(),
    // true activates the atom row, false its complement.
    val gatedWhenTrue: BooleanArray = BooleanArray(0),
    val sourceMap: CutSourceMap? = null,
    val colPresence: List<CutAuxiliaryDefinition?> = List(model.n) { null },
    // -1 for a cut or a row spanning several factors.
    val rowFactorIds: IntArray = emptyIntArray(),
    val realUpperRows: Map<Int, Int> = emptyMap(),
    val preparationTemplates: LpPreparationTemplates? = null,
)

// Walks whichever of the node range and the domain is smaller: over the node range a sparse routing graph
// costs O(n²), and a successor declared far wider than the graph cannot be enumerated past 2³¹ values.
internal inline fun eachCandidateArcHead(
    dom: IntDomain,
    i: Int,
    n: Int,
    selfLoops: Boolean,
    afterVisit: () -> Unit = {},
    action: (Int) -> Unit,
) {
    if (dom.valueCount <= n) {
        dom.values.forEachValue { j ->
            if ((selfLoops || j != i.toLong()) && j >= 0 && j < n) action(j.toInt())
            afterVisit()
        }
    } else {
        for (j in 0 until n) {
            if ((selfLoops || j != i) && dom.contains(j.toLong())) action(j)
            afterVisit()
        }
    }
}

// Counts no further than cap: above it the arc model is declined, so a dense graph must not pay for a total.
internal fun candidateArcCount(succ: IntArray, selfLoops: Boolean, cap: Int, domainOf: (Int) -> IntDomain): Int {
    var arcs = 0
    for (i in succ.indices) {
        eachCandidateArcHead(domainOf(succ[i]), i, succ.size, selfLoops) { arcs++ }
        if (arcs > cap) return arcs
    }
    return arcs
}

internal suspend fun SequenceScope<Unit>.prepareCandidateArcCount(
    succ: IntArray,
    selfLoops: Boolean,
    cap: Int,
    domainOf: (Int) -> IntDomain,
): Int {
    var arcs = 0
    var visits = 0
    for (i in succ.indices) {
        eachCandidateArcHead(domainOf(succ[i]), i, succ.size, selfLoops, afterVisit = {
            if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
        }) { arcs++ }
        if (arcs > cap) return arcs
        if (++visits % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
    }
    return arcs
}

// The persistent simplex treats an unenforced row's slack as free, so the row never constrains.
internal fun LpRelaxation.gatedEnforcement(session: DomainView, out: BooleanArray) {
    out.fill(true)
    for (k in gatedRows.indices) {
        if (session.boolValue(gatedAux[k]) != gatedWhenTrue[k]) out[gatedRows[k]] = false
    }
}

// The model under the integer and Boolean terms of `objective`; every other column costs nothing.
internal inline fun LpRelaxation.modelUnder(objective: LinearObjective, beforeColumn: () -> Unit = {}): LpModel {
    val costs = LongArray(model.n) { column ->
        beforeColumn()
        val variable = colVarId[column]
        when {
            variable < 0 || colRealId[column] >= 0 -> 0L
            colIsBool[column] ->
                if (boolColOf[variable] == column) objective.boolWeightValues.getOrElse(variable) { 0L } else 0L
            intColOf[variable] == column -> objective.intCoefficientValues.getOrElse(variable) { 0L }
            else -> 0L
        }
    }
    return model.withRowObjective(IntArray(model.n) { it }, costs)
}

internal fun LpRelaxation.withModel(
    reboundModel: LpModel,
    sources: CutSourceMap? = sourceMap?.withBounds(reboundModel),
    remap: LpLayoutRemap? = null,
    objectiveConstant: Long = this.objectiveConstant,
    preparationTemplates: LpPreparationTemplates? = null,
): LpRelaxation = rebound(reboundModel, sources, listOfNotNull(remap), objectiveConstant, preparationTemplates)

internal fun LpRelaxation.withCompactedModel(
    reboundModel: LpModel,
    remaps: List<LpLayoutRemap>,
    sources: CutSourceMap? = sourceMap?.withBounds(reboundModel),
): LpRelaxation = rebound(reboundModel, sources, remaps, objectiveConstant, preparationTemplates = null)

private fun LpRelaxation.rebound(
    reboundModel: LpModel,
    sources: CutSourceMap?,
    remaps: List<LpLayoutRemap>,
    objectiveConstant: Long,
    preparationTemplates: LpPreparationTemplates?,
): LpRelaxation {
    var curGatedRows = gatedRows
    var curGatedAux = gatedAux
    var curGatedWhenTrue = gatedWhenTrue
    var rowCount = model.m
    var curRowFactorIds = rowFactorIds
    var curRealUpperRows = realUpperRows
    for (remap in remaps) {
        require(remap.retainedColumns.size == model.n) { "column removal requires source metadata" }
        val gates = curGatedRows.indices.filter { index -> remap.row(curGatedRows[index]) >= 0 }
        curGatedRows = gates.map { remap.row(curGatedRows[it]) }.toIntArray()
        curGatedAux = gates.map { curGatedAux[it] }.toIntArray()
        curGatedWhenTrue = BooleanArray(gates.size) { curGatedWhenTrue[gates[it]] }
        rowCount = remap.retainedRows.size
        curRowFactorIds = IntArray(rowCount) { index ->
            curRowFactorIds.getOrElse(remap.retainedRows[index]) { -1 }
        }
        curRealUpperRows = curRealUpperRows.mapNotNull { (row, variable) ->
            remap.row(row).takeIf { it >= 0 }?.let { it to variable }
        }.toMap()
    }
    require(reboundModel.m >= rowCount) { "row removal requires a metadata remap" }
    val finalRowFactorIds = if (reboundModel.m == rowCount) {
        curRowFactorIds
    } else {
        IntArray(reboundModel.m) { curRowFactorIds.getOrElse(it) { -1 } }
    }
    return LpRelaxation(
        model = reboundModel,
        colVarId = colVarId,
        colIsBool = colIsBool,
        objectiveConstant = objectiveConstant,
        intColOf = intColOf,
        boolColOf = boolColOf,
        circuitArcs = circuitArcs,
        persistentEligible = persistentEligible,
        colReq = colReq,
        colPresentUpper = colPresentUpper,
        colPresence = colPresence,
        hullFactorIds = hullFactorIds,
        colRealId = colRealId,
        colRealSign = colRealSign,
        gatedRows = curGatedRows,
        gatedAux = curGatedAux,
        gatedWhenTrue = curGatedWhenTrue,
        sourceMap = sources,
        rowFactorIds = finalRowFactorIds,
        realUpperRows = curRealUpperRows,
        preparationTemplates = preparationTemplates,
    )
}

internal interface RelaxationDomains {
    fun intDomain(varId: Int): IntDomain

    fun boolValue(varId: Int): Boolean?

    // Whether an invented side becomes an open LP column rather than the finite clamp. Only the root view
    // may: in a live search state the bound may be a branch decision indistinguishable from the clamp.
    val honorsOpenSides: Boolean get() = false

    // Optional finite pin for a real column, overriding its static problem bounds on a retained relaxation.
    fun pinnedRealValue(realId: Int): Double = Double.NaN
}

// Reads endpoints only, so it never triggers the O(domain span) bake fixpoint a session runs on construction.
internal class RootDomains(private val problem: Problem) : RelaxationDomains {
    override fun intDomain(varId: Int): IntDomain = problem.rootDomainOf(varId)
    override fun boolValue(varId: Int): Boolean? = null
    override val honorsOpenSides: Boolean get() = true
}

internal class SessionDomains(private val session: DomainView) : RelaxationDomains {
    override fun intDomain(varId: Int): IntDomain = session.intDomain(varId)
    override fun boolValue(varId: Int): Boolean? = session.boolValue(varId)
}

private class SampleDomains(private val sample: Sample) : RelaxationDomains {
    override fun intDomain(varId: Int): IntDomain = sample.intValue(varId).let { IntDomain(it, it) }
    override fun boolValue(varId: Int): Boolean = sample.boolValue(varId)
}

internal interface LeafLinearEncoding {
    fun verify(point: Sample, cancellation: ExecutionControl): Boolean
}

internal fun interface LeafLinearEncodingProvider {
    fun resolve(sample: Sample, cancellation: ExecutionControl): LeafLinearEncoding?
}

internal class DirectLeafLinearEncoding(private val problem: Problem) : LeafLinearEncoding {
    override fun verify(point: Sample, cancellation: ExecutionControl): Boolean =
        !cancellation() && verifyRealCoordinates(problem, point, cancellation) is Verification.Accepted
}

internal fun Problem.hasDirectLinearLeafSupport(): Boolean = factors.all { factor ->
    factor.variables.reals.isEmpty() || when (factor) {
        is Linear -> factor.hasFiniteRealLinearForm()
        is Product -> factor.kind == Product.Kind.MIXED || factor.hasCompleteLpCompletion()
        is Power -> factor.base is Power.Coordinate.Real && factor.exponent <= 1
        else -> false
    }
}

private fun Linear.hasFiniteRealLinearForm(): Boolean {
    if (isImplied) return true
    val form = linearForm
    return (form is LinearForm.Conjunction || form is LinearForm.Disjunction) && form.rows.all { row ->
        when (val constants = row.constants) {
            is IntegralConstants -> true
            is RealConstants -> constants.bound.isFinite() &&
                (0 until constants.intCoefficients.sourceSize).all {
                    constants.intCoefficients.sourceAt(it).isFinite()
                } && (0 until constants.realCoefficients.sourceSize).all {
                    constants.realCoefficients.sourceAt(it).isFinite()
                }
        }
    }
}

// Residual real-LP test at a full-assignment leaf: discrete rows already hold at the fixed values, so only
// real rows bind. FEASIBLE and ATTAINED_OPTIMUM are exact completions; TOLERANCE_OPTIMUM is a float optimum
// toleranceCheck accepted; UNBOUNDED adds a ray provesUnbounded checked, else the completion stays FEASIBLE, or a
// numerical ray the factors recede along within tolerance, with float reals only;
// INFEASIBLE is an exact conflict or a permitted numerical ray; INDETERMINATE degrades the leaf to unknown.
internal fun leafRealFeasibility(
    problem: Problem,
    objective: LinearObjective?,
    sample: Sample,
    cancellation: ExecutionControl = ExecutionControl.Never,
    sink: LpStatsSink? = null,
    context: LpSolveContext = LpSolveContext.Production,
    pricing: LpPricingOptions = LpPricingOptions(),
    toleranceCheck: ((Sample) -> Boolean)? = null,
    sourceEncoding: LeafLinearEncoding? = null,
): LeafRealResult {
    problem.emptyRealDomainLeaf()?.let { return it }
    val encoded = sourceEncoding
        ?: DirectLeafLinearEncoding(problem).takeIf { problem.hasDirectLinearLeafSupport() }
        ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    val relaxation = CpToLpRelaxation(problem, objective, projections = null).build(SampleDomains(sample))
    // A single leaf LP on a continuous-heavy model can outlast the budget, so the solve honors cancellation;
    // a solve cut short returns INDETERMINATE, never an unsound verdict.
    return relaxation.solveLeaf(
        problem, objective, sample, encoded, cancellation, toleranceCheck, context, sink,
        solve = { floatAccept ->
            solveAndCertify(
                relaxation.model,
                cancellation = cancellation,
                observer = sink?.certificationObserver(LpRoute.STANDALONE),
                context = context,
                pricing = pricing,
                floatAccept = floatAccept,
                floatOffset = relaxation.objectiveConstant.toDouble(),
                claim = if (objective == null) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM,
                acceptFloatInfeasibility = toleranceCheck.permitsToleranceOptimum(),
            )
        },
        retryInfeasible = { fallbackFactors ->
            toleranceCheck.openLeafToleranceSolve(
                { sample }, cancellation, context, pricing, sink, fallbackFactors = fallbackFactors,
            )?.let { return it.complete() }
        },
        polish = { retryRefusedFloatLeaf(relaxation, problem, sample, it, cancellation, context, pricing, sink) },
    ).also { it.observeConsumption(sink) }
}

// Reads one leaf solve under the source acceptance. [retryInfeasible] leaves the caller when the source tolerance
// decides a refutation, and [polish] re-solves for a point the given acceptance takes.
@Suppress("LongParameterList")
internal inline fun LpRelaxation.solveLeaf(
    problem: Problem,
    objective: LinearObjective?,
    sample: Sample,
    encoded: LeafLinearEncoding,
    cancellation: ExecutionControl,
    noinline toleranceCheck: ((Sample) -> Boolean)?,
    context: LpSolveContext,
    sink: LpStatsSink?,
    realPins: DoubleArray? = null,
    solve: (((FloatLpResult) -> Boolean)?) -> CertifiedLpResult,
    retryInfeasible: (IntArray) -> Unit,
    polish: (FloatLeafRetry) -> LeafRealResult?,
): LeafRealResult {
    val accept = toleranceCheck.floatingOptimumAcceptance()
    val unscaled = toleranceCheck.unscaledOptimumAcceptance()
    var refused = false
    val certified = solve(
        accept?.let { check ->
            { result ->
                check(sample.copy(reals = floatReals(result.primal, problem, realPins))).also {
                    if (!it) refused = true
                }
            }
        },
    )
    if (certified.verdict == LpVerdict.INFEASIBLE) retryInfeasible(factorsOf(certified))
    val target = retryTargetForFloatLeaf(
        certified, this, problem, sample, accept, unscaled, refused, context.numericalDeductions, realPins,
    )
    val polished = if (target != null && !cancellation()) polish(target) else null
    return (polished ?: leafResult(certified, problem, objective, sample, sink, realPins))
        .checkedEncoding(encoded, sample, cancellation)
}

internal fun LpRelaxation.leafResult(
    certified: CertifiedLpResult,
    problem: Problem,
    objective: LinearObjective?,
    sample: Sample,
    sink: LpStatsSink?,
    realPins: DoubleArray? = null,
): LeafRealResult {
    certified.float?.let { sink?.observeComponentSplit(it.blocks) }
    problem.emptyRealDomainLeaf()?.let { return it }
    if (problem.factors.any { it is Product && it.isReal && !it.hasCompleteLpCompletion() } &&
        certified.verdict != LpVerdict.INFEASIBLE) {
        return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    }
    certified.floatOptimum?.let { float ->
        return LeafRealResult(LpVerdict.TOLERANCE_OPTIMUM, floatReals(float.primal, problem, realPins))
    }
    certified.floatUnboundedness?.let { return toleranceUnboundedLeaf(it, problem, objective, sample, realPins) }
    if (certified.verdict == LpVerdict.INFEASIBLE) {
        return LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray(), refutingFactors = factorsOf(certified),
            refutesWithinTolerance = certified.refutesWithinTolerance)
    }
    val exact = exactLeafResult(certified, problem, objective, sample, realPins)
    return if (exact.verdict in setOf(LpVerdict.INDETERMINATE, LpVerdict.CERTIFIED_BOUND)) {
        LeafRealResult(exact.verdict, exact.reals, exact.exactReals,
            uncertifiedReals = certified.float?.let { floatReals(it.primal, problem, realPins) })
    } else exact
}

internal fun LpRelaxation.factorsOf(certified: CertifiedLpResult): IntArray {
    val rows = certified.infeasibleRows
        ?: (certified.farkasRay ?: certified.floatInfeasibility)
            ?.let { ray -> ray.indices.filter { ray[it] != 0L }.toIntArray() }
        ?: return emptyIntArray()
    val factors = IntArrayList()
    val seen = IntHashSet()
    for (row in rows) {
        val factor = rowFactorIds.getOrElse(row) { -1 }
        if (factor >= 0 && seen.add(factor)) factors.add(factor)
    }
    return factors.toIntArray()
}

// An UNBOUNDED certificate keeps its ray only when provesUnbounded accepts it, else stands as FEASIBLE.
internal fun LpRelaxation.exactLeafResult(
    certified: CertifiedLpResult,
    problem: Problem,
    objective: LinearObjective?,
    sample: Sample,
    realPins: DoubleArray? = null,
): LeafRealResult {
    if (problem.factors.any { it is Product && it.isReal && it.finiteChoices?.hasGuards != true }) {
        return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    }
    val unboundedness = certified.unboundedness
    val primal = unboundedness?.witness?.primal ?: certified.exactPrimal
        ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    val exactReals = exactReals(primal, problem, realPins)
    val reals = DoubleArray(exactReals.size) { exactReals[it].toDouble() }
    if (unboundedness == null) return LeafRealResult(certified.verdict, reals, exactReals)
    val direction = realDirection(unboundedness.direction, problem)
    val point = sample.copy(reals = reals, exactReals = exactReals)
    return if (objective != null && direction != null && problem.provesUnbounded(objective, point, direction)) {
        LeafRealResult(LpVerdict.UNBOUNDED, reals, exactReals, direction)
    } else {
        LeafRealResult(LpVerdict.FEASIBLE, reals, exactReals)
    }
}

// A numerical unboundedness keeps its float ray only when the factors themselves recede along it from its iterate
// within the source tolerance; otherwise the iterate is a private proposal for an original-source check.
internal fun LpRelaxation.toleranceUnboundedLeaf(
    recession: FloatLpRecession,
    problem: Problem,
    objective: LinearObjective?,
    sample: Sample,
    realPins: DoubleArray? = null,
): LeafRealResult {
    if (problem.factors.any { it is Product && it.isReal }) {
        return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    }
    val reals = floatReals(recession.point.primal, problem, realPins)
    val undecided = LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray(), uncertifiedReals = reals)
    val policy = problem.semantics.effective.feasibilityTolerance ?: return undecided
    val direction = recession.direction.map { BigFraction.ofDouble(it) ?: return undecided }
        .let { realDirection(it, problem) } ?: return undecided
    val point = sample.copy(reals = reals, exactReals = null)
    return if (objective != null && problem.provesUnboundedWithinTolerance(objective, point, direction, policy)) {
        LeafRealResult(LpVerdict.UNBOUNDED, reals, direction = direction)
    } else undecided
}

// Null when the direction moves a discrete column.
private fun LpRelaxation.realDirection(direction: List<BigFraction>, problem: Problem): List<BigFraction>? {
    val ray = MutableList(problem.numRealVars) { BigFraction.ZERO }
    for (col in direction.indices) {
        val r = colRealId.getOrElse(col) { -1 }
        when {
            r >= 0 -> ray[r] += BigFraction.ofLong(colRealSign[col].toLong()) * direction[col]
            col < colVarId.size && colVarId[col] >= 0 && !direction[col].isZero -> return null
        }
    }
    return ray
}

// A variable no column carries is in no emitted row and has no objective weight, so it takes restingReal.
internal fun LpRelaxation.floatReals(
    primal: DoubleArray,
    problem: Problem,
    realPins: DoubleArray? = null,
): DoubleArray {
    val reals = DoubleArray(problem.numRealVars)
    val carried = BooleanArray(problem.numRealVars)
    for (col in colRealId.indices) {
        val r = colRealId[col]
        if (r >= 0 && col < primal.size) {
            reals[r] += colRealSign[col] * primal[col]
            carried[r] = true
        }
    }
    for (r in reals.indices) {
        if (!carried[r]) reals[r] = restingReal(problem, r, realPins?.getOrElse(r) { Double.NaN } ?: Double.NaN)
    }
    return reals
}

internal fun LpRelaxation.exactReals(
    primal: List<BigFraction>,
    problem: Problem,
    realPins: DoubleArray? = null,
): MutableList<BigFraction> {
    val reals = MutableList(problem.numRealVars) { BigFraction.ZERO }
    val carried = BooleanArray(problem.numRealVars)
    for (col in colRealId.indices) {
        val r = colRealId[col]
        if (r >= 0 && col < primal.size) {
            reals[r] += BigFraction.ofLong(colRealSign[col].toLong()) * primal[col]
            carried[r] = true
        }
    }
    for (r in reals.indices) {
        if (!carried[r]) {
            val resting = restingReal(problem, r, realPins?.getOrElse(r) { Double.NaN } ?: Double.NaN)
            reals[r] = checkNotNull(BigFraction.ofDouble(resting))
        }
    }
    return reals
}

// Any point within the bounds completes a leaf for an omitted variable; zero alone may lie outside them.
private fun restingReal(problem: Problem, r: Int, pinned: Double = Double.NaN): Double =
    (if (pinned.isFinite()) pinned else 0.0).coerceIn(problem.realLower[r], problem.realUpper[r])

internal class LeafRealResult(
    val verdict: LpVerdict,
    val reals: DoubleArray,
    val exactReals: List<BigFraction>? = null,
    val direction: List<BigFraction>? = null,
    // Factors whose rows an infeasibility proof combines.
    val refutingFactors: IntArray = emptyIntArray(),
    // A private numerical proposal; only an original-source point check may give it witness authority.
    val uncertifiedReals: DoubleArray? = null,
    // The value of the real part of the objective that the leaf approaches but does not attain, when its search
    // proved that; no point of the leaf reaches it.
    val unattainedInfimum: BigFraction? = null,
    // Whether an infeasibility refutation is the engine's numerical one, so no point within the source tolerance
    // completes the leaf either.
    val refutesWithinTolerance: Boolean = false,
    // Whether the reals are a float point that tolerance semantics accept rather than an exact completion.
    val toleranceCompletion: Boolean =
        verdict == LpVerdict.TOLERANCE_OPTIMUM || (verdict == LpVerdict.UNBOUNDED && exactReals == null),
)

internal fun Problem.emptyRealDomainLeaf(): LeafRealResult? = if (hasEmptyRealDomain()) {
    LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray(), refutesWithinTolerance = true)
} else null

internal fun LeafRealResult.checkedEncoding(
    encoded: LeafLinearEncoding,
    sample: Sample,
    cancellation: ExecutionControl,
): LeafRealResult {
    if (exactReals == null || verdict == LpVerdict.INFEASIBLE) return this
    val point = sample.copy(reals = reals, exactReals = exactReals)
    return if (encoded.verify(point, cancellation)) this
    else LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray(), uncertifiedReals = reals)
}

internal fun LeafRealResult.observeConsumption(sink: LpStatsSink?) {
    val claim = when (verdict) {
        LpVerdict.INFEASIBLE -> LpClaim.CONTRADICTION
        LpVerdict.FEASIBLE, LpVerdict.UNBOUNDED -> LpClaim.FEASIBLE_COMPLETION
        LpVerdict.ATTAINED_OPTIMUM -> LpClaim.ATTAINED_OPTIMUM
        else -> null
    }
    claim?.consumed(sink?.certificationObserver(LpRoute.STANDALONE))
}
