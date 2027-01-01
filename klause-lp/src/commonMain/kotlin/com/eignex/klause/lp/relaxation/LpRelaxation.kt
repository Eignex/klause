package com.eignex.klause.lp.relaxation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.klause.lp.Contribution
import com.eignex.klause.lp.cut.CircuitArcModel
import com.eignex.klause.lp.engine.CutAuxiliaryDefinition
import com.eignex.klause.lp.engine.LpLayoutRemap
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.hasCompleteLpCompletion
import com.eignex.klause.lp.rootDomainOf
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.DomainView
import com.eignex.klause.util.work.CONSTRUCTION_BATCH_SIZE
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
class LpAssemblyCancelled : RuntimeException()

// Maps each LP column back to its CP variable so reduced-cost fixing can turn a column reduction into a
// domain reduction. The LP objective omits objectiveConstant; add it before comparing against an incumbent.
@InternalKlauseApi
class LpRelaxation(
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
@InternalKlauseApi
inline fun eachCandidateArcHead(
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
@InternalKlauseApi
fun candidateArcCount(succ: IntArray, selfLoops: Boolean, cap: Int, domainOf: (Int) -> IntDomain): Int {
    var arcs = 0
    for (i in succ.indices) {
        eachCandidateArcHead(domainOf(succ[i]), i, succ.size, selfLoops) { arcs++ }
        if (arcs > cap) return arcs
    }
    return arcs
}

@InternalKlauseApi
suspend fun SequenceScope<Unit>.prepareCandidateArcCount(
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
@InternalKlauseApi
fun LpRelaxation.gatedEnforcement(session: DomainView, out: BooleanArray) {
    out.fill(true)
    for (k in gatedRows.indices) {
        if (session.boolValue(gatedAux[k]) != gatedWhenTrue[k]) out[gatedRows[k]] = false
    }
}

// The model under the integer and Boolean terms of `objective`; every other column costs nothing.
@InternalKlauseApi
inline fun LpRelaxation.modelUnder(objective: LinearObjective, beforeColumn: () -> Unit = {}): LpModel {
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

@InternalKlauseApi
fun LpRelaxation.withModel(
    reboundModel: LpModel,
    sources: CutSourceMap? = sourceMap?.withBounds(reboundModel),
    remap: LpLayoutRemap? = null,
    objectiveConstant: Long = this.objectiveConstant,
    preparationTemplates: LpPreparationTemplates? = null,
): LpRelaxation = rebound(reboundModel, sources, listOfNotNull(remap), objectiveConstant, preparationTemplates)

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

@InternalKlauseApi
interface RelaxationDomains {
    fun intDomain(varId: Int): IntDomain

    fun boolValue(varId: Int): Boolean?

    // Whether an invented side becomes an open LP column rather than the finite clamp. Only the root view
    // may: in a live search state the bound may be a branch decision indistinguishable from the clamp.
    val honorsOpenSides: Boolean get() = false

    // Optional finite pin for a real column, overriding its static problem bounds on a retained relaxation.
    fun pinnedRealValue(realId: Int): Double = Double.NaN
}

// Reads endpoints only, so it never triggers the O(domain span) bake fixpoint a session runs on construction.
@InternalKlauseApi
class RootDomains(private val problem: Problem) : RelaxationDomains {
    override fun intDomain(varId: Int): IntDomain = problem.rootDomainOf(varId)
    override fun boolValue(varId: Int): Boolean? = null
    override val honorsOpenSides: Boolean get() = true
}

@InternalKlauseApi
class SessionDomains(private val session: DomainView) : RelaxationDomains {
    override fun intDomain(varId: Int): IntDomain = session.intDomain(varId)
    override fun boolValue(varId: Int): Boolean? = session.boolValue(varId)
}

@InternalKlauseApi
class SampleDomains(private val sample: Sample) : RelaxationDomains {
    override fun intDomain(varId: Int): IntDomain = sample.intValue(varId).let { IntDomain(it, it) }
    override fun boolValue(varId: Int): Boolean = sample.boolValue(varId)
}

@InternalKlauseApi
fun Problem.hasDirectLinearLeafSupport(): Boolean = factors.all { factor ->
    factor.variables.reals.isEmpty() || when (factor) {
        is Linear -> factor.hasFiniteRealLinearForm()
        is Product -> factor.kind == Product.Kind.MIXED || factor.hasCompleteLpCompletion()
        is Power -> factor.base is Power.Coordinate.Real && factor.exponent <= 1
        else -> false
    }
}

private fun Linear.hasFiniteRealLinearForm(): Boolean {
    if (isImplied) return true
    val form = linearForm ?: return false
    return form.rows.all { row ->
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

// A variable no column carries is in no emitted row and has no objective weight, so it takes restingReal.
@InternalKlauseApi
fun LpRelaxation.floatReals(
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

@InternalKlauseApi
fun LpRelaxation.exactReals(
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
