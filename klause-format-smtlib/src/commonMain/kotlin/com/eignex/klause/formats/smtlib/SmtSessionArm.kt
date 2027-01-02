package com.eignex.klause.formats.smtlib

import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchAdvance
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.source.AttachedSourceFormula
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceColumns
import com.eignex.klause.solver.source.SourceMinimization
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.solver.source.SourcePool
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermModel
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.ExecutionControl

// Decides a script in an incremental session of its own instead of through the lowered problem. The two share the
// declared names: a session model fixes the columns of the constants and the results of the functions at them. Those
// the lowering introduced otherwise are left to the completion.
internal class SmtSessionArm(
    private val script: SmtSessionScript,
    private val columns: SmtSessionColumns,
    private val objective: SmtScriptObjective? = null,
    // A session that is ahead on the whole script. The first worker of this arm goes on with it.
    private val opened: SmtLiveSession? = null,
    override val continuedShare: Boolean = true,
) : SourceSolveArm {
    override val label: String get() = "smt/session"
    override val advance: SearchAdvance? get() = opened?.opening

    // The terms and clauses of a session on the whole script do not divide, so each block starts its own.
    override fun restrictedTo(blocks: List<SourceColumns>, stop: ExecutionControl): List<SourceSolveArm?> {
        if (opened?.claim() == true) opened.close()
        val restricted = columns.restrictedTo(blocks)
        return script.dividedInto(restricted, stop).mapIndexed { block, commands ->
            commands?.let { SmtSessionArm({ commands }, restricted[block], continuedShare = continuedShare) }
        }
    }

    override fun open(params: TheoryParams, completion: SourcePointCompletion): ResumableSolve =
        SmtSessionSearch(this, session(params), params, completion)

    override fun asksFor(affine: LinearObjective?, quadratic: QuadraticObjectiveSpec?, maximize: Boolean): Boolean =
        objective != null && objective == SmtScriptObjective(affine, quadratic, maximize)

    override fun minimize(
        params: TheoryParams,
        completion: SourcePointCompletion,
        pool: SourcePool,
    ): SourceMinimization = SmtSessionMinimization(this, session(params), params, completion, pool)

    private fun session(params: TheoryParams): SmtLiveSession =
        opened?.takeIf { it.claim() } ?: SmtLiveSession(script, params.nodeBudget)

    fun pointOf(backend: SmtLibIncrementalBackend, model: SmtTermModel): SourcePoint {
        val numbers = SmtNumericPoint(
            backend.valuesOf(columns.ints, SmtTermSort.Int, model::intValue),
            backend.valuesOf(columns.reals, SmtTermSort.Real, model::realValue),
        )
        numbers.addResults(columns.applications) { backend.functionResults(it, model) }
        return SourcePoint(
            backend.valuesOf(columns.bools, SmtTermSort.Bool, model::boolValue) + backend.bitsOf(model),
            numbers.ints, numbers.reals,
        )
    }

    private inline fun <T> SmtLibIncrementalBackend.valuesOf(
        columns: Map<String, Int>,
        sort: SmtTermSort,
        value: (SmtTerm) -> T,
    ): HashMap<Int, T> {
        val values = HashMap<Int, T>(columns.size)
        forEachValue(columns, sort, value) { column, found -> values[column] = found }
        return values
    }

    private fun SmtLibIncrementalBackend.bitsOf(model: SmtTermModel): Map<Int, Boolean> {
        val values = HashMap<Int, Boolean>()
        for ((name, bits) in columns.words) {
            val term = constantTerm(name) ?: continue
            if (term.sort != SmtTermSort.BitVector(bits.size)) continue
            val digits = model.bitVectorValue(term)
            for ((bit, column) in bits.withIndex()) {
                if (column >= 0) values[column] = digits[digits.lastIndex - bit] == '1'
            }
        }
        return values
    }
}

// Visits the values of the constants of [sort] among [columns], by column.
internal inline fun <T> SmtLibIncrementalBackend.forEachValue(
    columns: Map<String, Int>,
    sort: SmtTermSort,
    value: (SmtTerm) -> T,
    action: (Int, T) -> Unit,
) {
    for ((name, column) in columns) {
        val term = constantTerm(name) ?: continue
        if (term.sort == sort) action(column, value(term))
    }
}

// Seats a session on [commands] as a worker, or goes on with [opened] if it paused on them. A session reads every
// declaration with the meaning of the format, so it could call an objective unbounded that a caller has bounded.
internal fun SmtLibProblem.withSessionArm(commands: List<SExpr>, opened: SmtLiveSession?): SmtLibProblem {
    val hosted = source.hostsSolveArms && !semantics.hasOverrides
    if (!hosted || opened?.isResumable == false) {
        opened?.close()
        return this
    }
    val columns = SmtSessionColumns(
        boolVarNames, intVarNames, realVarNames, { wordColumns() }, { applicationColumns() },
    )
    val objective = objective?.toLinearObjective()
    val asked = if (objective == null && quadraticObjective == null) null
    else SmtScriptObjective(objective, quadraticObjective, sense == ObjectiveSense.MAXIMIZE)
    val arm = SmtSessionArm(smtSessionScript(commands), columns, asked, opened, continuedShare = !hasIntegerProducts)
    return copy(source = source.withSolveArms(listOf(arm)))
}

// Products of integer variables belong to the exact integer engine, so the session yields the lane once opened.
private val SmtLibProblem.hasIntegerProducts: Boolean
    get() = source.formula is AttachedSourceFormula.IntegerPolynomial ||
        source.factorProblem?.factors?.any { it is Product && it.kind == Product.Kind.INTEGER } == true ||
        quadraticObjective?.terms?.any {
            it.first is QuadraticVariable.Int && it.second is QuadraticVariable.Int
        } == true

// The objective of a script in the columns of its lowered problem. Both give an assignment the same value.
internal data class SmtScriptObjective(
    val affine: LinearObjective?,
    val quadratic: QuadraticObjectiveSpec?,
    val maximize: Boolean,
)

// Whether a portfolio decides this source, which takes a factor problem or an exact polynomial formula.
private val SourceAttachment.hostsSolveArms: Boolean
    get() = factorProblem != null || formula is AttachedSourceFormula.Polynomial ||
        formula is AttachedSourceFormula.IntegerPolynomial

// Reads the recipes that render a finished assignment, so an arm names the bits a printed model shows.
private fun SmtLibProblem.wordColumns(): Map<String, IntArray> {
    val words = HashMap<String, IntArray>()
    for (binding in sourceBindings) {
        val bits = (binding.reconstruction as? SmtReconstruction.Bits)?.names ?: continue
        words[binding.declaration.name] = IntArray(bits.size) { encodingBoolVarNames[bits[it]] ?: -1 }
    }
    return words
}
