package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.ProblemRecorder
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.lowering.postContradiction
import com.eignex.klause.theory.smt.SmtLinearForm
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.toDoubleExactOrNull
import com.eignex.util.numbers.BigFraction

// No source symbol starts with this.
private const val BIT_PREFIX = "@klause.bit."

private val OBJECTIVE_COMMANDS = setOf("minimize", "maximize")

// The problem of a script that holds words: what an incremental session states for it, with every word operation taken
// down to its bits and every comparison of numbers to a linear row. Null when the script holds no words, or something
// that no factor of a problem stands for:
//  - a real function, whose domain is a condition on the source term;
//  - a division by a term that may be zero, whose value there is a function of the dividend;
//  - an objective with a coefficient past the exact range of a linear objective;
//  - whatever else the session does not hold.
internal fun exportSmtBitVectors(
    ground: SmtReduction,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
): SmtLibProblem? {
    if (ground.original?.hasRealFunction == true || !holdsWords(ground.commands, cancellation)) return null
    if (ground.commands.count { it.headText in OBJECTIVE_COMMANDS } > 1) return null
    val commands = withAssumptionsAsserted(ground.commands)
    val recorder = ProblemRecorder(cancellation)
    val constants = ExportedConstants(cancellation)
    var refuted = false
    var objective: LinearObjectiveSpec? = null
    var maximize = false
    SmtLibIncrementalBackend(cancellation, recorder = recorder).use { backend ->
        if (!commands.all(backend::onSourceCommand)) return null
        val session = backend.activeSession ?: return null
        for (command in commands) {
            val name = declaredConstant(command) ?: continue
            constants.bind(name, checkNotNull(backend.constantTerm(name)), session)
        }
        backend.objective?.let {
            maximize = it.maximize
            objective = linearObjective(
                session.recordedForm(it.cost), it.maximize, recorder.integerCount, recorder.realCount,
            ) ?: return null
        }
        refuted = session.isRootUnsat()
    }
    recordDeclarationBounds(recorder, constants, ground, semantics, cancellation)
    val factors = if (refuted) {
        ArrayList<Factor>().apply { postContradiction(marker = 0) }.toTypedArray()
    } else {
        recorder.factors()
    }
    val integers = SourceIntDomains.ofBounds(recorder.integerBounds())
    val problem = Problem(
        numBoolVars = recorder.variableCount,
        numIntVars = integers.size,
        declaredIntDomains = integers,
        factors = factors,
        numRealVars = recorder.realCount,
        realLower = DoubleArray(recorder.realCount) { Double.NEGATIVE_INFINITY },
        realUpper = DoubleArray(recorder.realCount) { Double.POSITIVE_INFINITY },
        settings = settings,
        semantics = semantics,
        skipFactorValidation = true,
    )
    val sense = if (maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE
    val reduction = ground.withWordRecipes(constants.bitNames)
    return SmtLibProblem(problem, objective, sense = sense).boundTo(
        reduction.copy(checks = reduction.checks + assertionCheck(commands, constants.recipes)),
        integers = constants.integers,
        booleans = constants.booleans,
        reals = constants.reals,
        cancellation = cancellation,
    )
}

private fun holdsWords(commands: List<SExpr>, cancellation: ExecutionControl): Boolean {
    val pending = ArrayDeque<SExpr>()
    for (command in commands) {
        val head = command.headText
        if (head != "set-logic" && head !in SMT_CONTROL_COMMANDS) pending.addLast(command)
    }
    while (pending.isNotEmpty()) {
        cancellation.polynomialSourceCheckpoint(1)
        when (val node = pending.removeLast()) {
            is SExpr.Atom -> if (node.text.startsWith("#b") || node.text.startsWith("#x")) return true
            is SExpr.SList -> if (node.headText == "_") {
                val name = (node.items.getOrNull(1) as? SExpr.Atom)?.text?.let(::smtSymbol).orEmpty()
                if (name == "BitVec" || name.startsWith("bv") || name == "int_to_bv" || name == "int2bv") return true
            } else {
                pending.addAll(node.items)
            }
        }
    }
    return false
}

// A query under assumptions ends its script, so it asks what a query after their assertion would.
private fun withAssumptionsAsserted(commands: List<SExpr>): List<SExpr> = commands.flatMap { command ->
    if (command.headText != "check-sat-assuming") listOf(command)
    else ((command as SExpr.SList).items[1] as SExpr.SList).items.map { smtForm("assert", it) }
}

// The spelling of the constant [command] declares, or null when it declares none.
private fun declaredConstant(command: SExpr): String? = when (command.headText) {
    "declare-const", "declare-fun" -> ((command as SExpr.SList).items[1] as SExpr.Atom).text
    else -> null
}

// The columns of the declared constants by name, and how to read their values back.
private class ExportedConstants(private val cancellation: ExecutionControl) {
    val booleans = LinkedHashMap<String, Int>()
    val integers = LinkedHashMap<String, Int>()
    val reals = LinkedHashMap<String, Int>()
    val bitNames = LinkedHashMap<String, List<String>>()
    val recipes = ArrayList<Pair<SmtSourceDeclaration, SmtReconstruction>>()

    fun bind(name: String, term: SmtTerm, session: SmtTermSession) {
        when (term.sort) {
            SmtTermSort.Bool -> {
                booleans[name] = Lit.variable(session.boolLiteralOf(term))
                retain(name, SmtSort.Bool)
            }

            SmtTermSort.Int -> {
                integers[name] = Term.intVar(session.recordedForm(term).columns.single())
                retain(name, SmtSort.Int)
            }

            SmtTermSort.Real -> {
                reals[name] = Term.realVar(session.recordedForm(term).columns.single())
                retain(name, SmtSort.Real)
            }

            else -> {
                val bits = session.bvLiterals(term)
                val names = List(bits.size) { bit ->
                    cancellation.polynomialSourceCheckpoint(1)
                    val column = Lit.variable(bits[bit])
                    "$BIT_PREFIX$column".also { booleans[it] = column }
                }
                bitNames[name] = names
                retain(name, SmtSort.BitVector(names.size), SmtReconstruction.Bits(names))
            }
        }
    }

    private fun retain(
        name: String,
        sort: SmtSort,
        recipe: SmtReconstruction = SmtReconstruction.Scalar(name, sort),
    ) {
        recipes += SmtSourceDeclaration(name, emptyList(), sort) to recipe
    }
}

// The caller's bounds for undeclared numbers apply to the constants of the source, not to the ones a reduction or the
// session added.
private fun recordDeclarationBounds(
    recorder: ProblemRecorder,
    constants: ExportedConstants,
    ground: SmtReduction,
    semantics: EffectiveSourceSemantics,
    cancellation: ExecutionControl,
) {
    val integerNames = ground.constantNames(SmtSort.Int, cancellation)
    val realNames = ground.constantNames(SmtSort.Real, cancellation)
    visitSmtDeclarationBounds(
        semantics,
        constants.integers.filterKeys { smtSymbol(it) in integerNames }.values,
        constants.reals.filterKeys { smtSymbol(it) in realNames }.values,
        cancellation,
    ) { id, real, lower, value ->
        val column = if (real) Term.ofRealVar(id) else Term.ofIntVar(id)
        val relation = if (lower) LinearOp.GE else LinearOp.LE
        recorder.row(Lit.NONE, intArrayOf(column), listOf(BigFraction.ONE), relation, value.fraction())
    }
}

// The objective whose least value is that of [cost], in the direction the source asks for, or null when it has no exact
// spelling.
private fun linearObjective(
    cost: SmtLinearForm,
    maximize: Boolean,
    integerCount: Int,
    realCount: Int,
): LinearObjectiveSpec? {
    fun sourceValue(value: BigFraction) = if (maximize) value.negated() else value
    val integerCoefficients = LongArray(integerCount)
    val realCoefficients = DoubleArray(realCount)
    for ((index, column) in cost.columns.withIndex()) {
        val coefficient = sourceValue(cost.coefficients[index])
        if (Term.isInt(column)) {
            integerCoefficients[Term.intVar(column)] = coefficient.toExactLongOrNull() ?: return null
        } else {
            realCoefficients[Term.realVar(column)] = coefficient.toDoubleExactOrNull() ?: return null
        }
    }
    return LinearObjectiveSpec(
        intCoefficients = integerCoefficients,
        constant = sourceValue(cost.constant).toExactLongOrNull() ?: return null,
        realCoefficients = realCoefficients,
    )
}

// Evaluates every assertion on the constants of a candidate, apart from the encoding that found it.
private fun assertionCheck(
    commands: List<SExpr>,
    constants: List<Pair<SmtSourceDeclaration, SmtReconstruction>>,
): SmtSourceCheck {
    val (assertions, others) = commands.partition { it.headText == "assert" }
    val context = others.filter { it.headText !in OBJECTIVE_COMMANDS }
    val formulas = assertions.map { (it as SExpr.SList).items[1] }
    return SmtSourceCheck { values ->
        val model = SmtSourceModel(constants.map { (declaration, recipe) -> declaration to recipe.reconstruct(values) })
        val evaluator = SmtFixedModel(context, model, values, values.cancellation, allowSolverSymbols = true)
        formulas.all { evaluator.truth(it) ?: throw SmtSourceCheckingUnavailable() }
    }
}
