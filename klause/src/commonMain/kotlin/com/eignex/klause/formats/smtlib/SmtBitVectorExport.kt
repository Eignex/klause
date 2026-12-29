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
import com.eignex.klause.theory.smt.SmtApplication
import com.eignex.klause.theory.smt.SmtLinearForm
import com.eignex.klause.theory.smt.SmtModelReals
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.toDoubleExactOrNull
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt

// No source symbol starts with these.
internal const val SMT_BIT_PREFIX = "@klause.bit."
private const val INTEGER_PREFIX = "@klause.int."
private const val REAL_PREFIX = "@klause.real."
private const val SESSION_VALUES = "@klause.session"

private val SORT_DECLARATIONS = setOf("declare-sort", "declare-datatype", "declare-datatypes")

private val PARTIAL_OPERATIONS = listOf("@operation:div", "@operation:mod", "@operation:/")

// The problem of a script that holds words, functions, arrays, datatypes or free sorts: what an incremental session
// states for it, with every word operation taken down to its bits, every comparison of numbers to a linear row, and the
// theories of its functions, arrays and datatypes stated by [SmtCongruenceExport]. Null when the script holds none of
// these, or something else that no factor of a problem stands for:
//  - a free sort with arguments, or a datatype whose fields hold it at ever further arguments;
//  - a real function, whose domain is a condition on the source term;
//  - a power whose exponent is not a constant within machine range;
//  - an objective with a coefficient past the exact range of a linear objective.
// The ground reductions and [eliminateSmtWords] take those scripts.
internal fun exportSmtBitVectors(
    ground: SmtReduction,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
): SmtLibProblem? {
    if (ground.original?.hasRealFunction == true) return null
    val holdsTheories = holdsSmtDeclarations(ground.commands) || holdsSmtArrays(ground.commands, cancellation)
    if (!holdsTheories && !holdsSmtWords(ground.commands, cancellation)) return null
    val commands = withAssumptionsAsserted(ground.commands)
    val recorder = ProblemRecorder(cancellation)
    val constants = ExportedConstants(cancellation)
    var refuted = false
    var sessionValues: SessionValues? = null
    var objective: LinearObjectiveSpec? = null
    var maximize = false
    SmtLibIncrementalBackend(cancellation, recorder = recorder).use { backend ->
        if (!commands.all(backend::onSourceCommand)) return null
        val session = backend.activeSession ?: return null
        val terms = LinkedHashMap<String, SmtTerm>()
        for (command in commands) {
            val name = declaredConstant(command) ?: continue
            terms[name] = checkNotNull(backend.constantTerm(name))
        }
        val (composites, scalars) = terms.entries.partition { (_, term) ->
            term.sort is SmtTermSort.Uninterpreted || term.sort is SmtTermSort.Array ||
                term.sort is SmtTermSort.Datatype
        }
        for ((name, term) in scalars) constants.bind(name, term, session)
        val applications = session.recordedApplications()
        if (holdsTheories || applications.isNotEmpty()) {
            val elements = composites.map { it.value }.filter { it.sort is SmtTermSort.Uninterpreted }
            SmtCongruenceExport(session, recorder, backend::equality, backend::choice, cancellation).state(elements)
            for ((_, term) in composites) constants.observe(term, session)
            for (application in applications) {
                for (term in application.arguments + application.result) constants.observe(term, session)
            }
            for (array in session.recordedArrays.nodes) array.forEachPart { constants.observe(it, session) }
            for (node in session.recordedDatatypes.nodes) {
                node.number?.let { constants.observe(it, session) }
                for (field in node.fields.values) constants.observe(field, session)
            }
            sessionValues = SessionValues(
                backend, ground.declarations, recorder, constants, applicationColumns(applications, session),
            )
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
    recorder.release()
    val sense = if (maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE
    val reduction = ground.withWordRecipes(constants.bitNames).withRecipes(sessionValues?.recipes.orEmpty())
    val truths = SmtAssertionTruths(commands, constants.recipes + sessionValues?.declared.orEmpty())
    val check = SmtSourceCheck { values -> truths.on(values).all { it ?: throw SmtSourceCheckingUnavailable() } }
    return SmtLibProblem(problem, objective, sense = sense).boundTo(
        reduction.copy(checks = reduction.checks + check),
        integers = constants.integers,
        booleans = constants.booleans,
        reals = constants.reals,
        cancellation = cancellation,
    )
}

// Every free sort and datatype is declared, and so is every function without a definition.
private fun holdsSmtDeclarations(commands: List<SExpr>): Boolean = commands.any {
    it.headText in SORT_DECLARATIONS || (it.headText == "declare-fun" && declaredConstant(it) == null)
}

// A command of the script with this head holds no term or sort.
private fun isSmtControl(command: SExpr): Boolean =
    command.headText.let { it == "set-logic" || it in SMT_CONTROL_COMMANDS }

private fun holdsSmtArrays(commands: List<SExpr>, cancellation: ExecutionControl): Boolean {
    commands.filterNot(::isSmtControl).forEachNode({ cancellation.polynomialSourceCheckpoint(1) }) { node ->
        if (node is SExpr.SList && node.headText?.let(::smtSymbol) == "Array") return true
    }
    return false
}

internal fun holdsSmtWords(commands: List<SExpr>, cancellation: ExecutionControl): Boolean {
    val pending = ArrayDeque(commands.filterNot(::isSmtControl))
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
internal fun withAssumptionsAsserted(commands: List<SExpr>): List<SExpr> = commands.flatMap { command ->
    if (command.headText != "check-sat-assuming") listOf(command)
    else ((command as SExpr.SList).items[1] as SExpr.SList).items.map { smtForm("assert", it) }
}

// The spelling of the constant [command] declares, or null when it declares none.
private fun declaredConstant(command: SExpr): String? = when (command.headText) {
    "declare-const", "declare-fun" -> {
        val fields = (command as SExpr.SList).items
        val isFunction = fields.size == 4 && (fields[2] as SExpr.SList).items.isNotEmpty()
        if (isFunction) null else (fields[1] as SExpr.Atom).text
    }
    else -> null
}

// The columns of the declared constants by name, and how to read their values back.
private class ExportedConstants(private val cancellation: ExecutionControl) {
    val booleans = LinkedHashMap<String, Int>()
    val integers = LinkedHashMap<String, Int>()
    val reals = LinkedHashMap<String, Int>()
    val bitNames = LinkedHashMap<String, List<String>>()
    val recipes = ArrayList<Pair<SmtSourceDeclaration, SmtReconstruction>>()

    // The columns that a session reads its values from.
    val observedBooleans = LinkedHashSet<Int>()
    val observedIntegers = LinkedHashSet<Int>()
    val observedReals = LinkedHashSet<Int>()

    // Names the columns of [term], which need not belong to a declared constant.
    fun observe(term: SmtTerm, session: SmtTermSession) {
        cancellation.polynomialSourceCheckpoint(1)
        when (term.sort) {
            SmtTermSort.Bool -> observeBoolean(session.boolLiteralOf(term))
            is SmtTermSort.BitVector -> for (literal in session.bvLiterals(term)) observeBoolean(literal)
            is SmtTermSort.Array -> Unit
            else -> if (session.haveLinearForms(term, term)) {
                for (column in session.recordedForm(term).columns) observeColumn(column)
            }
        }
    }

    private fun observeColumn(column: Int) {
        if (Term.isInt(column)) {
            val id = Term.intVar(column)
            if (observedIntegers.add(id)) integers[INTEGER_PREFIX + id] = id
        } else {
            val id = Term.realVar(column)
            if (observedReals.add(id)) reals[REAL_PREFIX + id] = id
        }
    }

    private fun observeBoolean(literal: Int) {
        val column = Lit.variable(literal)
        if (observedBooleans.add(column)) booleans[SMT_BIT_PREFIX + column] = column
    }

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
                    "$SMT_BIT_PREFIX$column".also { booleans[it] = column }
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

// The values of the functions, of the arrays, of the constants of free sorts and datatypes, of the selectors on other
// constructors and of the divisions by zero. The session that recorded the script reads them off the columns of a
// witness, all at once, and the model values keep them under one name.
private class SessionValues(
    private val backend: SmtLibIncrementalBackend,
    declarations: List<SmtSourceDeclaration>,
    private val recorder: ProblemRecorder,
    private val constants: ExportedConstants,
    // The applications of each function over numbers, by its name.
    private val applications: Map<String, List<SmtApplicationColumns>>,
) : SmtReconstruction {
    private val names = ArrayList<String>()
    val declared: List<Pair<SmtSourceDeclaration, SmtReconstruction>> = declarations
        .filter { it.parameters.isNotEmpty() || it.result is SmtSort.Uninterpreted || it.result is SmtSort.Array }
        .map { it to functionRecipe(it) }
    val recipes: Map<String, SmtReconstruction> = declared.associate { (declaration, recipe) ->
        smtSymbol(declaration.name) to recipe
    } + (PARTIAL_OPERATIONS + backend.selectorKeys()).associateWith(::recipeOf) + (SESSION_VALUES to this)

    private fun functionRecipe(declaration: SmtSourceDeclaration): SmtReconstruction {
        val name = smtSymbol(declaration.name)
        val value = recipeOf(name)
        val columns = applications[name] ?: return value
        return object : SmtFunctionReconstruction, SmtReconstruction by value {
            override fun applications(problem: SmtLibProblem): List<SmtApplicationColumns> = columns
        }
    }

    private fun recipeOf(name: String): SmtReconstruction {
        val position = names.size
        names += name
        return SmtReconstruction { values ->
            (values.value(SESSION_VALUES) as SmtValue.Application).arguments[position]
        }
    }

    override fun reconstruct(values: SmtModelValues): SmtValue {
        val booleans = BooleanArray(recorder.variableCount)
        for (column in constants.observedBooleans) booleans[column] = values.boolean(SMT_BIT_PREFIX + column)
        val integers = Array(recorder.integerCount) { BIG_ZERO }
        for (column in constants.observedIntegers) {
            integers[column] = parseBigInt(values.integer(INTEGER_PREFIX + column))
        }
        // A product of two reals can be irrational.
        val reals = arrayOfNulls<AlgebraicReal>(recorder.realCount)
        for (column in constants.observedReals) {
            reals[column] = values.exactReal(REAL_PREFIX + column)?.algebraic ?: throw SmtSourceCheckingUnavailable()
        }
        val control = values.cancellation
        val model = smtEqualityAttempt {
            backend.recordedValues(booleans, integers, SmtModelReals(reals, control), control)
        } ?: throw SmtSourceCheckingUnavailable()
        (values as? SmtRealAuthorities)?.retain(model.authorities)
        return SmtValue.Application(SESSION_VALUES, names.map(model.captured::getValue))
    }
}

// Where the recorded problem holds the applications of functions from numbers to a number, by the name of the function.
private fun applicationColumns(
    applications: List<SmtApplication>,
    session: SmtTermSession,
): Map<String, List<SmtApplicationColumns>> {
    val columns = HashMap<String, ArrayList<SmtApplicationColumns>>()
    for (application in applications) {
        val terms = application.arguments + application.result
        if (terms.any { it.sort != SmtTermSort.Int && it.sort != SmtTermSort.Real }) continue
        val result = session.recordedForm(application.result).columns.singleOrNull() ?: continue
        columns.getOrPut(smtSymbol(application.symbol.name)) { ArrayList() } +=
            SmtApplicationColumns(application.arguments.map(session::recordedForm), result)
    }
    return columns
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
