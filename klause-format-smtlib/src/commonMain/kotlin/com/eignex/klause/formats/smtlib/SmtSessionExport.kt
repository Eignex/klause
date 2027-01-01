package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.ir.semantic
import com.eignex.klause.lowering.ProblemRecorder
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.lowering.postContradiction
import com.eignex.klause.solver.objective.affineObjectiveOrNull
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.theory.smt.SmtApplication
import com.eignex.klause.theory.smt.SmtLinearForm
import com.eignex.klause.theory.smt.SmtModelReals
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt

// No source symbol starts with these.
private const val BIT_PREFIX = "@klause.bit."
private const val INTEGER_PREFIX = "@klause.int."
private const val REAL_PREFIX = "@klause.real."
private const val SESSION_VALUES = "@klause.session"

private val SORT_DECLARATIONS = setOf("declare-sort", "declare-datatype", "declare-datatypes")

private val PARTIAL_OPERATIONS = listOf("@operation:div", "@operation:mod", "@operation:/")

// Lowers an SMT-LIB script through a recording [SmtTermSession]: every word operation becomes its bit circuit,
// every comparison of numbers a linear row, every nonlinear multiplication a product, and the theories of
// functions, arrays and datatypes are stated by [SmtCongruenceExport]. Real functions stand in a formula beside it.
internal fun exportSmtProblem(
    script: SmtReduction,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
    boundCancellation: ExecutionControl = cancellation,
): SmtLibProblem {
    val holdsTheories = holdsSmtDeclarations(script.commands) || holdsSmtArrays(script.commands, cancellation)
    val hasBitVector = script.original?.hasBitVector == true
    val hasRealFunction = script.original?.hasRealFunction == true
    val commands = withAssumptionsAsserted(script.commands)
    if (!holdsTheories && !hasBitVector && hasRealFunction) {
        captureScalarTranscendental(script, commands, settings, cancellation, semantics)?.let { return it }
    }
    val scalarObjective = if (!holdsTheories && !hasBitVector && !hasRealFunction) {
        captureScalarObjective(script, commands, cancellation, semantics)
    } else null
    val recorder = ProblemRecorder(cancellation)
    val constants = ExportedConstants(cancellation)
    var refuted = false
    var usedOpenPowers = false
    var sessionValues: SessionValues? = null
    var objective: QuadraticObjectiveSpec? = null
    var maximize = scalarObjective?.objectiveSense == ObjectiveSense.MAXIMIZE
    var functions: TranscendentalFormula? = null
    var functionCost: TranscendentalExpression? = null
    val guardsDomains = script.original?.hasPartialLog == true
    SmtLibIncrementalBackend(
        cancellation, recorder = recorder, guardsDomains = guardsDomains,
        realTolerance = semantics.effective.feasibilityTolerance,
    ).use { backend ->
        for (command in commands) {
            if (scalarObjective != null && (command.headText == "minimize" || command.headText == "maximize")) continue
            if (!backend.onSourceCommand(command)) {
                smtUnsupported(backend.lastBailoutReason ?: "unsupported command '${titleOf(command)}'")
            }
        }
        val session = checkNotNull(backend.activeSession)
        usedOpenPowers = backend.hasOpenPowers
        // Any assertion can fix an exponent, and a power with a value can be the exponent of another. So only the
        // powers left at the end count as unknown.
        while (backend.hasOpenPowers && !session.isRootUnsat()) {
            if (backend.stateFixedPowers(SmtRootFacts(session, recorder, cancellation)::numberOf)) continue
            if (backend.needsExponents) {
                val facts = SmtCongruenceExport(session, recorder, backend::equality, backend::choice, cancellation)
                    .closedFacts()
                val consequences = SmtRootConsequences(session, recorder, facts)
                if (backend.stateFixedPowers(consequences::numberOf) || consequences.stateLiterals()) continue
            }
            backend.stateUnknownPowers()
        }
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
        val beyondArithmetic = holdsTheories || hasBitVector || usedOpenPowers || applications.isNotEmpty()
        if (beyondArithmetic && semantics.relaxesRows(recorder.realCount)) {
            // Congruence and the checks of a word or an array read each real exactly.
            smtUnsupported("a tolerance on reals beside functions, arrays, datatypes, bit-vectors or open powers")
        }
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
            sessionValues = SessionValues(backend, recorder, constants, applicationColumns(applications, session))
        }
        val cost = backend.objective
        if (cost != null) maximize = cost.maximize
        refuted = session.isRootUnsat()
        val rawFunctions = if (refuted && !hasRealFunction) {
            null
        } else {
            backend.realFunctions.formula(recorder.integerCount)
        }
        functions = rawFunctions ?: if (hasRealFunction && !holdsTheories && !hasBitVector) {
            TranscendentalFormula.Constant(true)
        } else null
        if (cost != null && functions == null) {
            objective = exactObjective(session.recordedForm(cost.cost), maximize)
        } else if (cost != null) {
            val factor = if (maximize) BigFraction.ONE.negated() else BigFraction.ONE
            functionCost = backend.realFunctions.expression(cost.cost, recorder.integerCount, factor)
        }
    }
    recordDeclarationBounds(recorder, constants, script, semantics, cancellation)
    if (!refuted) {
        recorder.propagateUnits()
        if (recorder.hasEmptyClause) refuted = true
    }
    val integers = SourceIntDomains.ofBounds(recorder.integerBounds(boundCancellation))
    if (recorder.hasEmptyIntBound) refuted = true
    if (!refuted && functions == null && sessionValues == null &&
        0 !in constants.booleans.values && 0 !in constants.observedBooleans &&
        recorder.stripLeadingTrue()
    ) {
        constants.shiftBooleansDown()
    }
    val factors = if (refuted) {
        ArrayList<Factor>().apply { postContradiction(marker = 0) }.toTypedArray()
    } else {
        recorder.factors()
    }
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
    val affine = objective?.affineObjectiveOrNull(0, recorder.integerCount, recorder.realCount)
    val attachment = functions?.let {
        val source = functionProblem(it, functionCost, senseOf(maximize), problem, constants)
        SourceAttachment(source.withFactors(problem), settings)
    } ?: SourceAttachment(problem)
    recorder.release()
    var reduction = script.withWordRecipes(constants.bitNames).withRecipes(sessionValues?.recipes.orEmpty())
    if (holdsTheories || hasBitVector || sessionValues != null || usedOpenPowers) {
        val truths = SmtAssertionTruths(commands, constants.recipes + sessionValues?.declared.orEmpty())
        val check = SmtSourceCheck { values -> truths.on(values).all { it ?: throw SmtSourceCheckingUnavailable() } }
        reduction = reduction.copy(checks = reduction.checks + check)
    }
    val source = SmtLibProblem(
        attachment, affine, sense = senseOf(maximize), quadraticObjective = objective.takeIf { affine == null },
    )
    val bound = source.boundTo(
        reduction,
        integers = constants.integers,
        booleans = constants.booleans,
        reals = constants.reals,
        cancellation = cancellation,
    )
    return scalarObjective?.bindObjective(bound, cancellation) ?: bound
}

// Captures a pure scalar real-function script directly as a [TranscendentalProblem] without auxiliary factor
// coordinates so exact transcendental simplification sees equations like `exp(x) = exp(1)` intact.
private fun captureScalarTranscendental(
    script: SmtReduction,
    commands: List<SExpr>,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
): SmtLibProblem? {
    val scalarCommands = try {
        commands.map(::scalarCommand)
    } catch (_: UnsupportedSmtException) {
        return null
    }
    val declared = script.constantNames(SmtSort.Int, cancellation) + script.constantNames(SmtSort.Real, cancellation)
    val captured = try {
        captureSmtFormula(scalarCommands, cancellation, semantics, declared)
    } catch (_: UnsupportedSmtException) {
        return null
    }
    val functions = captured.transcendental ?: return null
    val spellings = commands.mapNotNull(::declaredConstant).associateBy(::smtSymbol)
    val integers = functions.intVarNames.mapKeys { (key, _) -> spellings[key] ?: key }
    val booleans = functions.boolVarNames.mapKeys { (key, _) -> spellings[key] ?: key }
    val reals = functions.realVarNames.mapKeys { (key, _) -> spellings[key] ?: key }
    val source = SmtLibProblem(
        SourceAttachment(functions, settings),
        objective = null,
        intVarNames = integers,
        boolVarNames = booleans,
        realVarNames = reals,
        sense = functions.objectiveSense,
    )
    return source.boundTo(
        script,
        integers = integers,
        booleans = booleans,
        reals = reals,
        cancellation = cancellation,
    )
}

// Captures a polynomial or quadratic scalar objective over declared coordinates so quadratic optimization sees the
// original variables directly without auxiliary objective product factors.
private fun captureScalarObjective(
    script: SmtReduction,
    commands: List<SExpr>,
    cancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
): SmtLibPolynomialProblem? {
    if (commands.none { it.headText == "minimize" || it.headText == "maximize" }) return null
    val scalarCommands = try {
        commands.map(::scalarCommand)
    } catch (_: UnsupportedSmtException) {
        return null
    }
    val declared = script.constantNames(SmtSort.Int, cancellation) + script.constantNames(SmtSort.Real, cancellation)
    return try {
        captureSmtFormula(scalarCommands, cancellation, semantics, declared, objectiveOnly = true).takeIf {
            it.transcendental == null && it.objective != null
        }
    } catch (unsupported: UnsupportedSmtException) {
        if ("objective must be quadratic" in unsupported.message.orEmpty()) throw unsupported
        null
    }
}

private fun senseOf(maximize: Boolean): ObjectiveSense =
    if (maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE

// The formula over all columns of [problem], with the integers before the reals.
private fun functionProblem(
    formula: TranscendentalFormula,
    objective: TranscendentalExpression?,
    sense: ObjectiveSense,
    problem: Problem,
    constants: ExportedConstants,
): TranscendentalProblem {
    val intByCol = HashMap<Int, String>()
    for ((name, col) in constants.integers) if (col !in intByCol) intByCol[col] = name
    val intNames = LinkedHashMap<String, Int>(problem.numIntVars)
    for (col in 0 until problem.numIntVars) intNames[intByCol[col] ?: (INTEGER_PREFIX + col)] = col

    val realByCol = HashMap<Int, String>()
    for ((name, col) in constants.reals) if (col !in realByCol) realByCol[col] = name
    val realNames = LinkedHashMap<String, Int>(problem.numRealVars)
    for (col in 0 until problem.numRealVars) {
        realNames[realByCol[col] ?: (REAL_PREFIX + col)] = problem.numIntVars + col
    }

    val boolByCol = HashMap<Int, String>()
    for ((name, col) in constants.booleans) if (col !in boolByCol) boolByCol[col] = name
    val boolNames = LinkedHashMap<String, Int>(problem.numBoolVars)
    for (col in 0 until problem.numBoolVars) boolNames[boolByCol[col] ?: (BIT_PREFIX + col)] = col

    return TranscendentalProblem(
        formula,
        intVarNames = intNames,
        realVarNames = realNames,
        boolVarNames = boolNames,
        objective = objective,
        objectiveSense = sense,
        semantics = problem.semantics,
    )
}

// Every free sort and datatype is declared, and so is every function without a definition.
private fun holdsSmtDeclarations(commands: List<SExpr>): Boolean = commands.any {
    it.headText in SORT_DECLARATIONS || (it.headText == "declare-fun" && declaredConstant(it) == null)
}

// The head of [command] and the symbol it is about, if any.
private fun titleOf(command: SExpr): String =
    (command as SExpr.SList).items.take(2).filterIsInstance<SExpr.Atom>().joinToString(" ") { it.text }

// A command of the script with this head holds no term or sort.
private fun isSmtControl(command: SExpr): Boolean =
    command.headText.let { it == "set-logic" || it in SMT_CONTROL_COMMANDS }

private fun holdsSmtArrays(commands: List<SExpr>, cancellation: ExecutionControl): Boolean {
    commands.filterNot(::isSmtControl).forEachNode({ cancellation.polynomialSourceCheckpoint(1) }) { node ->
        if (node is SExpr.SList && node.headText?.let(::smtSymbol) == "Array") return true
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

    fun shiftBooleansDown() {
        for (key in booleans.keys.toList()) booleans[key] = booleans.getValue(key) - 1
    }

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
        if (observedBooleans.add(column)) booleans[BIT_PREFIX + column] = column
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

// The values of the functions, of the arrays, of the constants of free sorts and datatypes, of the selectors on other
// constructors and of the divisions by zero. The session that recorded the script reads them off the columns of a
// witness, all at once, and the model values keep them under one name.
private class SessionValues(
    private val backend: SmtLibIncrementalBackend,
    private val recorder: ProblemRecorder,
    private val constants: ExportedConstants,
    // The applications of each function over numbers, by its name.
    private val applications: Map<String, List<SmtApplicationColumns>>,
) : SmtReconstruction {
    private val names = ArrayList<String>()
    val declared: List<Pair<SmtSourceDeclaration, SmtReconstruction>> = backend.declarations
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
            override val applications: List<SmtApplicationColumns> = columns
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
        for (column in constants.observedBooleans) booleans[column] = values.boolean(BIT_PREFIX + column)
        val integers = Array(recorder.integerCount) { BIG_ZERO }
        for (column in constants.observedIntegers) {
            integers[column] = parseBigInt(values.integer(INTEGER_PREFIX + column))
        }
        val reals = arrayOfNulls<ExactRealValue>(recorder.realCount)
        for (column in constants.observedReals) {
            reals[column] = values.exactReal(REAL_PREFIX + column) ?: throw SmtSourceCheckingUnavailable()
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
    script: SmtReduction,
    semantics: EffectiveSourceSemantics,
    cancellation: ExecutionControl,
) {
    val integerNames = script.constantNames(SmtSort.Int, cancellation)
    val realNames = script.constantNames(SmtSort.Real, cancellation)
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

// The objective whose least value is that of [cost], in the direction the source asks for.
private fun exactObjective(cost: SmtLinearForm, maximize: Boolean): QuadraticObjectiveSpec {
    fun sourceValue(value: BigFraction) = (if (maximize) value.negated() else value).semantic()
    val terms = cost.columns.mapIndexed { index, column ->
        val variable = if (Term.isInt(column)) {
            QuadraticVariable.Int(SourceIntId(Term.intVar(column)))
        } else {
            QuadraticVariable.Real(SourceRealId(Term.realVar(column)))
        }
        QuadraticObjectiveTerm(sourceValue(cost.coefficients[index]), variable)
    }
    return QuadraticObjectiveSpec(terms, sourceValue(cost.constant))
}
