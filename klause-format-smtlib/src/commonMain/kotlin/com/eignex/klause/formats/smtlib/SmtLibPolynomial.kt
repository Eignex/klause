package com.eignex.klause.formats.smtlib

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.ir.requireVariableCounts
import com.eignex.klause.lowering.FunctionSourceLowering
import com.eignex.klause.lowering.PolynomialConditional
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
class SmtLibPolynomialProblem internal constructor(
    private val capturedFormula: PolynomialRealFormula,
    val realCount: Int,
    val boolCount: Int,
    intVarNames: Map<String, Int>,
    realVarNames: Map<String, Int>,
    boolVarNames: Map<String, Int>,
    val objective: QuadraticObjectiveSpec?,
    val objectiveSense: ObjectiveSense,
    val transcendental: TranscendentalProblem?,
) {
    val sourceRealCount = intVarNames.size + realVarNames.size
    val sourceBoolCount = boolVarNames.size

    val formula: PolynomialRealFormula get() {
        check(transcendental == null) { "a function source cannot be read as a polynomial source" }
        return capturedFormula
    }

    private val integers = intVarNames.toMap()
    val intVarNames: Map<String, Int> get() = integers.toMap()
    private val reals = realVarNames.toMap()
    private val bools = boolVarNames.toMap()
    val realVarNames: Map<String, Int> get() = reals.toMap()
    val boolVarNames: Map<String, Int> get() = bools.toMap()
}

@InternalKlauseApi
fun SmtLibPolynomialProblem.integerSource(
    semantics: EffectiveSourceSemantics = smtLibSemantics.resolve(),
): NonlinearIntegerProblem = NonlinearIntegerProblem(
    formula, realCount, boolCount, intVarNames, realVarNames, boolVarNames, semantics,
)

@InternalKlauseApi
fun SmtLibPolynomialProblem.realSource(semantics: EffectiveSourceSemantics = smtLibSemantics.resolve()):
    PolynomialRealProblem {
    require(intVarNames.isEmpty()) { "real source contains integer declarations" }
    return PolynomialRealProblem(formula, realCount, boolCount, sourceRealCount, sourceBoolCount,
        realVarNames, boolVarNames, semantics)
}

@InternalKlauseApi
fun parseSmtPolynomial(
    text: String,
    cancellation: ExecutionControl = ExecutionControl.Never,
): SmtLibPolynomialProblem = captureSmtFormula(
    SExprReader(text).readAll().map(::scalarCommand), cancellation, smtLibSemantics.resolve(),
)

internal fun captureSmtFormula(
    commands: List<SExpr.SList>,
    cancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
    script: SmtReduction? = null,
    objectiveOnly: Boolean = false,
): SmtLibPolynomialProblem {
    val declared = script?.let {
        it.constantNames(SmtSort.Int, cancellation) + it.constantNames(SmtSort.Real, cancellation)
    }
    val compiler = SmtLibPolynomialCompiler(cancellation, semantics, declared)
    for (command in commands) compiler.accept(command, objectiveOnly)
    return compiler.build()
}

private val AFTER_QUERY = setOf("get-model", "get-objectives", "exit", "set-info", "set-option")
private val OBJECTIVE_COMMANDS = setOf("declare-const", "declare-fun", "define-fun", "minimize", "maximize")

private class SmtLibPolynomialCompiler(
    private val cancellation: ExecutionControl,
    private val semantics: EffectiveSourceSemantics,
    private val semanticDeclarations: Set<String>?,
) {
    private var functionSyntax = false
    private val bindings = SmtBindings<PolynomialValue, Sort>()
    private val intNames = LinkedHashMap<String, Int>()
    private val numericCount: Int get() = realNames.size + intNames.size
    private val realNames = LinkedHashMap<String, Int>()
    private val boolNames = LinkedHashMap<String, Int>()
    private val assertions = ArrayList<Pair<SExpr, Int>>()
    private var querySeen = false
    private var exited = false
    private var objective: Pair<SExpr, Int>? = null
    private var objectiveSense = ObjectiveSense.MINIMIZE

    fun accept(command: SExpr.SList, objectiveOnly: Boolean) {
        cancellation.polynomialSourceCheckpoint(1)
        val head = command.polynomialHead()
        if (objectiveOnly && head !in OBJECTIVE_COMMANDS) return
        cancellation.polynomialSourceCheckpoint()
        if (exited) smtUnsupported("polynomial command after exit")
        if (querySeen && head !in AFTER_QUERY) {
            smtUnsupported("multiple or incremental polynomial queries are unsupported")
        }
        when (head) {
            "declare-const", "declare-fun" -> declare(command.polynomialName(1), command.scalarSort())
            "define-fun" -> define(command)
            "assert" -> assertTerm(command.items[1])
            "minimize", "maximize" -> {
                if (objective != null) smtUnsupported("multiple polynomial objectives are unsupported")
                val term = command.items[1]
                observeFunctions(term)
                objective = term to bindings.size
                objectiveSense = if (head == "maximize") ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE
            }
            "set-logic" -> {
                command.polynomialSize(2)
                command.polynomialName(1)
            }
            "set-info", "set-option" -> command.polynomialSize(3)
            "check-sat" -> {
                command.polynomialSize(1)
                querySeen = true
            }
            "check-sat-assuming" -> {
                command.polynomialSize(2)
                val assumptions = command.items[1] as? SExpr.SList ?: smtUnsupported("malformed polynomial assumptions")
                assumptions.items.forEach(::assertTerm)
                querySeen = true
            }
            "get-model" -> command.polynomialSize(1)
            "get-objectives" -> {
                command.polynomialSize(1)
                if (objective == null) smtUnsupported("get-objectives requires an objective")
            }
            "exit" -> {
                command.polynomialSize(1)
                exited = true
            }
        }
    }

    private fun observeFunctions(term: SExpr) {
        if (!functionSyntax) functionSyntax = term.hasFunctionSyntax(cancellation)
    }

    private fun assertTerm(term: SExpr) {
        observeFunctions(term)
        assertions.add(term to bindings.size)
    }

    fun build(): SmtLibPolynomialProblem {
        fun declared(names: Map<String, Int>) =
            if (semanticDeclarations == null) names.values else names.filterKeys { it in semanticDeclarations }.values
        val bounds = smtPolynomialDeclarationBounds(semantics, declared(intNames), declared(realNames), cancellation)
        return lower(bounds, functionSyntax)
    }

    private fun lower(bounds: List<PolynomialRealFormula>, withFunctions: Boolean): SmtLibPolynomialProblem {
        val conditionals = ArrayList<PolynomialConditional>()
        var functions: FunctionSourceLowering? = null
        fun capture(conditional: PolynomialConditional) {
            conditionals.add(conditional)
            functions?.capture(conditional)
        }
        val lowering = PolynomialRealLowering(numericCount, if (objective != null || withFunctions) ::capture else null)
        if (withFunctions) functions = FunctionSourceLowering(lowering, numericCount, boolNames.size, cancellation)
        val evaluator = SmtLibPolynomialEvaluator(bindings, lowering,
            cancellation = cancellation, functions = functions)
        val formulas = assertions.map { (expression, visible) ->
            evaluator.evaluate(expression, visible).boolean()
        } + bounds
        val cost = objective?.let { (expression, visible) ->
            (evaluator.evaluate(expression, visible) as? PolynomialValue.Real)?.expression
                ?: smtUnsupported("polynomial objective must be numeric")
        }
        val source = functions?.let {
            // A helper shadowing a function name needs ordinary polynomial simplification.
            if (!it.hasFunctions) return lower(bounds, withFunctions = false)
            TranscendentalProblem(it.formula(PolynomialRealFormula.And(formulas)), intNames, realNames, boolNames,
                cost?.let(it::expression), objectiveSense, semantics)
        }
        val quadratic = if (source == null && cost != null) SmtLibQuadraticObjective.capture(
            cost, intNames, realNames, boolNames.size, lowering.realCount, conditionals, cancellation,
        ) else null
        val formula = lowering.formula(formulas)
        val boolCount = functions?.boolCount ?: boolNames.size
        formula.requireVariableCounts(boolCount, lowering.realCount) { cancellation.polynomialSourceCheckpoint() }
        return SmtLibPolynomialProblem(formula, lowering.realCount, boolCount, intNames, realNames, boolNames,
            quadratic, if (source == null) objectiveSense else ObjectiveSense.MINIMIZE, source)
    }

    private fun declare(name: String, sort: Sort) {
        unusedName(name)
        val index = if (sort == Sort.BOOL) boolNames.size else numericCount
        when (sort) {
            Sort.REAL -> realNames[name] = index
            Sort.INT -> intNames[name] = index
            Sort.BOOL -> boolNames[name] = index
        }
        bindings[name] = SmtBinding(sort.variable(index))
    }

    private fun define(command: SExpr.SList) {
        val body = command.items[4]
        observeFunctions(body)
        val name = command.polynomialName(1)
        unusedName(name)
        val names = ArrayList<String>()
        val sorts = ArrayList<Sort>()
        command.forEachParameter {
            names.add(it.polynomialAtom(0))
            sorts.add(it.scalarSort())
        }
        val macro = SmtMacro(names, sorts, command.scalarSort(3), body, bindings.size)
        val parametersForValidation = names.indices.associate { index ->
            names[index] to sorts[index].variable(index)
        }
        val validationLowering = PolynomialRealLowering(numericCount + names.size)
        val validationFunctions = if (functionSyntax) FunctionSourceLowering(
            validationLowering, numericCount + names.size, boolNames.size + names.size, cancellation,
        ) else null
        val value = SmtLibPolynomialEvaluator(
            bindings, validationLowering, validateOnly = true, cancellation = cancellation,
            functions = validationFunctions,
        ).evaluate(
            macro.body, macro.visible, parametersForValidation,
        )
        if (macro.result == Sort.BOOL) value.boolean() else if (value !is PolynomialValue.Real ||
            (macro.result == Sort.INT && !value.integer)
        ) {
            smtUnsupported("polynomial macro result must be Real")
        }
        bindings[name] = SmtBinding(macro = macro)
    }

    private fun unusedName(name: String) {
        if (name in bindings || name in setOf("true", "false")) {
            smtUnsupported("duplicate or reserved polynomial declaration '$name'")
        }
    }
}

private fun SExpr.SList.scalarSort(index: Int = items.lastIndex): Sort = when (val sort = polynomialAtom(index)) {
    "Bool" -> Sort.BOOL
    "Real" -> Sort.REAL
    "Int" -> Sort.INT
    else -> smtUnsupported("unsupported polynomial sort '$sort'")
}

private inline fun SExpr.SList.forEachParameter(visit: (SExpr.SList) -> Unit) {
    val params = items[2] as? SExpr.SList ?: smtUnsupported("malformed define-fun parameters")
    for (pair in params.items) {
        if (pair !is SExpr.SList || pair.items.size != 2) smtUnsupported("malformed define-fun parameter")
        visit(pair)
    }
}

internal fun scalarCommand(expression: SExpr): SExpr.SList {
    val command = expression as? SExpr.SList ?: smtUnsupported("expected a parenthesized command")
    when (val head = command.polynomialHead()) {
        "declare-const", "declare-fun" -> {
            command.polynomialSize(if (head == "declare-const") 3 else 4)
            if (head == "declare-fun") {
                val args = command.items[2] as? SExpr.SList ?: smtUnsupported("malformed declare-fun arguments")
                if (args.items.isNotEmpty()) smtUnsupported("scalar lowering requires a nullary declaration")
            }
            command.scalarSort()
            command.polynomialName(1)
        }
        "define-fun" -> {
            command.polynomialSize(5)
            val seen = HashSet<String>()
            command.forEachParameter { pair ->
                if (!seen.add(pair.polynomialName(0))) {
                    smtUnsupported("duplicate parameter '${(pair.items[0] as SExpr.Atom).text}'")
                }
                pair.scalarSort()
            }
            command.polynomialName(1)
            command.scalarSort(3)
        }
        "assert", "minimize", "maximize" -> command.polynomialSize(2)
        "set-logic", "set-info", "set-option", "check-sat", "check-sat-assuming", "get-model", "get-objectives",
        "exit" -> Unit
        else -> smtUnsupported("unsupported command '$head'")
    }
    return command
}

internal fun SExpr.SList.polynomialAtom(index: Int): String =
    (items.getOrNull(index) as? SExpr.Atom)?.text?.let(::smtSymbol)
        ?: smtUnsupported("malformed polynomial atom")

internal fun SExpr.SList.polynomialHead(): String = polynomialAtom(0)

// Visits every node of the expressions, calling [checkpoint] once per node.
internal inline fun List<SExpr>.forEachNode(checkpoint: () -> Unit, visit: (SExpr) -> Unit) {
    val pending = ArrayDeque(this)
    while (pending.isNotEmpty()) {
        checkpoint()
        val node = pending.removeLast()
        visit(node)
        if (node is SExpr.SList) pending.addAll(node.items)
    }
}

internal inline fun List<SExpr>.forEachAtom(checkpoint: () -> Unit, visit: (SExpr.Atom) -> Unit) =
    forEachNode(checkpoint) { if (it is SExpr.Atom) visit(it) }

internal fun SExpr.SList.polynomialSize(expected: Int) {
    if (items.size != expected) smtUnsupported("${polynomialHead()} expects ${expected - 1} arguments")
}

internal fun smtSymbol(text: String): String =
    if (text.length > 1 && text.startsWith('|') && text.endsWith('|')) text.substring(1, text.length - 1) else text

internal fun SExpr.SList.polynomialName(index: Int): String {
    val text = (items.getOrNull(index) as? SExpr.Atom)?.text ?: smtUnsupported("malformed polynomial symbol")
    if (text.startsWith('|') && text.endsWith('|')) return smtSymbol(text)
    if (!isSmtSimpleSymbol(text)) smtUnsupported("invalid polynomial symbol '$text'")
    return text
}

private fun SExpr.hasFunctionSyntax(cancellation: ExecutionControl): Boolean {
    listOf(this).forEachNode({ cancellation.polynomialSourceCheckpoint() }) { node ->
        when (node) {
            is SExpr.Atom -> if (node.text == "pi") return true
            is SExpr.SList -> {
                val head = (node.items.firstOrNull() as? SExpr.Atom)?.text
                if (head in REAL_FUNCTIONS) return true
            }
        }
    }
    return false
}
