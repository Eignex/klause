package com.eignex.klause.formats.smtlib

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
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource

internal class SmtLibPolynomialProblem(
    private val capturedFormula: PolynomialRealFormula,
    val realCount: Int,
    val boolCount: Int,
    val sourceRealCount: Int,
    val sourceBoolCount: Int,
    val hasNonlinearTerms: Boolean,
    intVarNames: Map<String, Int> = emptyMap(),
    realVarNames: Map<String, Int>,
    boolVarNames: Map<String, Int>,
    checkpoint: () -> Unit = {},
    val objective: QuadraticObjectiveSpec? = null,
    val objectiveSense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    val transcendental: TranscendentalProblem? = null,
) {
    init {
        require(sourceRealCount in 0..realCount && sourceBoolCount in 0..boolCount) {
            "invalid polynomial source count"
        }
        require((realVarNames.values + intVarNames.values).toSet() == (0 until sourceRealCount).toSet()) {
            "invalid polynomial real source map"
        }
        require(boolVarNames.values.toSet() == (0 until sourceBoolCount).toSet()) {
            "invalid polynomial Boolean source map"
        }
        capturedFormula.requireVariableCounts(boolCount, realCount, checkpoint)
    }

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

internal fun SmtLibPolynomialProblem.integerSource(
    semantics: EffectiveSourceSemantics = smtLibSemantics.resolve(),
): NonlinearIntegerProblem = NonlinearIntegerProblem(
    formula, realCount, boolCount, intVarNames, realVarNames, boolVarNames, semantics,
)

internal fun SmtLibPolynomialProblem.realSource(semantics: EffectiveSourceSemantics = smtLibSemantics.resolve()):
    PolynomialRealProblem {
    require(intVarNames.isEmpty()) { "real source contains integer declarations" }
    return PolynomialRealProblem(formula, realCount, boolCount, sourceRealCount, sourceBoolCount,
        realVarNames, boolVarNames, semantics)
}

internal object SmtLibPolynomial {
    // Reflection-based diagnostics bind the four-argument source entries.
    fun parse(
        text: String,
        cancellation: ExecutionControl,
        allowIntegers: Boolean,
        allowFunctions: Boolean,
    ): SmtLibPolynomialProblem = parse(
        text, cancellation, allowIntegers, allowFunctions, smtLibSemantics.resolve(),
    )

    fun parse(
        source: CharSource,
        cancellation: ExecutionControl,
        allowIntegers: Boolean,
        allowFunctions: Boolean,
    ): SmtLibPolynomialProblem = parse(
        source, cancellation, allowIntegers, allowFunctions, smtLibSemantics.resolve(),
    )

    fun parse(
        text: String,
        cancellation: ExecutionControl = ExecutionControl.Never,
        allowIntegers: Boolean = false,
        allowFunctions: Boolean = false,
        semantics: EffectiveSourceSemantics = smtLibSemantics.resolve(),
    ): SmtLibPolynomialProblem =
        parse(StringCharSource(text), cancellation, allowIntegers, allowFunctions, semantics)

    fun parse(
        source: CharSource,
        cancellation: ExecutionControl = ExecutionControl.Never,
        allowIntegers: Boolean = false,
        allowFunctions: Boolean = false,
        semantics: EffectiveSourceSemantics = smtLibSemantics.resolve(),
    ): SmtLibPolynomialProblem {
        cancellation.polynomialSourceCheckpoint()
        val reader = SExprReader(PolynomialSourceInput(source, cancellation))
        val compiler = SmtLibPolynomialCompiler(cancellation, allowIntegers, allowFunctions, semantics)
        while (true) {
            cancellation.polynomialSourceCheckpoint()
            compiler.command(reader.readCommandOrNull() ?: break)
        }
        return compiler.build()
    }
}

internal fun captureSmtFormula(
    commands: List<SmtScalarCommand>,
    cancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
    semanticDeclarations: Set<String>,
    objectiveOnly: Boolean = false,
): SmtLibPolynomialProblem {
    val compiler = SmtLibPolynomialCompiler(cancellation, allowIntegers = true,
        allowFunctions = true, semantics = semantics, semanticDeclarations = semanticDeclarations)
    for (command in commands) {
        cancellation.polynomialSourceCheckpoint(1)
        if (objectiveOnly && (command is SmtScalarCommand.Assertion || command is SmtScalarCommand.Control)) continue
        compiler.accept(command)
    }
    return compiler.build()
}

internal class SmtLibPolynomialCompiler(
    private val cancellation: ExecutionControl = ExecutionControl.Never,
    private val allowIntegers: Boolean = false,
    private val allowFunctions: Boolean = false,
    private val semantics: EffectiveSourceSemantics = smtLibSemantics.resolve(),
    private val semanticDeclarations: Set<String>? = null,
) {
    private var functionSyntax = false
    private val bindings = PolynomialBindings()
    private var environment = bindings.environment()
    private val intNames = LinkedHashMap<String, Int>()
    private val numericCount: Int get() = realNames.size + intNames.size
    private val realNames = LinkedHashMap<String, Int>()
    private val boolNames = LinkedHashMap<String, Int>()
    private val assertions = ArrayList<Pair<SExpr, PolynomialEnvironment>>()
    private var querySeen = false
    private var exited = false
    private var objective: Pair<SExpr, PolynomialEnvironment>? = null
    private var objectiveSense = ObjectiveSense.MINIMIZE

    fun command(expression: SExpr) = accept(scalarCommand(expression))

    fun accept(command: SmtScalarCommand) {
        cancellation.polynomialSourceCheckpoint()
        if (exited) smtUnsupported("polynomial command after exit")
        if (querySeen && (command !is SmtScalarCommand.Control ||
                command.head !in setOf("get-model", "get-objectives", "exit", "set-info", "set-option"))
        ) smtUnsupported("multiple or incremental polynomial queries are unsupported")
        when (command) {
            is SmtScalarCommand.Declaration -> declare(polynomialSymbol(command.spelling), command.sort)
            is SmtScalarCommand.Definition -> {
                observeFunctions(command.body)
                define(command)
            }
            is SmtScalarCommand.Assertion -> {
                observeFunctions(command.term)
                assertions.add(command.term to environment)
            }
            is SmtScalarCommand.Objective -> {
                if (objective != null) smtUnsupported("multiple polynomial objectives are unsupported")
                observeFunctions(command.term)
                objective = command.term to environment
                objectiveSense = if (command.maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE
            }
            is SmtScalarCommand.Control -> control(command.head, command.syntax)
        }
    }

    private fun observeFunctions(term: SExpr) {
        if (allowFunctions && !functionSyntax) functionSyntax = term.hasFunctionSyntax(cancellation)
    }

    private fun control(head: String, command: SExpr.SList) {
        when (head) {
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
                for (assumption in assumptions.items) {
                    observeFunctions(assumption)
                    assertions.add(assumption to environment)
                }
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

    fun build(): SmtLibPolynomialProblem {
        val conditionals = ArrayList<PolynomialConditional>()
        var functions: FunctionSourceLowering? = null
        val captureConditional: ((PolynomialConditional) -> Unit)? =
            if (objective == null && !functionSyntax) null else { conditional ->
                conditionals.add(conditional)
                functions?.capture(conditional)
            }
        var lowering = PolynomialRealLowering(numericCount, captureConditional)
        if (functionSyntax) functions = FunctionSourceLowering(lowering, numericCount, boolNames.size, cancellation)
        var evaluator = SmtLibPolynomialEvaluator(
            lowering, allowWidePowers = allowIntegers, cancellation = cancellation, functions = functions,
        )
        val declarationBounds = smtPolynomialDeclarationBounds(
            semantics, intNames.filterKeys { semanticDeclarations == null || it in semanticDeclarations }.values,
            realNames.filterKeys { semanticDeclarations == null || it in semanticDeclarations }.values, cancellation,
        )
        var formulas = assertions.map { (expression, environment) ->
            evaluator.evaluate(expression, environment).boolean()
        } + declarationBounds
        var objectiveValue = objective?.let { (expression, environment) ->
            evaluator.evaluate(expression, environment) as? PolynomialValue.Real
                ?: smtUnsupported("polynomial objective must be numeric")
        }
        val sourceFunctions = functions
        if (sourceFunctions?.hasFunctions == true) {
            val source = TranscendentalProblem(
                sourceFunctions.formula(PolynomialRealFormula.And(formulas)), intNames, realNames, boolNames,
                objectiveValue?.let { sourceFunctions.expression(it.expression) }, objectiveSense, semantics,
            )
            return SmtLibPolynomialProblem(
                lowering.formula(formulas), lowering.realCount, sourceFunctions.boolCount, numericCount, boolNames.size,
                true, intNames, realNames, boolNames, { cancellation.polynomialSourceCheckpoint() },
                transcendental = source,
            )
        }
        // Named helpers can shadow function names; their polynomial source keeps its ordinary complete route.
        if (functions != null) {
            functions = null
            conditionals.clear()
            lowering = PolynomialRealLowering(numericCount, captureConditional)
            evaluator = SmtLibPolynomialEvaluator(
                lowering, allowWidePowers = allowIntegers, cancellation = cancellation,
            )
            formulas = assertions.map { (expression, environment) ->
                evaluator.evaluate(expression, environment).boolean()
            } + declarationBounds
            objectiveValue = objective?.let { (expression, environment) ->
                evaluator.evaluate(expression, environment) as? PolynomialValue.Real
                    ?: smtUnsupported("polynomial objective must be numeric")
            }
        }
        val captured = objectiveValue?.let {
            SmtLibQuadraticObjective.capture(
                it.expression, intNames, realNames, boolNames.size, lowering.realCount, conditionals, cancellation,
            )
        }
        return SmtLibPolynomialProblem(
            lowering.formula(formulas), lowering.realCount, boolNames.size, numericCount, boolNames.size,
            evaluator.hasNonlinearTerms, intNames, realNames, boolNames, { cancellation.polynomialSourceCheckpoint() },
            captured, objectiveSense,
        )
    }

    private fun declare(name: String, sort: Sort) {
        unusedName(name)
        val value = when (sort) {
            Sort.REAL -> PolynomialValue.Real.variable(numericCount).also { realNames[name] = numericCount }
            Sort.INT -> {
                if (!allowIntegers) smtUnsupported("unsupported polynomial sort 'Int'")
                PolynomialValue.Real.variable(numericCount, integer = true).also { intNames[name] = numericCount }
            }
            Sort.BOOL -> PolynomialValue.Boolean.variable(boolNames.size).also { boolNames[name] = boolNames.size }
        }
        bindings.declare(name, value)
        environment = bindings.environment()
    }

    private fun define(command: SmtScalarCommand.Definition) {
        val name = polynomialSymbol(command.spelling)
        unusedName(name)
        val names = command.parameters.map(::polynomialSymbol)
        val sorts = command.sorts
        if (!allowIntegers && (command.result == Sort.INT || Sort.INT in sorts)) {
            smtUnsupported("unsupported polynomial sort 'Int'")
        }
        val macro = PolynomialMacro(names, sorts, command.result, command.body, environment)
        val parametersForValidation = names.mapIndexed { index, parameter ->
            parameter to if (sorts[index] == Sort.BOOL) PolynomialValue.Boolean.variable(index)
            else PolynomialValue.Real.variable(index, integer = sorts[index] == Sort.INT)
        }.toMap()
        val validationLowering = PolynomialRealLowering(numericCount + names.size)
        val validationFunctions = if (allowFunctions && functionSyntax) FunctionSourceLowering(
            validationLowering, numericCount + names.size, boolNames.size + names.size, cancellation,
        ) else null
        val value = SmtLibPolynomialEvaluator(
            validationLowering, validateOnly = true,
            allowWidePowers = allowIntegers, cancellation = cancellation, functions = validationFunctions,
        ).evaluate(
            macro.body, macro.environment.withValues(parametersForValidation),
        )
        if (macro.resultSort == Sort.BOOL) value.boolean() else if (value !is PolynomialValue.Real ||
            (macro.resultSort == Sort.INT && !value.integer)
        ) {
            smtUnsupported("polynomial macro result must be Real")
        }
        bindings.define(name, macro)
        environment = bindings.environment()
    }

    private fun unusedName(name: String) {
        if (bindings.contains(name) || name in setOf("true", "false")) {
            smtUnsupported("duplicate or reserved polynomial declaration '$name'")
        }
    }
}

internal fun polynomialSort(sort: String): Sort = when (sort) {
    "Bool" -> Sort.BOOL
    "Real" -> Sort.REAL
    "Int" -> Sort.INT
    else -> smtUnsupported("unsupported polynomial sort '$sort'")
}

internal fun SExpr.SList.polynomialAtom(index: Int): String =
    (items.getOrNull(index) as? SExpr.Atom)?.text?.let(::polynomialSymbol)
        ?: smtUnsupported("malformed polynomial atom")

internal fun SExpr.SList.polynomialHead(): String = polynomialAtom(0)

// Where a command must go to precede every query.
internal fun List<SExpr>.firstQueryPosition(): Int = indexOfFirst {
    (it as? SExpr.SList)?.polynomialHead() in setOf("check-sat", "check-sat-assuming", "get-model", "get-value", "exit")
}.let { if (it < 0) size else it }

// Visits the atoms below every expression, calling [checkpoint] once per node.
internal inline fun List<SExpr>.forEachAtom(checkpoint: () -> Unit, visit: (SExpr.Atom) -> Unit) {
    val pending = ArrayDeque(this)
    while (pending.isNotEmpty()) {
        checkpoint()
        when (val node = pending.removeLast()) {
            is SExpr.Atom -> visit(node)
            is SExpr.SList -> pending.addAll(node.items)
        }
    }
}

internal fun SExpr.SList.polynomialSize(expected: Int) {
    if (items.size != expected) smtUnsupported("${polynomialHead()} expects ${expected - 1} arguments")
}

internal fun polynomialSymbol(text: String): String =
    if (text.startsWith('|') && text.endsWith('|')) text.substring(1, text.length - 1) else text

internal fun SExpr.SList.polynomialName(index: Int): String {
    val text = (items.getOrNull(index) as? SExpr.Atom)?.text ?: smtUnsupported("malformed polynomial symbol")
    if (text.startsWith('|') && text.endsWith('|')) return polynomialSymbol(text)
    val punctuation = "~!@$%^&*_+=<>.?/-"
    fun initial(character: Char): Boolean = character in 'a'..'z' || character in 'A'..'Z' || character in punctuation
    if (text.isEmpty() || !initial(text[0]) || !text.all { initial(it) || it in '0'..'9' }) {
        smtUnsupported("invalid polynomial symbol '$text'")
    }
    return text
}

private class PolynomialSourceInput(
    private val source: CharSource,
    private val cancellation: ExecutionControl,
) : CharSource {
    private var chunk = ""
    private var offset = 0
    private var closed = false

    override fun close() {
        if (closed) return
        closed = true
        chunk = ""
        offset = 0
        source.close()
    }

    override fun next(): String? {
        if (closed) return null
        cancellation.polynomialSourceCheckpoint()
        if (offset == chunk.length) {
            chunk = source.next() ?: return null
            offset = 0
        }
        val end = minOf(chunk.length.toLong(), offset.toLong() + 4096).toInt()
        return chunk.substring(offset, end).also { offset = end }
    }
}

private fun SExpr.hasFunctionSyntax(cancellation: ExecutionControl): Boolean {
    val pending = ArrayDeque<SExpr>()
    pending.addLast(this)
    while (pending.isNotEmpty()) {
        cancellation.polynomialSourceCheckpoint()
        when (val node = pending.removeLast()) {
            is SExpr.Atom -> if (node.text == "pi") return true
            is SExpr.SList -> {
                val head = (node.items.firstOrNull() as? SExpr.Atom)?.text
                if (head in setOf("exp", "log", "sin", "cos", "pi")) return true
                pending.addAll(node.items)
            }
        }
    }
    return false
}
