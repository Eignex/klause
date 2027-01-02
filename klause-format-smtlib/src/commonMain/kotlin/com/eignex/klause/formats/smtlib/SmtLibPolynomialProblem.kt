package com.eignex.klause.formats.smtlib

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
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
): SmtLibPolynomialProblem {
    val script = captureSmtSource(SExprReader(text).readAll(), cancellation)
    return captureSmtFormula(script, withAssumptionsAsserted(script.commands), cancellation, smtLibSemantics.resolve())
}

// The numbers and truth values of [commands], a form of [script] without assumptions, as one formula. With
// [objectiveOnly] the assertions are left out.
internal fun captureSmtFormula(
    script: SmtReduction,
    commands: List<SExpr>,
    cancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
    objectiveOnly: Boolean = false,
): SmtLibPolynomialProblem {
    val projection = SmtPolynomialProjection(script, cancellation, semantics, objectiveOnly)
    for (command in commands) projection.accept(command as SExpr.SList)
    return projection.build()
}

// The source is checked by [SmtLibScope] before it comes here, so only what no polynomial or real function states is
// declined.
private class SmtPolynomialProjection(
    private val script: SmtReduction,
    private val cancellation: ExecutionControl,
    private val semantics: EffectiveSourceSemantics,
    private val objectiveOnly: Boolean,
) {
    private val bindings = SmtBindings<PolynomialValue, Unit>()
    private val intNames = LinkedHashMap<String, Int>()
    private val numericCount: Int get() = realNames.size + intNames.size
    private val realNames = LinkedHashMap<String, Int>()
    private val boolNames = LinkedHashMap<String, Int>()
    private val assertions = ArrayList<Pair<SExpr, Int>>()
    private var objective: Pair<SExpr, Int>? = null
    private var objectiveSense = ObjectiveSense.MINIMIZE

    fun accept(command: SExpr.SList) {
        cancellation.polynomialSourceCheckpoint(1)
        when (val head = command.polynomialHead()) {
            "declare-const", "declare-fun" -> declare(command)
            "define-fun" -> define(command)
            "assert" -> if (!objectiveOnly) assertions.add(command.items[1] to bindings.size)
            "minimize", "maximize" -> {
                objective = command.items[1] to bindings.size
                objectiveSense = if (head == "maximize") ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE
            }
            "set-logic", in SMT_CONTROL_COMMANDS -> Unit
            else -> smtUnsupported("unsupported command '$head'")
        }
    }

    fun build(): SmtLibPolynomialProblem {
        fun declared(names: Map<String, Int>, sort: SmtSort): Collection<Int> {
            val constants = script.constantNames(sort, cancellation)
            return names.filterKeys { it in constants }.values
        }
        val bounds = smtPolynomialDeclarationBounds(
            semantics, declared(intNames, SmtSort.Int), declared(realNames, SmtSort.Real), cancellation,
        )
        return lower(bounds, script.original?.hasRealFunction == true)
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

    private fun declare(command: SExpr.SList) {
        if (command.items.size == 4 && (command.items[2] as SExpr.SList).items.isNotEmpty()) {
            smtUnsupported("a declared function is not a polynomial")
        }
        val name = command.polynomialAtom(1)
        val value = when (val sort = command.polynomialAtom(command.items.lastIndex)) {
            "Bool" -> {
                val index = boolNames.size
                boolNames[name] = index
                PolynomialValue.Boolean(PolynomialRealFormula.BooleanVariable(SourceBoolId(index)))
            }
            "Int", "Real" -> {
                val index = numericCount
                (if (sort == "Int") intNames else realNames)[name] = index
                PolynomialValue.Real(PolynomialExpression.Variable(SourceRealId(index)))
            }
            else -> smtUnsupported("unsupported polynomial sort '$sort'")
        }
        bindings[name] = SmtBinding(value)
    }

    private fun define(command: SExpr.SList) {
        val parameters = (command.items[2] as SExpr.SList).items.map { (it as SExpr.SList).polynomialAtom(0) }
        val macro = SmtMacro(parameters, parameters.map { }, Unit, command.items[4], bindings.size)
        bindings[command.polynomialAtom(1)] = SmtBinding(macro = macro)
    }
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
