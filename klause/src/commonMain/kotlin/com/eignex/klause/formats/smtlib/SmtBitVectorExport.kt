package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.lowering.ProblemRecorder
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.lowering.postContradiction
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.ExecutionControl

// No source symbol starts with this.
private const val BIT_PREFIX = "@klause.bit."

private val INTEGER_AND_REAL_SYMBOLS = SMT_WORD_TO_INT_OPERATORS + setOf("Int", "Real")

// The problem of a script over Booleans and words: the clauses an incremental session states for it, with every word
// operation taken down to its bits. Null when the script holds anything else.
//
// A script that mixes words with integers or reals is left to [lowerSmtBitVectors]. The front ends of arithmetic read
// their atoms from source terms, so the bits a conversion or a conditional number depends on have to be source terms.
internal fun exportSmtBitVectors(
    ground: SmtReduction,
    settings: ProblemSettings,
    cancellation: ExecutionControl,
    semantics: EffectiveSourceSemantics,
): SmtLibProblem? {
    if (!holdsOnlyBooleansAndWords(ground.commands, cancellation)) return null
    val commands = withAssumptionsAsserted(ground.commands)
    val recorder = ProblemRecorder(cancellation)
    val columns = LinkedHashMap<String, Int>()
    val bitNames = LinkedHashMap<String, List<String>>()
    var refuted = false
    SmtLibIncrementalBackend(cancellation, recorder = recorder).use { backend ->
        if (!commands.all(backend::onSourceCommand)) return null
        val session = backend.activeSession ?: return null
        for (command in commands) {
            val name = declaredConstant(command) ?: continue
            val term = checkNotNull(backend.constantTerm(name))
            if (term.sort == SmtTermSort.Bool) {
                columns[name] = Lit.variable(session.boolLiteralOf(term))
                continue
            }
            val bits = session.bvLiterals(term)
            bitNames[name] = List(bits.size) { bit ->
                cancellation.polynomialSourceCheckpoint(1)
                val column = Lit.variable(bits[bit])
                "$BIT_PREFIX$column".also { columns[it] = column }
            }
        }
        refuted = session.isRootUnsat()
    }
    val factors = if (refuted) {
        ArrayList<Factor>().apply { postContradiction(marker = 0) }.toTypedArray()
    } else {
        recorder.factors()
    }
    val problem = Problem(
        numBoolVars = recorder.variableCount,
        numIntVars = 0,
        intDomains = emptyArray(),
        factors = factors,
        settings = settings,
        semantics = semantics,
        skipFactorValidation = true,
    )
    val reduction = ground.withWordRecipes(bitNames)
    return SmtLibProblem(problem, objective = null).boundTo(
        reduction.copy(checks = reduction.checks + assertionCheck(commands, bitNames)),
        integers = emptyMap(),
        booleans = columns,
        reals = emptyMap(),
        cancellation = cancellation,
    )
}

private fun holdsOnlyBooleansAndWords(commands: List<SExpr>, cancellation: ExecutionControl): Boolean {
    var words = false
    val pending = ArrayDeque<SExpr>()
    for (command in commands) {
        val head = command.headText
        if (head != "set-logic" && head !in SMT_CONTROL_COMMANDS) pending.addLast(command)
    }
    while (pending.isNotEmpty()) {
        cancellation.polynomialSourceCheckpoint(1)
        when (val node = pending.removeLast()) {
            is SExpr.Atom -> when {
                node.text.startsWith("#b") || node.text.startsWith("#x") -> words = true
                isSmtNumeral(node.text) || isSmtDecimal(node.text) -> return false
                smtSymbol(node.text) in INTEGER_AND_REAL_SYMBOLS -> return false
            }
            is SExpr.SList -> if (node.headText == "_") {
                val name = (node.items.getOrNull(1) as? SExpr.Atom)?.text?.let(::smtSymbol).orEmpty()
                if (name == "int_to_bv" || name == "int2bv") return false
                if (name == "BitVec" || name.startsWith("bv")) words = true
            } else {
                pending.addAll(node.items)
            }
        }
    }
    return words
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

// Evaluates every assertion on the constants of a candidate, apart from the circuits that found it.
private fun assertionCheck(
    commands: List<SExpr>,
    bitNames: Map<String, List<String>>,
): SmtSourceCheck {
    val constants = commands.mapNotNull(::declaredConstant).map { name ->
        val bits = bitNames[name]
        val sort = if (bits == null) SmtSort.Bool else SmtSort.BitVector(bits.size)
        val recipe = if (bits == null) SmtReconstruction.Scalar(name, sort) else SmtReconstruction.Bits(bits)
        SmtSourceDeclaration(name, emptyList(), sort) to recipe
    }
    val (assertions, context) = commands.partition { it.headText == "assert" }
    val formulas = assertions.map { (it as SExpr.SList).items[1] }
    return SmtSourceCheck { values ->
        val model = SmtSourceModel(constants.map { (declaration, recipe) -> declaration to recipe.reconstruct(values) })
        val evaluator = SmtFixedModel(context, model, values, values.cancellation, allowSolverSymbols = true)
        formulas.all { evaluator.truth(it) ?: throw SmtSourceCheckingUnavailable() }
    }
}
