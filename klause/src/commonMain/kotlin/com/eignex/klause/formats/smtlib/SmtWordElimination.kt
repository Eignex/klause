package com.eignex.klause.formats.smtlib

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.ProblemRecorder
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.shl

// The script without its words, for a script that [exportSmtBitVectors] declines. A session states every word operation
// as clauses over the bits, and every other term stays a source term for the front ends that read those.
internal fun eliminateSmtWords(source: SmtReduction, cancellation: ExecutionControl): SmtReduction {
    if (!holdsSmtWords(source.commands, cancellation)) return source
    return SmtWordElimination(source, cancellation).use { it.eliminate() }
}

// The numbers and the domain bindings of the eliminated script. No source symbol starts with this.
private const val NAME_PREFIX = "@klause.word."

private val PREAMBLE_COMMANDS = setOf("set-logic", "set-info", "set-option")

private class SmtWordElimination(private val source: SmtReduction, cancellation: ExecutionControl) :
    SmtTermWalk<SmtWordElimination.Value, SmtSort>(cancellation), AutoCloseable {
    sealed interface Value {
        val sort: SmtSort
    }

    // A word, and the partial terms that evaluating it evaluates.
    class Word(val term: SmtTerm, val domains: List<SExpr> = emptyList()) : Value {
        override val sort: SmtSort get() = SmtSort.BitVector((term.sort as SmtTermSort.BitVector).width)
    }

    // A source term without words. It is [partial] when it evaluates a logarithm, which has a value only in its domain.
    class Scalar(val expression: SExpr, override val sort: SmtSort, val partial: Boolean = false) : Value

    private val recorder = ProblemRecorder(cancellation)
    private val session = SmtTermSession(cancellation, recorder)
    private var operation = "BitVec"
    private val words = SmtIncrementalBitVectors(
        termSession = session,
        poll = { cancellation.polynomialSourceCheckpoint(1) },
        bail = { smtUnsupported("bitvector operation '$operation' does not apply to its arguments") },
    )

    private val yes = SExpr.Atom("true")
    private val no = SExpr.Atom("false")
    private val one = SExpr.Atom("1")
    private val zero = SExpr.Atom("0")

    // The Boolean constants of the script are variables of the session, which keep their names in the output.
    private val literals = hashMapOf("true" to session.trueLiteral, "false" to session.falseLiteral)
    private val booleanNames = HashMap<Int, String>()

    private val output = ArrayList<SExpr>()
    private val constants = ArrayList<Pair<SmtSourceDeclaration, SmtReconstruction>>()
    private val bitNames = LinkedHashMap<String, List<String>>()

    // Equal terms over the same operands are one object, which [observations] then names once.
    private val terms = HashMap<Pair<String, List<Any>>, Scalar>()
    private val observations = HashMap<Pair<SmtExpressionIdentity, SExpr?>, Scalar>()
    private val wordIntegers = HashMap<Pair<Int, Boolean>, Scalar>()
    private var hasLog = false
    private var nextName = 0

    fun eliminate(): SmtReduction {
        val commands = withAssumptionsAsserted(source.commands)
        hasLog = "log" in collectNames(commands)
        for (command in commands) {
            step()
            val list = command as? SExpr.SList ?: smtUnsupported("expected SMT command")
            when (val head = list.polynomialHead()) {
                "declare-const", "declare-fun" -> declare(list)
                "define-fun" -> define(list, ::sortOf)
                "assert" -> assertRoot(list.items[1])
                "minimize", "maximize" -> output += smtForm(head, expressionOf(evaluate(list.items[1])))
                else -> output += list
            }
        }
        val truths = SmtAssertionTruths(commands, constants)
        val lowered = source.withWordRecipes(bitNames)
        // The front end that takes the source terms checks its own atoms, so an undecided assertion passes here.
        return lowered.copy(
            commands = outputCommands(),
            checks = lowered.checks + SmtSourceCheck { values -> truths.on(values).none { it == false } },
        )
    }

    override fun close() = session.close()

    private fun outputCommands(): List<SExpr> {
        val commands = ArrayList(output)
        commands.addAll(commands.firstQueryPosition(), clauses())
        val start = commands.indexOfFirst { it.headText !in PREAMBLE_COMMANDS }
        commands.addAll(if (start < 0) commands.size else start, bitDeclarations())
        return commands
    }

    private fun clauses(): List<SExpr> {
        if (session.isRootUnsat()) return listOf(smtForm("assert", no))
        return recorder.factors().mapNotNull { factor ->
            val clause = (factor as Clause).literals
            if (clause.size == 1 && clause[0] == session.trueLiteral) return@mapNotNull null
            val disjuncts = clause.map(::nameOf)
            smtForm("assert", disjuncts.singleOrNull() ?: smtForm("or", disjuncts))
        }
    }

    private fun bitDeclarations(): List<SExpr> = (0 until recorder.variableCount).mapNotNull { variable ->
        step()
        if (variable == Lit.variable(session.trueLiteral) || variable in booleanNames) null
        else smtForm("declare-const", nameOf(Lit.make(variable, true)), SExpr.Atom("Bool"))
    }

    private fun declare(command: SExpr.SList) {
        val name = textOf(command.items[1])
        if (command.items.size == 4 && (command.items[2] as? SExpr.SList)?.items?.isNotEmpty() != false) {
            smtUnsupported("function '$name' must be reduced before the words")
        }
        val sort = sortOf(command.items.last())
        val recipe: SmtReconstruction
        val value: Value
        if (sort is SmtSort.BitVector) {
            val word = session.declareConst(name, SmtTermSort.BitVector(sort.width))
            val bits = session.bvLiterals(word)
            val names = List(bits.size) { bit ->
                step()
                "$SMT_BIT_PREFIX${Lit.variable(bits[bit])}"
            }
            bitNames[name] = names
            recipe = SmtReconstruction.Bits(names)
            value = Word(word)
        } else {
            output += command
            if (sort == SmtSort.Bool) {
                val literal = session.boolLiteralOf(session.declareConst(name, SmtTermSort.Bool))
                literals[smtSymbol(name)] = literal
                booleanNames[Lit.variable(literal)] = name
            }
            recipe = SmtReconstruction.Scalar(name, sort)
            value = Scalar(SExpr.Atom(name), sort)
        }
        constants += SmtSourceDeclaration(name, emptyList(), sort) to recipe
        bindings[smtSymbol(name)] = SmtBinding(value)
    }

    private fun sortOf(expression: SExpr): SmtSort {
        if (expression is SExpr.SList && expression.headText == "_" && expression.items.size == 3 &&
            smtSymbol(textOf(expression.items[1])) == "BitVec") {
            operation = "BitVec"
            return SmtSort.BitVector(words.parseSortWidth(textOf(expression.items[2])))
        }
        return when ((expression as? SExpr.Atom)?.text?.let(::smtSymbol)) {
            "Bool" -> SmtSort.Bool
            "Int" -> SmtSort.Int
            "Real" -> SmtSort.Real
            else -> smtUnsupported("sort '${expression.smtText()}' must be reduced before the words")
        }
    }

    // States `(= l r)` between words, also as the conclusion of premises, bit by bit without a gate for its truth. A
    // bit that this fixes is a constant for the operations after it.
    private fun assertRoot(assertion: SExpr) {
        val parts = (assertion as? SExpr.SList)?.items.orEmpty()
        val premises = if (assertion.headText == "=>") parts.subList(1, parts.lastIndex) else emptyList()
        val conclusion = if (premises.isEmpty()) assertion else parts.last()
        val equality = (conclusion as? SExpr.SList)?.takeIf { it.headText == "=" && it.items.size == 3 }
        if (hasLog || equality == null) return assertValue(evaluate(assertion))
        val conditions = premises.map { evaluate(it) }
        val left = evaluate(equality.items[1])
        val right = evaluate(equality.items[2])
        if (left is Word && right is Word) {
            requireOneWidth(listOf(left, right))
            val exceptions = conditions.map { session.not(conditionOf(it)) }
            if (exceptions.isEmpty()) session.assertRootBitVectorEqual(left.term, right.term)
            else session.assertRootBitVectorEqualUnless(exceptions, left.term, right.term)
            return
        }
        val stated = smtForm("=", expressionOf(left), expressionOf(right))
        output += smtForm(
            "assert",
            if (conditions.isEmpty()) stated else smtForm("=>", conditions.map(::expressionOf) + stated),
        )
    }

    private fun assertValue(value: Value) {
        val expression = expressionOf(value)
        val literal = literalOf(expression)
        if (literal == null) state(expression)
        else session.assertRootClause(listOf(session.boolTermOf(literal)))
    }

    // States [formula] wherever [activation] holds, or always without one.
    private fun state(formula: SExpr, activation: SExpr? = null) {
        output += smtForm("assert", if (activation == null) formula else smtForm("ite", activation, formula, yes))
    }

    override val retainsDomains: Boolean get() = hasLog

    override fun retain(value: Value, arguments: List<Value>): Value =
        retainDomains(value, arguments, includeScalars = true)

    override fun coerce(value: Value, sort: SmtSort): Value {
        if (value.sort != sort && !(value.sort == SmtSort.Int && sort == SmtSort.Real)) {
            smtUnsupported("a term of sort ${value.sort.toSmtLib()} does not have sort ${sort.toSmtLib()}")
        }
        return value
    }

    override fun share(value: Value): Value =
        if (value is Scalar && !value.partial && !isTrivialSmtValue(value.expression)) observe(value) else value

    override fun literal(node: SExpr.Atom): Value? {
        val text = node.text
        if (!isSmtLexicalLiteral(text)) return null
        operation = text
        return when {
            text.startsWith("#b") -> Word(words.parseBinaryLiteral(text))
            text.startsWith("#x") -> Word(words.parseHexLiteral(text))
            else -> Scalar(node, smtConstantSort(text) ?: smtUnsupported("unknown constant '$text'"))
        }
    }

    override fun unbound(node: SExpr.Atom): Value =
        if (node.text == "pi") Scalar(node, SmtSort.Real) else smtUnsupported("undeclared symbol '${node.text}'")

    override fun application(node: SExpr.SList) {
        val arguments = node.items.drop(1)
        val qualified = (node.items.firstOrNull() as? SExpr.SList)?.takeIf { it.headText == "as" }
        if (qualified != null) return schedule(SExpr.SList(listOf(identifierOf(qualified)) + arguments))
        val operator = operatorOf(node)
        val macro = operator?.let(::visible)?.macro
        when {
            operator == "as" -> schedule(identifierOf(node))
            operator == "_" -> push(indexedLiteral(node))
            macro != null -> if (arguments.isEmpty()) callNullary(macro) else call(macro, arguments)
            operator == "ite" && hasLog && arguments.size == 3 -> guardedIte(node)
            else -> withOperands(arguments) { push(applyRetained(node, it)) }
        }
    }

    private fun identifierOf(qualified: SExpr.SList): SExpr {
        if (qualified.items.size != 3) smtUnsupported("malformed qualified identifier")
        val identifier = qualified.items[1]
        if (identifier is SExpr.SList && identifier.headText != "_") {
            smtUnsupported("qualification requires an identifier")
        }
        coerceLater(sortOf(qualified.items[2]))
        return identifier
    }

    private fun indexedLiteral(node: SExpr.SList): Value {
        if (node.items.size != 3) smtUnsupported("malformed indexed constant")
        operation = smtSymbol(textOf(node.items[1]))
        return Word(words.parseIndexedLiteral(operation, textOf(node.items[2])))
    }

    // Evaluates each branch under the condition that selects it, which guards the domains the branch states.
    private fun guardedIte(node: SExpr.SList) = withOperands(listOf(node.items[1])) { (value) ->
        val condition = conditionOf(value)
        val whenTrue = activation(condition)
        val whenFalse = activation(session.not(condition))
        push(valueOf(condition))
        defer { push(applyRetained(node, pop(3))) }
        schedule(node.items[3], whenFalse)
        schedule(node.items[2], whenTrue)
    }

    // The guard of a branch that [condition] selects here, or null when it is always reached.
    private fun activation(condition: SmtTerm): SExpr? {
        val outer = guard?.let { session.boolTermOf(checkNotNull(literalOf(it))) }
        val reached = if (outer == null) condition else session.and(listOf(outer, condition))
        val literal = session.resolveRootLiteral(session.boolLiteralOf(reached))
        return if (literal == session.trueLiteral) null else nameOf(literal)
    }

    private fun applyRetained(node: SExpr.SList, arguments: List<Value>): Value {
        val result = apply(node, arguments)
        if (!hasLog) return result
        if (operatorOf(node) != "ite" || result !is Word) {
            return retainDomains(result, arguments, includeScalars = false)
        }
        val branches = arguments.drop(1).map {
            retainDomains(Scalar(yes, SmtSort.Bool), listOf(it), includeScalars = false) as Scalar
        }
        val domains = Scalar(
            smtForm("ite", listOf(expressionOf(arguments[0])) + branches.map { it.expression }),
            SmtSort.Bool,
            partial = branches.any { it.partial },
        )
        return retainDomains(result, listOf(domains), includeScalars = true)
    }

    // Keeps the domains of [arguments] with a value that need not read them. The terms of scalar arguments are only
    // lost where a binding goes unused.
    private fun retainDomains(value: Value, arguments: List<Value>, includeScalars: Boolean): Value {
        val domains = arguments.flatMap { argument ->
            when (argument) {
                is Word -> argument.domains
                is Scalar -> if (includeScalars && argument.partial) listOf(argument.expression) else emptyList()
            }
        }
        if (domains.isEmpty()) return value
        return when (value) {
            is Word -> Word(value.term, value.domains + domains)
            is Scalar -> {
                val unread = SExpr.SList(domains.map { SExpr.SList(listOf(freshName(), it)) })
                Scalar(smtForm("let", unread, value.expression), value.sort, partial = true)
            }
        }
    }

    private fun apply(node: SExpr.SList, arguments: List<Value>): Value {
        val head = node.items.firstOrNull()
        if (head is SExpr.SList) return applyIndexed(head, arguments)
        val operator = operatorOf(node) ?: smtUnsupported("missing operator")
        operation = operator
        if (operator in SMT_WORD_TO_INT_OPERATORS) {
            return integerOf(wordOf(arguments.singleOrNull()), signed = operator == "sbv_to_int")
        }
        if (isSmtBitVectorOperator(operator)) {
            return valueOf(words.applyOperator(operator, arguments.map { wordOf(it).term }))
        }
        if (arguments.any { it is Word }) {
            when (operator) {
                "ite" -> return selection(arguments)
                "=", "distinct" -> return comparison(arguments.map(::wordOf), distinct = operator == "distinct")
            }
        }
        val sort = smtBuiltinResultSort(SExpr.Atom(operator), arguments.map { it.sort })
            ?: smtUnsupported("operator '$operator' does not apply to its arguments")
        val operands = arguments.map(::expressionOf)
        val key = operands.map { (it as? SExpr.Atom)?.text ?: SmtExpressionIdentity(it) }
        return terms.getOrPut(operator to key) {
            val partial = operator == "log" || arguments.any { it is Scalar && it.partial }
            Scalar(smtForm(operator, operands), sort, partial)
        }
    }

    private fun selection(arguments: List<Value>): Value {
        if (arguments.size != 3) smtUnsupported("ite expects 3 arguments")
        val whenTrue = wordOf(arguments[1])
        val whenFalse = wordOf(arguments[2])
        requireOneWidth(listOf(whenTrue, whenFalse))
        return Word(words.ite(conditionOf(arguments[0]), whenTrue.term, whenFalse.term))
    }

    private fun comparison(arguments: List<Word>, distinct: Boolean): Value {
        requireOneWidth(arguments)
        val operands = arguments.map { it.term }
        val truths = if (distinct) {
            operands.indices.flatMap { first ->
                (first + 1 until operands.size).map { session.not(words.equal(operands[first], operands[it])) }
            }
        } else {
            operands.zipWithNext { left, right -> words.equal(left, right) }
        }
        return valueOf(session.and(truths))
    }

    private fun applyIndexed(head: SExpr.SList, arguments: List<Value>): Value {
        if (head.headText != "_") smtUnsupported("malformed indexed operator")
        operation = smtSymbol(textOf(head.items.getOrNull(1)))
        val indices = head.items.drop(2).map(::textOf)
        val argument = arguments.singleOrNull() ?: smtUnsupported("'$operation' expects 1 argument")
        return when (operation) {
            "divisible" -> {
                val number = argument as? Scalar ?: smtUnsupported("'divisible' expects an integer")
                Scalar(SExpr.SList(listOf(head, number.expression)), SmtSort.Bool, number.partial)
            }
            "int_to_bv", "int2bv" -> {
                val width = indices.singleOrNull() ?: smtUnsupported("'$operation' expects 1 index")
                truncation(argument, words.parseSortWidth(width))
            }
            else -> valueOf(words.applyIndexedOperator(operation, indices, listOf(wordOf(argument).term)))
        }
    }

    // The word with `argument = word + 2^width·quotient` for some integer quotient.
    private fun truncation(argument: Value, width: Int): Value {
        if (argument.sort != SmtSort.Int) smtUnsupported("'$operation' expects an integer")
        val number = observe(argument).expression
        val word = session.declareConst("", SmtTermSort.BitVector(width))
        val multiple = smtForm("*", smtIntegerLiteral(BIG_ONE shl width), freshNumber(SmtSort.Int))
        state(smtForm("=", number, smtForm("+", sumOf(words.integerValue(word, signed = false)), multiple)))
        return Word(word)
    }

    private fun integerOf(word: Word, signed: Boolean): Value = wordIntegers.getOrPut(word.term.id to signed) {
        observe(Scalar(sumOf(words.integerValue(word.term, signed)), SmtSort.Int))
    }

    private fun sumOf(value: SmtIncrementalBitVectors.WordInteger): SExpr {
        val summands = ArrayList<SExpr>(value.bits.size + 1)
        if (value.constant != BIG_ZERO || value.bits.isEmpty()) summands += smtIntegerLiteral(value.constant)
        for (index in value.bits.indices) {
            step()
            val bit = smtForm("ite", nameOf(value.bits[index]), one, zero)
            summands += smtForm("*", smtIntegerLiteral(value.weights[index]), bit)
        }
        return summands.singleOrNull() ?: smtForm("+", summands)
    }

    // Names the term of [value], so that it is stated once however often it is read. A partial term is stated only
    // where it is reached.
    private fun observe(value: Value): Scalar {
        val scalar = value as? Scalar ?: smtUnsupported("expected a term without words")
        val expression = scalar.expression
        val named = if (scalar.sort == SmtSort.Bool) literalOf(expression) != null else isTrivialSmtValue(expression)
        if (named) return scalar
        val activation = if (scalar.partial) guard else null
        return observations.getOrPut(SmtExpressionIdentity(expression) to activation) {
            val name = if (scalar.sort == SmtSort.Bool) {
                nameOf(session.boolLiteralOf(session.declareConst("", SmtTermSort.Bool)))
            } else {
                freshNumber(scalar.sort)
            }
            state(smtForm("=", name, expression), activation)
            Scalar(name, scalar.sort)
        }
    }

    // The session's Boolean for [value], which a term without one gets here.
    private fun conditionOf(value: Value): SmtTerm {
        if (value.sort != SmtSort.Bool) smtUnsupported("expected a condition for '$operation'")
        return session.boolTermOf(checkNotNull(literalOf(observe(value).expression)))
    }

    private fun valueOf(term: SmtTerm): Value =
        if (term.sort != SmtTermSort.Bool) Word(term)
        else Scalar(nameOf(session.resolveRootLiteral(session.boolLiteralOf(term))), SmtSort.Bool)

    private fun nameOf(literal: Int): SExpr {
        if (literal == session.trueLiteral) return yes
        if (literal == session.falseLiteral) return no
        val variable = Lit.variable(literal)
        val name = SExpr.Atom(booleanNames[variable] ?: "$SMT_BIT_PREFIX$variable")
        return if (Lit.isPositive(literal)) name else smtForm("not", name)
    }

    // The literal that [nameOf] or the script spells as [expression], or null for any other term.
    private fun literalOf(expression: SExpr): Int? {
        val negated = (expression as? SExpr.SList)?.takeIf { it.headText == "not" && it.items.size == 2 }?.items?.get(1)
        val name = smtSymbol(((negated ?: expression) as? SExpr.Atom)?.text ?: return null)
        val literal = if (name.startsWith(SMT_BIT_PREFIX)) Lit.make(name.removePrefix(SMT_BIT_PREFIX).toInt(), true)
        else literals[name] ?: return null
        return if (negated == null) literal else Lit.negate(literal)
    }

    private fun freshNumber(sort: SmtSort): SExpr =
        freshName().also { output += smtForm("declare-const", it, smtSortSyntax(sort)) }

    private fun freshName(): SExpr = SExpr.Atom("$NAME_PREFIX${nextName++}")

    private fun requireOneWidth(operands: List<Word>) {
        if (operands.any { it.sort != operands[0].sort }) smtUnsupported("bitvector width mismatch in '$operation'")
    }

    private fun wordOf(value: Value?): Word = value as? Word ?: smtUnsupported("'$operation' expects a bitvector")

    private fun expressionOf(value: Value): SExpr =
        (value as? Scalar)?.expression ?: smtUnsupported("a bitvector cannot stand where a number or truth value does")

    private fun operatorOf(node: SExpr.SList): String? = node.headText?.let(::smtSymbol)

    private fun textOf(expression: SExpr?): String =
        (expression as? SExpr.Atom)?.text ?: smtUnsupported("expected a symbol")
}
