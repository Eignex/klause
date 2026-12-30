package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl

// Writes a script of numbers and truth values in the terms that the scalar front ends read. They know neither the name
// of a sort nor a qualified symbol, and take a definition with the name of a piece of syntax for that syntax. The
// logarithm has no value at some arguments, so where a definition or a `let` binds one that its body never reads, the
// expansion keeps it. Any other script stays as it is.
internal fun expandSmtScalars(input: SmtReduction, cancellation: ExecutionControl): SmtReduction =
    if (input.original?.hasPartialLog == true || namesSortsOrSyntax(input.commands, cancellation)) {
        SmtScalarExpansion(input, cancellation).expand()
    } else {
        input
    }

private fun namesSortsOrSyntax(commands: List<SExpr>, cancellation: ExecutionControl): Boolean {
    commands.forEachNode({ cancellation.polynomialSourceCheckpoint(1) }) { node ->
        if (node !is SExpr.SList) return@forEachNode
        val head = node.headText
        if (head == "define-sort" || head == "as") return true
        if (head == "define-fun" && node.polynomialName(1) in SYNTAX_NAMES) return true
    }
    return false
}

private val SYNTAX_NAMES = setOf("let", "as", "_", "!")

private class SmtScalarExpansion(private val input: SmtReduction, cancellation: ExecutionControl) :
    SmtTermWalk<SmtScalarExpansion.Term, SmtSort>(cancellation) {
    data class Term(val id: Int, val expression: SExpr, val sort: SmtSort?, val partial: Boolean = false)
    private data class NodeKey(val head: SExpr, val arguments: List<Int>)

    private val sortScope = SmtLibScope(cancellation, allowSolverSymbols = true)
    private val output = ArrayList<SExpr>()
    private val atoms = HashMap<String, Term>()
    private val nodes = HashMap<NodeKey, Term>()
    private val capturedTerms = HashMap<Pair<Int, SmtSort>, Term>()
    private val captures = LinkedHashMap<String, SmtReconstruction>()
    private val usedNames = collectNames(input.commands)
    private var nextTerm = 0
    private var nextName = 0

    fun expand(): SmtReduction {
        for (command in input.commands) {
            step()
            val list = command as? SExpr.SList ?: smtUnsupported("expected SMT command")
            when (val head = list.polynomialHead()) {
                "define-sort" -> sortScope.command(list)
                "declare-const", "declare-fun" -> declare(list)
                "define-fun" -> define(list, sortScope::sourceSort)
                "assert", "minimize", "maximize" -> output += smtForm(head, evaluate(list.items[1]).expression)
                "check-sat-assuming" -> {
                    val terms = (list.items[1] as SExpr.SList).items.map { evaluate(it).expression }
                    output += smtForm(head, SExpr.SList(terms))
                }
                else -> output += list
            }
        }
        return input.copy(commands = output.toList(), privateBindings = input.privateBindings + captures)
    }

    private fun declare(command: SExpr.SList) {
        val spelling = (command.items[1] as SExpr.Atom).text
        val sort = sortScope.sourceSort(command.items.last())
        output += smtForm("declare-const", SExpr.Atom(spelling), smtSortSyntax(sort))
        bindings[command.polynomialName(1)] = SmtBinding(atom(spelling, sort))
    }

    override fun literal(node: SExpr.Atom): Term? = if (isSmtLexicalLiteral(node.text)) atom(node.text) else null

    override fun unbound(node: SExpr.Atom): Term = atom(node.text)

    override fun application(node: SExpr.SList) {
        val head = node.items.first()
        if ((head as? SExpr.Atom)?.text == "as") return qualifiedConstant(node.items[1])
        val identifier = unqualified(head)
        val macro = (identifier as? SExpr.Atom)?.let { visible(it.text)?.macro }
        val arguments = node.items.drop(1)
        if (macro != null) call(macro, arguments) else withOperands(arguments) { push(intern(identifier, it)) }
    }

    private fun qualifiedConstant(selected: SExpr) {
        val name = smtSymbol((selected as SExpr.Atom).text)
        val bound = lookup(name)
        val macro = visible(name)?.macro
        when {
            bound != null -> push(bound)
            macro != null -> callNullary(macro)
            else -> push(atom(name))
        }
    }

    // The identifier without its qualification, spelled without quotes.
    private fun unqualified(identifier: SExpr): SExpr = when {
        identifier is SExpr.Atom -> SExpr.Atom(smtSymbol(identifier.text))
        identifier.headText == "as" -> unqualified((identifier as SExpr.SList).items[1])
        else -> identifier
    }

    override val retainsDomains: Boolean get() = true

    override fun retain(value: Term, arguments: List<Term>): Term {
        val partial = arguments.filter { it.partial }
        if (partial.isEmpty()) return value
        val domains = partial.map { intern(SExpr.Atom("="), listOf(it, it)) }
        return intern(SExpr.Atom("ite"), listOf(intern(SExpr.Atom("and"), domains), value, value))
    }

    override fun callKey(value: Term): Any = value.id

    override fun cacheable(value: Term): Boolean = !value.partial

    // A constant for a shared value keeps the script from growing with its expansion.
    override fun share(value: Term): Term {
        if (value.partial || isTrivialSmtValue(value.expression)) return value
        val sort = value.sort ?: return value
        return capturedTerms.getOrPut(value.id to sort) {
            step()
            val name = freshName()
            output += smtForm("declare-const", SExpr.Atom(name), smtSortSyntax(sort))
            captures[name] = SmtReconstruction.Scalar(name, sort)
            atom(name, sort).also { output += smtForm("assert", smtForm("=", it.expression, value.expression)) }
        }
    }

    private fun freshName(): String = generateSequence {
        step()
        "@klause.value.${nextName++}"
    }.first(usedNames::add)

    private fun atom(text: String, sort: SmtSort? = null): Term {
        val key = if (isSmtLexicalLiteral(text)) "literal:$text" else "symbol:${smtSymbol(text)}"
        return atoms.getOrPut(key) {
            Term(nextTerm++, SExpr.Atom(text), sort ?: sortScope.literalSort(text)
                ?: smtBuiltinResultSort(SExpr.Atom(text), emptyList()))
        }
    }

    private fun intern(head: SExpr, arguments: List<Term>): Term =
        nodes.getOrPut(NodeKey(head, arguments.map { it.id })) {
            poll()
            val sorts = arguments.mapNotNull { it.sort }
            Term(
                nextTerm++,
                SExpr.SList(listOf(head) + arguments.map { it.expression }),
                if (sorts.size == arguments.size) smtBuiltinResultSort(head, sorts) else null,
                (head as? SExpr.Atom)?.text == "log" || arguments.any { it.partial },
            )
        }

    override fun coerce(value: Term, sort: SmtSort): Term =
        if (value.sort == SmtSort.Int && sort == SmtSort.Real) intern(SExpr.Atom("to_real"), listOf(value)) else value

    override fun poll() {
        if (cancellation()) throw PolynomialSourceInterrupted()
    }
}
