package com.eignex.klause.formats.smtlib

internal enum class Sort { BOOL, INT, REAL }

// Scalar command decoding for polynomial formula and quadratic objective capture, keeping
// declaration spelling separate from the symbol identity used in expressions.
internal sealed class SmtScalarCommand {
    class Declaration(val spelling: String, val sort: Sort) : SmtScalarCommand()
    class Definition(
        val spelling: String,
        val parameters: List<String>,
        val sorts: List<Sort>,
        val result: Sort,
        val body: SExpr,
    ) : SmtScalarCommand()
    class Assertion(val term: SExpr) : SmtScalarCommand()
    class Objective(val term: SExpr, val maximize: Boolean) : SmtScalarCommand()
    class Control(val head: String, val syntax: SExpr.SList) : SmtScalarCommand()
}

internal fun scalarCommand(expression: SExpr): SmtScalarCommand {
    val command = expression as? SExpr.SList ?: smtUnsupported("expected a parenthesized command")
    return when (val head = command.polynomialHead()) {
        "declare-const", "declare-fun" -> {
            command.polynomialSize(if (head == "declare-const") 3 else 4)
            if (head == "declare-fun") {
                val args = command.items[2] as? SExpr.SList ?: smtUnsupported("malformed declare-fun arguments")
                if (args.items.isNotEmpty()) smtUnsupported("scalar lowering requires a nullary declaration")
            }
            val sort = polynomialSort(command.polynomialAtom(command.items.lastIndex))
            SmtScalarCommand.Declaration(command.spelling(1), sort)
        }
        "define-fun" -> {
            command.polynomialSize(5)
            val parameters = command.items[2] as? SExpr.SList ?: smtUnsupported("malformed define-fun parameters")
            val names = ArrayList<String>(parameters.items.size)
            val sorts = ArrayList<Sort>(parameters.items.size)
            val seen = HashSet<String>()
            for (parameter in parameters.items) {
                val pair = parameter as? SExpr.SList ?: smtUnsupported("malformed define-fun parameter")
                if (pair.items.size != 2) smtUnsupported("malformed define-fun parameter")
                val name = pair.spelling(0)
                if (!seen.add(smtSymbol(name))) smtUnsupported("duplicate parameter '$name'")
                names += name
                sorts += polynomialSort(pair.polynomialAtom(1))
            }
            SmtScalarCommand.Definition(command.spelling(1), names, sorts, polynomialSort(command.polynomialAtom(3)),
                command.items[4])
        }
        "assert", "minimize", "maximize" -> {
            command.polynomialSize(2)
            if (head == "assert") SmtScalarCommand.Assertion(command.items[1])
            else SmtScalarCommand.Objective(command.items[1], head == "maximize")
        }
        "set-logic", "set-info", "set-option", "check-sat", "check-sat-assuming", "get-model", "get-objectives",
        "exit" -> SmtScalarCommand.Control(head, command)
        else -> smtUnsupported("unsupported command '$head'")
    }
}

private fun SExpr.SList.spelling(index: Int): String {
    polynomialName(index)
    return (items[index] as SExpr.Atom).text
}
