package com.eignex.klause.formats.smtlib

import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times

internal class SmtBindingUsage(
    val sharedParams: BooleanArray,
    private val sharedLets: Map<SmtExpressionIdentity, BooleanArray>,
) {
    fun sharedLetBindings(letNode: SExpr.SList): BooleanArray? = sharedLets[SmtExpressionIdentity(letNode)]

    companion object {
        val EMPTY = SmtBindingUsage(BooleanArray(0), emptyMap())
    }
}

private class BindingUseCounter(var uses: Int = 0)

private sealed interface BindingUsageFrame {
    data class Visit(val expression: SExpr) : BindingUsageFrame
    data class Bind(val names: List<String>, val counters: List<BindingUseCounter>) : BindingUsageFrame
    data class Unbind(
        val names: List<String>,
        val letNode: SExpr.SList?,
        val counters: List<BindingUseCounter>,
    ) : BindingUsageFrame
}

internal fun analyzeSmtBindingUsage(
    root: SExpr,
    parameters: List<String> = emptyList(),
    step: () -> Unit,
): SmtBindingUsage {
    val active = HashMap<String, ArrayDeque<BindingUseCounter>>()
    val paramCounters = List(parameters.size) { BindingUseCounter() }
    for (index in parameters.indices) {
        active.getOrPut(parameters[index]) { ArrayDeque() }.addLast(paramCounters[index])
    }
    val sharedLets = HashMap<SmtExpressionIdentity, BooleanArray>()
    val work = ArrayDeque<BindingUsageFrame>()
    work.addLast(BindingUsageFrame.Visit(root))
    while (work.isNotEmpty()) {
        step()
        when (val frame = work.removeLast()) {
            is BindingUsageFrame.Bind -> {
                for (index in frame.names.indices) {
                    active.getOrPut(frame.names[index]) { ArrayDeque() }.addLast(frame.counters[index])
                }
            }
            is BindingUsageFrame.Unbind -> {
                for (index in frame.names.lastIndex downTo 0) {
                    val stack = active[frame.names[index]] ?: continue
                    if (stack.isNotEmpty()) stack.removeLast()
                    if (stack.isEmpty()) active.remove(frame.names[index])
                }
                val letNode = frame.letNode
                if (letNode != null && frame.counters.any { it.uses >= 2 }) {
                    sharedLets[SmtExpressionIdentity(letNode)] = BooleanArray(frame.counters.size) {
                        frame.counters[it].uses >= 2
                    }
                }
            }
            is BindingUsageFrame.Visit -> when (val node = frame.expression) {
                is SExpr.Atom -> {
                    val name = polynomialSymbol(node.text)
                    active[name]?.lastOrNull()?.let { it.uses++ }
                }
                is SExpr.SList -> {
                    val head = (node.items.firstOrNull() as? SExpr.Atom)?.text
                    when {
                        head == "let" && node.items.size == 3 && node.items[1] is SExpr.SList -> {
                            val pairs = (node.items[1] as SExpr.SList).items
                            val names = ArrayList<String>(pairs.size)
                            val counters = ArrayList<BindingUseCounter>(pairs.size)
                            val values = ArrayList<SExpr>(pairs.size)
                            for (pair in pairs) {
                                val list = pair as? SExpr.SList ?: continue
                                if (list.items.size != 2) continue
                                val atom = list.items[0] as? SExpr.Atom ?: continue
                                names += polynomialSymbol(atom.text)
                                counters += BindingUseCounter()
                                values += list.items[1]
                            }
                            work.addLast(BindingUsageFrame.Unbind(names, node, counters))
                            work.addLast(BindingUsageFrame.Visit(node.items[2]))
                            work.addLast(BindingUsageFrame.Bind(names, counters))
                            for (index in values.lastIndex downTo 0) {
                                work.addLast(BindingUsageFrame.Visit(values[index]))
                            }
                        }
                        head == "match" && node.items.size == 3 && node.items[2] is SExpr.SList -> {
                            val cases = (node.items[2] as SExpr.SList).items
                            for (index in cases.lastIndex downTo 0) {
                                val case = cases[index] as? SExpr.SList ?: continue
                                if (case.items.size != 2) continue
                                val patternVars = when (val pattern = case.items[0]) {
                                    is SExpr.Atom -> listOf(polynomialSymbol(pattern.text))
                                    is SExpr.SList -> pattern.items.drop(1).mapNotNull {
                                        (it as? SExpr.Atom)?.text?.let(::polynomialSymbol)
                                    }
                                }
                                if (patternVars.isEmpty()) {
                                    work.addLast(BindingUsageFrame.Visit(case.items[1]))
                                } else {
                                    val shadows = List(patternVars.size) { BindingUseCounter() }
                                    work.addLast(BindingUsageFrame.Unbind(patternVars, null, shadows))
                                    work.addLast(BindingUsageFrame.Visit(case.items[1]))
                                    work.addLast(BindingUsageFrame.Bind(patternVars, shadows))
                                }
                            }
                            work.addLast(BindingUsageFrame.Visit(node.items[1]))
                        }
                        head == "!" && node.items.size >= 2 -> work.addLast(BindingUsageFrame.Visit(node.items[1]))
                        head == "as" && node.items.size == 3 -> work.addLast(BindingUsageFrame.Visit(node.items[1]))
                        head == "_" -> Unit
                        else -> {
                            for (index in node.items.lastIndex downTo 1) {
                                work.addLast(BindingUsageFrame.Visit(node.items[index]))
                            }
                        }
                    }
                }
            }
        }
    }
    return SmtBindingUsage(
        BooleanArray(parameters.size) { paramCounters[it].uses >= 2 },
        sharedLets,
    )
}

internal fun isTrivialSmtValue(expression: SExpr): Boolean = when (expression) {
    is SExpr.Atom -> true
    is SExpr.SList -> {
        val head = (expression.items.firstOrNull() as? SExpr.Atom)?.text
        when {
            head == "_" && expression.items.size == 3 -> {
                val numeral = (expression.items[1] as? SExpr.Atom)?.text?.let(::polynomialSymbol)
                numeral != null && numeral.startsWith("bv") && numeral.length > 2 &&
                    numeral.drop(2).all { it in '0'..'9' }
            }
            head == "-" && expression.items.size == 2 -> expression.items[1] is SExpr.Atom
            else -> false
        }
    }
}

internal fun smtLiteralKey(expression: SExpr): String? = when (expression) {
    is SExpr.Atom -> {
        val text = expression.text
        when {
            text == "true" || text == "false" -> "bool:$text"
            text.startsWith("#b") && text.length > 2 && text.drop(2).all { it == '0' || it == '1' } ->
                "bv:${text.length - 2}:${parseUnsignedBase(text.drop(2), 2)}"
            text.startsWith("#x") && text.length > 2 && text.drop(2).all { it.digitToIntOrNull(16) != null } ->
                "bv:${(text.length - 2) * 4}:${parseUnsignedBase(text.drop(2), 16)}"
            text.isNotEmpty() && text.all { it in '0'..'9' } ->
                "int:${parseBigInt(text)}"
            else -> null
        }
    }
    is SExpr.SList -> {
        val head = (expression.items.firstOrNull() as? SExpr.Atom)?.text
        when {
            head == "_" && expression.items.size == 3 -> {
                val numeral = (expression.items[1] as? SExpr.Atom)?.text?.let(::polynomialSymbol)
                val width = (expression.items[2] as? SExpr.Atom)?.text?.toIntOrNull()
                if (numeral != null && width != null && width > 0 && numeral.startsWith("bv") &&
                    numeral.length > 2 && numeral.drop(2).all { it in '0'..'9' }
                ) {
                    "bv:$width:${parseBigInt(numeral.drop(2))}"
                } else null
            }
            head == "-" && expression.items.size == 2 -> {
                val inner = (expression.items[1] as? SExpr.Atom)?.text
                if (inner != null && inner.isNotEmpty() && inner.all { it in '0'..'9' }) {
                    val value = parseBigInt(inner)
                    if (value == BIG_ZERO) "int:0" else "int:-$value"
                } else null
            }
            else -> null
        }
    }
}

private fun parseUnsignedBase(digits: String, radix: Int): BigInt {
    var acc = BIG_ZERO
    val base = bigIntOf(radix.toLong())
    for (ch in digits) {
        acc = acc * base + bigIntOf(ch.digitToInt(radix).toLong())
    }
    return acc
}

internal fun smtSortContainsArray(root: SmtSort, step: () -> Unit): Boolean {
    val pending = ArrayDeque<SmtSort>()
    pending.addLast(root)
    while (pending.isNotEmpty()) {
        step()
        when (val sort = pending.removeLast()) {
            is SmtSort.Array -> return true
            is SmtSort.Uninterpreted -> for (arg in sort.arguments) pending.addLast(arg)
            else -> Unit
        }
    }
    return false
}

internal fun smtSortContainsAnyNamed(root: SmtSort, names: Set<String>, step: () -> Unit): Boolean {
    if (names.isEmpty()) return false
    val pending = ArrayDeque<SmtSort>()
    pending.addLast(root)
    while (pending.isNotEmpty()) {
        step()
        when (val sort = pending.removeLast()) {
            is SmtSort.Array -> {
                pending.addLast(sort.index)
                pending.addLast(sort.element)
            }
            is SmtSort.Uninterpreted -> {
                if (polynomialSymbol(sort.name) in names) return true
                for (arg in sort.arguments) pending.addLast(arg)
            }
            else -> Unit
        }
    }
    return false
}
