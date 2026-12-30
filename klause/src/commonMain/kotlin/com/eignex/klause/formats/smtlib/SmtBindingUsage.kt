package com.eignex.klause.formats.smtlib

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
                    val name = smtSymbol(node.text)
                    active[name]?.lastOrNull()?.let { it.uses++ }
                }
                is SExpr.SList -> {
                    val head = node.headText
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
                                names += smtSymbol(atom.text)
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
                                    is SExpr.Atom -> listOf(smtSymbol(pattern.text))
                                    is SExpr.SList -> pattern.items.drop(1).mapNotNull {
                                        (it as? SExpr.Atom)?.text?.let(::smtSymbol)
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
        val head = expression.headText
        when {
            head == "_" && expression.items.size == 3 -> {
                val numeral = (expression.items[1] as? SExpr.Atom)?.text?.let(::smtSymbol)
                numeral != null && numeral.startsWith("bv") && numeral.length > 2 &&
                    numeral.drop(2).all { it in '0'..'9' }
            }
            head == "-" && expression.items.size == 2 -> expression.items[1] is SExpr.Atom
            else -> false
        }
    }
}

internal fun smtSortContainsAnyNamed(root: SmtSort, names: Set<String>, step: () -> Unit): Boolean =
    names.isNotEmpty() && root.anyPart(step) {
        it is SmtSort.Uninterpreted && smtSymbol(it.name) in names
    }

private inline fun SmtSort.anyPart(step: () -> Unit, holds: (SmtSort) -> Boolean): Boolean {
    val pending = ArrayDeque<SmtSort>()
    pending.addLast(this)
    while (pending.isNotEmpty()) {
        step()
        val sort = pending.removeLast()
        if (holds(sort)) return true
        pending.addAll(sort.children())
    }
    return false
}
