package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.foldTree
import com.eignex.klause.util.postOrder

// Grounding turns shared subterms and array reads into private constants. An equality whose entire
// output occurs only there defines those constants for every valuation of the remaining words.
// Removing it can expose further such definitions. Cycles and repeated slices keep their equations.
internal fun deferSnapshotWordDefinitions(source: SmtReduction, control: ExecutionControl): SmtReduction {
    val widths = HashMap<String, Int>()
    for ((name, recipe) in source.privateBindings) {
        control.polynomialSourceCheckpoint(1)
        val sort = (recipe as? SmtReconstruction.Scalar)?.sort
        if (sort is SmtSort.BitVector) widths[smtSymbol(name)] = sort.width
    }
    if (widths.isEmpty()) return source
    return WordDefinitions(widths, control).reduce(source)
}

internal interface SmtSnapshotWordValues : SmtModelValues {
    val wordResults: MutableMap<SmtSnapshotWordDefinition, String>
}

internal class SmtSnapshotWordDefinition(
    val index: Int,
    val outputs: List<String>,
    val expression: SExpr,
    val inputs: List<String>,
    val difference: SExpr.Atom?,
) {
    var pending = outputs.size
}

private class WordSlice(val definition: SmtSnapshotWordDefinition, val start: Int, val end: Int)

private class WordDefinitions(private val widths: Map<String, Int>, private val control: ExecutionControl) {
    private val words = HashSet<String>()
    private val occurrences = HashMap<String, Int>()
    private val targets = HashMap<String, MutableList<SmtSnapshotWordDefinition>>()
    private val ready = ArrayDeque<SmtSnapshotWordDefinition>()

    private fun step() = control.polynomialSourceCheckpoint(1)

    fun reduce(source: SmtReduction): SmtReduction {
        val declarations = HashMap<String, Int>()
        for ((index, command) in source.commands.withIndex()) {
            step()
            when (command.headText) {
                "push", "pop", "reset", "reset-assertions" -> return source
                "declare-const", "declare-fun" -> {
                    val name = (command as SExpr.SList).polynomialName(1)
                    if (name in widths) declarations[name] = index
                    val sort = command.items.last() as? SExpr.SList
                    if (sort?.headText == "_" && sort.items.getOrNull(1) == SExpr.Atom("BitVec")) words.add(name)
                }
                else -> {
                    listOf(command).forEachAtom(::step) { atom ->
                        val name = smtSymbol(atom.text)
                        if (name in widths) occurrences[name] = (occurrences[name] ?: 0) + 1
                    }
                    if (command.headText == "assert") {
                        relation(index, (command as SExpr.SList).items[1])
                    }
                }
            }
        }
        for ((name, count) in occurrences) {
            step()
            if (count == 1) soleUse(name)
        }
        if (ready.isEmpty()) return source
        val removed = BooleanArray(source.commands.size)
        val slices = HashMap<String, WordSlice>()
        val differences = HashMap<Int, Pair<SExpr.Atom, Int>>()
        while (ready.isNotEmpty()) {
            step()
            val definition = ready.removeFirst()
            if (removed[definition.index]) continue
            removed[definition.index] = true
            var start = 0
            for (name in definition.outputs) {
                step()
                removed[declarations.getValue(name)] = true
                val end = start + widths.getValue(name)
                slices[name] = WordSlice(definition, start, end)
                start = end
            }
            definition.difference?.let { differences[definition.index] = it to start }
            for (name in definition.inputs) {
                step()
                if (name !in widths) continue
                val count = occurrences.getValue(name) - 1
                occurrences[name] = count
                if (count == 1) soleUse(name)
            }
        }
        val recipes = source.privateBindings.toMutableMap()
        for ((name, slice) in slices) {
            step()
            recipes[name] = SmtReconstruction { values -> reconstructWord(slice, slices, values) }
        }
        val commands = buildList {
            for ((index, command) in source.commands.withIndex()) {
                step()
                if (!removed[index]) add(command)
                val (mask, width) = differences[index] ?: continue
                val sort = SmtSort.BitVector(width)
                val zero = smtForm("_", SExpr.Atom("bv0"), SExpr.Atom(width.toString()))
                add(smtForm("declare-const", mask, smtSortSyntax(sort)))
                add(smtForm("assert", smtForm("distinct", mask, zero)))
                recipes[mask.text] = SmtReconstruction.Scalar(mask.text, sort)
            }
        }
        return source.copy(commands = commands, privateBindings = recipes)
    }

    private fun soleUse(name: String) {
        for (definition in targets[name].orEmpty()) {
            step()
            if (--definition.pending == 0) ready.addLast(definition)
        }
    }

    private fun relation(index: Int, assertion: SExpr) {
        var term = assertion
        var different = false
        while (term is SExpr.SList) {
            step()
            val args = term.items
            when (term.headText) {
                "not" -> {
                    if (args.size != 2) return
                    different = !different
                    term = args[1]
                }
                "=", "distinct" -> {
                    if (args.size != 3) return
                    if (term.headText == "distinct") different = !different
                    val left = (args[1] as? SExpr.Atom)?.text?.toBooleanStrictOrNull()
                    val right = (args[2] as? SExpr.Atom)?.text?.toBooleanStrictOrNull()
                    term = when {
                        left != null -> {
                            if (!left) different = !different
                            args[2]
                        }
                        right != null -> {
                            if (!right) different = !different
                            args[1]
                        }
                        else -> {
                            val mask = if (different) SExpr.Atom("@klause.difference.$index") else null
                            candidate(index, args[1], args[2], mask)
                            candidate(index, args[2], args[1], mask)
                            return
                        }
                    }
                }
                else -> return
            }
        }
    }

    private fun candidate(index: Int, target: SExpr, expression: SExpr, mask: SExpr.Atom?) {
        val outputs = ArrayList<String>()
        val work = ArrayDeque<SExpr>()
        work.addLast(target)
        while (work.isNotEmpty()) {
            step()
            when (val term = work.removeLast()) {
                is SExpr.Atom -> {
                    val name = smtSymbol(term.text)
                    if (name !in widths || name !in words) return
                    outputs.add(name)
                }
                is SExpr.SList -> {
                    if (term.headText != "concat" || term.items.size != 3) return
                    work.addLast(term.items[2])
                    work.addLast(term.items[1])
                }
            }
        }
        // Only total word operations can move from an assertion to a reconstruction recipe.
        val inputs = ArrayList<String>()
        work.addLast(expression)
        while (work.isNotEmpty()) {
            step()
            when (val term = work.removeLast()) {
                is SExpr.Atom -> if (!term.text.startsWith("#b") && !term.text.startsWith("#x")) {
                    val name = smtSymbol(term.text)
                    if (name !in words) return
                    inputs.add(name)
                }
                is SExpr.SList -> {
                    val op = term.headText ?: return
                    if (op == "_") {
                        val numeral = term.items.getOrNull(1) as? SExpr.Atom ?: return
                        if (!numeral.text.startsWith("bv")) return
                        continue
                    }
                    if (op != "concat" && SMT_WORD_OPERATORS[op]?.predicate != false) return
                    for (i in 1 until term.items.size) {
                        step()
                        work.addLast(term.items[i])
                    }
                }
            }
        }
        // For each input word, XOR is a bijection from nonzero masks to all distinct outputs.
        // One mask spans the concatenation so any subset of its slices may stay equal.
        val result = if (mask == null) expression else smtForm("bvxor", expression, mask)
        val definition = SmtSnapshotWordDefinition(index, outputs, result, inputs, mask)
        for (name in outputs) {
            step()
            targets.getOrPut(name) { ArrayList() }.add(definition)
        }
    }
}

private fun reconstructWord(
    slice: WordSlice,
    slices: Map<String, WordSlice>,
    values: SmtModelValues,
): SmtValue.BitVector {
    val results = (values as? SmtSnapshotWordValues)?.wordResults ?: HashMap()
    fun step() = values.checkpoint()
    fun read(name: String): String {
        val part = slices[name] ?: return (values.value(name) as SmtValue.BitVector).bits
        return results.getValue(part.definition).substring(part.start, part.end)
    }
    val result = results.postOrder(slice.definition, ::step, { definition ->
        definition.inputs.mapNotNull { slices[it]?.definition }
    }) { definition, _ ->
        val word = foldTree<SExpr, SmtBitVectorValue.Bits>(definition.expression, ::step, { term ->
            if (term is SExpr.SList && term.headText != "_") term.items.drop(1) else emptyList()
        }) { term, operands ->
            val bits = when (term) {
                is SExpr.Atom -> when {
                    term.text.startsWith("#b") -> term.text.drop(2)
                    term.text.startsWith("#x") -> smtHexadecimalBits(term.text.drop(2), ::step)
                    else -> read(smtSymbol(term.text))
                }
                is SExpr.SList -> {
                    val op = term.polynomialHead()
                    if (op != "_") {
                        return@foldTree evaluateSmtBitVector(op, emptyList(), operands, values::checkpoint)
                            as SmtBitVectorValue.Bits
                    }
                    checkNotNull(smtBitVectorNumeralBits(term.polynomialAtom(1).drop(2),
                        term.polynomialAtom(2).toInt(), ::step))
                }
            }
            SmtBitVectorValue.Bits(bits.reversed().map { it == '1' })
        }
        word.bits.asReversed().joinToString("") { if (it) "1" else "0" }
    }
    return SmtValue.BitVector(result.substring(slice.start, slice.end))
}
