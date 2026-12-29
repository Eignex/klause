package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.solver.source.ColumnBlocks
import com.eignex.klause.solver.source.ColumnBlocks.Companion.NO_BLOCK
import com.eignex.klause.solver.source.SourceColumns
import com.eignex.klause.util.ExecutionControl
import kotlin.coroutines.cancellation.CancellationException

private const val SEVERAL_BLOCKS = -2

// The commands a session replays, free of annotations, or null when nothing constrains it.
internal fun interface SmtSessionScript {
    fun commands(stop: ExecutionControl): List<SExpr>?
}

internal fun smtSessionScript(commands: List<SExpr>): SmtSessionScript =
    SmtSessionScript { stop -> normalizeSmtSourceCommands(commands, SmtLibScope(stop), stop) }

// The columns of the lowered problem that hold a declared constant, by its name.
internal class SmtSessionColumns(
    val bools: Map<String, Int>,
    val ints: Map<String, Int>,
    val reals: Map<String, Int>,
    wordsOf: () -> Map<String, IntArray>,
    applicationsOf: () -> Map<String, List<SmtApplicationColumns>> = { emptyMap() },
) {
    // The Boolean columns of the bits of a bit-vector constant, the least significant bit first. A bit without a column
    // has a negative id.
    val words: Map<String, IntArray> by lazy(wordsOf)

    // The applications of the declared functions over numbers, which tell the results at the constants of a model.
    val applications: Map<String, List<SmtApplicationColumns>> by lazy(applicationsOf)

    // The part of each block, whose columns are numbered by their place in it. A block has no cost of its own, so any
    // results a completion gives the functions serve it, and it leaves their applications out.
    fun restrictedTo(blocks: List<SourceColumns>): List<SmtSessionColumns> {
        val blockBools = bools.within(blocks.map { it.bools })
        val blockInts = ints.within(blocks.map { it.ints })
        val blockReals = reals.within(blocks.map { it.reals })
        val blockWords = words.wordsWithin(blocks.map { it.bools })
        return blocks.indices.map { block ->
            SmtSessionColumns(blockBools[block], blockInts[block], blockReals[block], { blockWords[block] })
        }
    }

    private fun Map<String, Int>.within(blocks: List<IntArray>): List<Map<String, Int>> {
        val held = ColumnBlocks((values.maxOrNull() ?: -1) + 1, blocks)
        val parts = blocks.map { HashMap<String, Int>() }
        for ((name, column) in this) {
            val owner = held.owners[column]
            if (owner != NO_BLOCK) parts[owner][name] = held.places[column]
        }
        return parts
    }

    // A word whose bits lie in several blocks belongs to none, so a conjunct that reads it can still go to the block of
    // its other constants.
    private fun Map<String, IntArray>.wordsWithin(blocks: List<IntArray>): List<Map<String, IntArray>> {
        val held = ColumnBlocks((values.maxOfOrNull { it.max() } ?: -1) + 1, blocks)
        val parts = blocks.map { HashMap<String, IntArray>() }
        for ((name, bits) in this) {
            val owner = bits.fold(NO_BLOCK) { block, column ->
                if (column < 0) block else commonBlock(block, held.owners[column])
            }
            if (owner < 0) continue
            parts[owner][name] = IntArray(bits.size) { bit ->
                val column = bits[bit]
                if (column >= 0 && held.owners[column] == owner) held.places[column] else -1
            }
        }
        return parts
    }
}

private fun commonBlock(block: Int, other: Int): Int = when {
    other == NO_BLOCK || other == block -> block
    block == NO_BLOCK -> other
    else -> SEVERAL_BLOCKS
}

// The parts of this script that constrain independent blocks of its columns, null for a block without one. One pass
// finds them all, so [stop] is the limit of the solve and not of one block. No block gets a part when it interrupts
// that pass, or when a session cannot hold the script.
//
// Leaving a conjunct out is sound for both verdicts. A refutation of the conjuncts that remain refutes the script, and
// so the whole problem the blocks compose. A model of them is completed and checked against the block's own problem.
// So a conjunct over several blocks is left out, and so is one that names no column, which no block can claim.
internal fun SmtSessionScript.dividedInto(blocks: List<SmtSessionColumns>, stop: ExecutionControl): List<List<SExpr>?> {
    val parts = try {
        commands(stop)?.let { SmtConjunctDivision(blocks, stop).divide(it) }
    } catch (_: UnsupportedSmtException) {
        null
    } catch (_: PolynomialSourceInterrupted) {
        null
    } catch (_: CancellationException) {
        null
    }
    return parts ?: blocks.map { null }
}

// A name a term can read: a command of the script, or a binding of a let around the conjuncts of an assertion. It knows
// the block its columns lie in and the names its own definition reads.
private class SmtScriptSymbol(
    // The place among the commands, or among the bindings of the let.
    val position: Int,
    val syntax: SExpr,
    val reach: SmtTermReach,
    val scope: SmtConjunctScope? = null,
) {
    var expanded = false
}

// The names a term reads and the block their columns lie in.
private class SmtTermReach(block: Int = NO_BLOCK) {
    val symbols = HashSet<SmtScriptSymbol>()
    var block = block
        private set

    fun add(symbol: SmtScriptSymbol) {
        symbols.add(symbol)
        block = commonBlock(block, symbol.reach.block)
    }
}

// A let around conjuncts, entered after [entry] conjuncts of the script were placed.
private class SmtConjunctScope(val entry: Int, val names: List<String>) {
    // What each name meant outside.
    val hidden = ArrayList<SmtScriptSymbol?>(names.size)
    val readers = LinkedHashMap<SmtBlockPart, ArrayList<SmtScriptSymbol>>()
}

// The commands of one block. Conjuncts of the assertion at hand wait until the lets around them end.
private class SmtBlockPart {
    private class Conjunct(val order: Int, val term: SExpr)

    val commands = ArrayList<SExpr>()
    val known = HashSet<SmtScriptSymbol>()
    private val waiting = ArrayDeque<Conjunct>()
    private var constrained = false

    val script: List<SExpr>? get() = commands.takeIf { constrained }

    // Whether this is the first conjunct the block gets from the assertion at hand.
    fun add(order: Int, term: SExpr): Boolean {
        waiting.addLast(Conjunct(order, term))
        return waiting.size == 1
    }

    // Puts the conjuncts placed from [entry] on under one let.
    fun bind(entry: Int, bindings: List<SExpr>) {
        val bound = ArrayList<SExpr>()
        while (waiting.isNotEmpty() && waiting.last().order >= entry) bound.add(waiting.removeLast().term)
        bound.reverse()
        val body = bound.singleOrNull() ?: smtForm("and", bound)
        waiting.addLast(Conjunct(entry, smtForm("let", SExpr.SList(bindings), body)))
    }

    fun close() {
        while (waiting.isNotEmpty()) commands.add(smtForm("assert", waiting.removeFirst().term))
        constrained = true
    }
}

// Takes assertions apart where the lowering does, at `and` and below `let`, so that blocks the lowering separates are
// separate here too. The reach of each name is known where it is read, so no definition is walked again for its uses. A
// variable that only a pattern binds counts as the constant it hides, which at worst leaves a conjunct out.
private class SmtConjunctDivision(
    blocks: List<SmtSessionColumns>,
    stop: ExecutionControl,
) : SmtTermWalk<Unit, Unit>(stop) {
    private sealed interface Step {
        class Visit(val term: SExpr) : Step
        class Leave(val scope: SmtConjunctScope) : Step
    }

    private val parts = blocks.map { SmtBlockPart() }
    private val columnBlocks = HashMap<String, Int>()
    private val symbols = HashMap<String, SmtScriptSymbol>()
    private var reach = SmtTermReach()
    private var placed = 0

    // How many names the open lets hide.
    private var hiding = 0

    init {
        for ((block, columns) in blocks.withIndex()) {
            for (names in listOf(columns.bools, columns.ints, columns.reals, columns.words)) {
                for (name in names.keys) columnBlocks[smtSymbol(name)] = block
            }
        }
    }

    fun divide(commands: List<SExpr>): List<List<SExpr>?> {
        for ((position, command) in commands.withIndex()) {
            step()
            val items = (command as? SExpr.SList)?.items.orEmpty()
            when (command.headText?.let(::smtSymbol)) {
                // An objective constrains nothing, and a block asked for a plain solution has no part in it.
                in SMT_CONTROL_COMMANDS, "minimize", "maximize" -> Unit
                "declare-const", "declare-fun" -> {
                    val name = symbolName(items[1])
                    symbols[name] =
                        SmtScriptSymbol(position, command, SmtTermReach(columnBlocks[name] ?: NO_BLOCK))
                }
                "define-fun" -> {
                    val parameters = (items[2] as SExpr.SList).items.map { symbolName((it as SExpr.SList).items[0]) }
                    val read = reachOf(items[4], parameters)
                    symbols[symbolName(items[1])] = SmtScriptSymbol(position, command, read)
                }
                "assert" -> assign(items[1])
                // Sorts and the logic, and any command a session declines the script for.
                else -> for (part in parts) part.commands.add(command)
            }
        }
        return parts.map { it.script }
    }

    private fun symbolName(atom: SExpr): String = smtSymbol((atom as SExpr.Atom).text)

    private fun assign(assertion: SExpr) {
        val constrained = ArrayList<SmtBlockPart>()
        val work = ArrayDeque<Step>()
        work.addLast(Step.Visit(assertion))
        while (work.isNotEmpty()) {
            step()
            val term = when (val next = work.removeLast()) {
                is Step.Leave -> {
                    leave(next.scope)
                    continue
                }
                is Step.Visit -> next.term
            }
            if (term is SExpr.SList && term.headText == "and") {
                for (index in term.items.lastIndex downTo 1) work.addLast(Step.Visit(term.items[index]))
                continue
            }
            if (term is SExpr.SList && term.headText == "let") {
                work.addLast(Step.Leave(enter(term)))
                work.addLast(Step.Visit(term.items[2]))
                continue
            }
            val read = reachOf(term)
            if (read.block >= 0) {
                val part = parts[read.block]
                supply(part, read)
                if (part.add(placed++, term)) constrained.add(part)
            } else if (read.block == SEVERAL_BLOCKS && term is SExpr.Atom) {
                // A name bound to a conjunction. Its term keeps its meaning here only while no let hides a name, and
                // asserting it a second time would add nothing.
                val bound = symbols[symbolName(term)] ?: continue
                if (bound.scope == null || bound.expanded || hiding > 0) continue
                bound.expanded = true
                work.addLast(Step.Visit((bound.syntax as SExpr.SList).items[1]))
            }
        }
        for (part in constrained) part.close()
    }

    private fun enter(let: SExpr.SList): SmtConjunctScope {
        val bindings = (let.items[1] as SExpr.SList).items
        val scope = SmtConjunctScope(placed, bindings.map { symbolName((it as SExpr.SList).items[0]) })
        // The values of a let do not see its names.
        val bound = bindings.mapIndexed { position, binding ->
            SmtScriptSymbol(position, binding, reachOf((binding as SExpr.SList).items[1]), scope)
        }
        for ((index, name) in scope.names.withIndex()) {
            val outer = symbols.put(name, bound[index])
            if (outer != null) hiding++
            scope.hidden.add(outer)
        }
        return scope
    }

    private fun leave(scope: SmtConjunctScope) {
        for ((part, read) in scope.readers) {
            read.sortBy { it.position }
            part.bind(scope.entry, read.map { it.syntax })
        }
        for ((index, name) in scope.names.withIndex()) {
            val outer = scope.hidden[index]
            if (outer == null) {
                symbols.remove(name)
            } else {
                symbols[name] = outer
                hiding--
            }
        }
    }

    // Gives [part] every name the term of [read] depends on.
    private fun supply(part: SmtBlockPart, read: SmtTermReach) {
        val missing = ArrayList<SmtScriptSymbol>()
        val pending = ArrayDeque(read.symbols)
        while (pending.isNotEmpty()) {
            step()
            val symbol = pending.removeLast()
            if (!part.known.add(symbol)) continue
            if (symbol.scope == null) missing.add(symbol)
            else symbol.scope.readers.getOrPut(part) { ArrayList() }.add(symbol)
            pending.addAll(symbol.reach.symbols)
        }
        // Script order declares every name before the definitions that read it.
        missing.sortBy { it.position }
        missing.mapTo(part.commands) { it.syntax }
    }

    private fun reachOf(term: SExpr, parameters: List<String> = emptyList()): SmtTermReach {
        reach = SmtTermReach()
        evaluate(term, locals = parameters.associateWith { })
        return reach
    }

    private fun read(name: String) {
        symbols[name]?.let(reach::add)
    }

    override fun literal(node: SExpr.Atom): Unit? = if (isSmtLexicalLiteral(node.text)) Unit else null

    override fun unbound(node: SExpr.Atom) = read(smtSymbol(node.text))

    override fun application(node: SExpr.SList) {
        val operands = when (val head = node.headText) {
            null -> node.items
            // An indexed identifier names an operator or a literal, and a qualified one is followed by its sort.
            "_" -> emptyList()
            "as" -> node.items.subList(1, 2)
            else -> {
                read(smtSymbol(head))
                node.items.subList(1, node.items.size)
            }
        }
        withOperands(operands) { push(Unit) }
    }
}
