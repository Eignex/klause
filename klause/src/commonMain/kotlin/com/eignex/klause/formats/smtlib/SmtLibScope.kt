package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.foldTree
import com.eignex.util.runtime.identityHash

internal class SmtExpressionIdentity(val expression: SExpr) {
    override fun equals(other: Any?): Boolean = other is SmtExpressionIdentity && expression === other.expression
    override fun hashCode(): Int = identityHash(expression)
}

internal class SmtLibScope(
    private val cancellation: ExecutionControl,
    private val allowSolverSymbols: Boolean = false,
    private val retainTerms: Boolean = false,
    private val retainDeclarations: Boolean = retainTerms,
    private val trackUndo: Boolean = false,
) {
    internal class ScopeMark(
        val undoSize: Int,
        val objectiveSeen: Boolean,
        val querySeen: Boolean,
        val exited: Boolean,
        val symbolIdentity: Int,
        val sortParameterIdentity: Int,
        val hasArraySortTerm: Boolean,
        val hasPartialLog: Boolean,
        val hasRealFunction: Boolean,
        val logicTheories: SmtLogicTheories,
    )
    private sealed interface UndoEntry {
        class Global(val name: String, val previous: Signature?) : UndoEntry
        class SortParameter(val name: String) : UndoEntry
        class FreeSort(val name: String) : UndoEntry
        class SortAliasEntry(val name: String) : UndoEntry
        class Datatype(val names: List<String>) : UndoEntry
    }
    private class Signature(val parameters: List<SmtSort>, val result: SmtSort, val identity: Int)
    private sealed interface Frame {
        class Evaluate(var expression: SExpr) : Frame
        class Combine(val head: String, val count: Int, val signature: Signature?,
            val qualification: SmtSort? = null, val indexed: SExpr.SList? = null,
            val tester: Boolean = false) : Frame
        class Let(val names: List<String>, val body: SExpr) : Frame

        // Reuse the evaluation cursor across a single binding's value and body while
        // the continuation keeps the enclosing scope active until the binding value completes.
        class SingleLet(val name: String, val body: SExpr, val cursor: Evaluate) : Frame
        class PopSingleLocal(val name: String) : Frame
        class PushLocals(val names: List<String>, val nodes: List<Int>) : Frame
        class PopLocals(val names: List<String>) : Frame
        class Match(val cases: SExpr) : Frame
        class MatchResult(val scrutinee: Int, val cases: List<SmtDatatypeCase>) : Frame
        class Record(val expression: SExpr) : Frame
    }
    private val globals = HashMap<String, Signature>()
    private val globalSortParameters = LinkedHashSet<String>()
    val sortParameters: Set<String> get() = globalSortParameters.toSet()
    private val typedSymbols = ArrayList<SmtTypedSymbol>()
    val symbols: List<SmtTypedSymbol> get() = typedSymbols.toList()
    private val sourceObligations = ArrayList<Pair<String, Int>>()
    val obligations: List<Pair<String, Int>> get() = sourceObligations.toList()
    private val freeSorts = HashMap<String, Int>()
    private val freeSortNames = HashMap<String, String>()
    val datatypes = SmtDatatypes(cancellation)
    private data class SortAlias(val parameters: List<String>, val body: SmtSort)
    private val sortAliases = HashMap<String, SortAlias>()
    private var sortParameterIdentity = 0
    private val originalDeclarations = ArrayList<SmtSourceDeclaration>()
    val declarations: List<SmtSourceDeclaration> get() = originalDeclarations.toList()
    private val undoLog = ArrayList<UndoEntry>()
    private val nodeSorts = ArrayList<SmtSort>()
    private val nodes = ArrayList<SmtTypedTerm>()
    private val interned = HashMap<SmtTypedTerm, Int>()
    private val assertionNodes = ArrayList<Int>()
    private var symbolIdentity = 0
    private var logicTheories = SmtLogicTheories.ALL
    var hasArraySortTerm: Boolean = false
        private set
    var hasPartialLog: Boolean = false
        private set
    var hasRealFunction: Boolean = false
        private set
    val terms: List<SmtTypedTerm> get() = nodes.toList()
    val assertions: List<Int> get() = assertionNodes.toList()

    private fun nodeSort(id: Int): SmtSort = if (retainTerms) nodes[id].sort else nodeSorts[id]

    private fun recordGlobal(name: String, signature: Signature) {
        val previous = globals.put(name, signature)
        if (trackUndo) undoLog += UndoEntry.Global(name, previous)
    }

    internal fun hasGlobal(name: String): Boolean = name in globals

    internal fun clearObjectiveSeen() {
        objectiveSeen = false
    }

    internal fun mark(): ScopeMark {
        check(trackUndo) { "scope mark requires undo tracking" }
        return ScopeMark(
            undoLog.size,
            objectiveSeen,
            querySeen,
            exited,
            symbolIdentity,
            sortParameterIdentity,
            hasArraySortTerm,
            hasPartialLog,
            hasRealFunction,
            logicTheories,
        )
    }

    internal fun rollback(mark: ScopeMark) {
        check(trackUndo) { "scope rollback requires undo tracking" }
        for (index in undoLog.lastIndex downTo mark.undoSize) {
            when (val entry = undoLog.removeAt(index)) {
                is UndoEntry.Global -> {
                    if (entry.previous == null) globals.remove(entry.name) else globals[entry.name] = entry.previous
                }
                is UndoEntry.SortParameter -> globalSortParameters.remove(entry.name)
                is UndoEntry.FreeSort -> {
                    freeSorts.remove(entry.name)
                    freeSortNames.remove(entry.name)
                }
                is UndoEntry.SortAliasEntry -> sortAliases.remove(entry.name)
                is UndoEntry.Datatype -> datatypes.removeDeclared(entry.names)
            }
        }
        objectiveSeen = mark.objectiveSeen
        querySeen = mark.querySeen
        exited = mark.exited
        symbolIdentity = mark.symbolIdentity
        sortParameterIdentity = mark.sortParameterIdentity
        hasArraySortTerm = mark.hasArraySortTerm
        hasPartialLog = mark.hasPartialLog
        hasRealFunction = mark.hasRealFunction
        logicTheories = mark.logicTheories
    }

    private fun term(
        operator: String,
        arguments: List<Int>,
        sort: SmtSort,
        datatype: SmtTypedDatatypeOperator? = null,
    ): Int {
        sort.checkpointStructure(cancellation)
        if (!hasArraySortTerm && smtSortContainsArray(sort) { cancellation.polynomialSourceCheckpoint(1) }) {
            hasArraySortTerm = true
        }
        if (datatype == null && operator == "log") hasPartialLog = true
        if (!hasRealFunction && operator in smtRealFunctionOperators) hasRealFunction = true
        if (!retainTerms) {
            cancellation.polynomialSourceCheckpoint(1)
            nodeSorts.add(sort)
            return nodeSorts.lastIndex
        }
        val node = SmtTypedTerm(operator, arguments, sort, datatype)
        return interned.getOrPut(node) {
            cancellation.polynomialSourceCheckpoint(1)
            nodes.add(node)
            nodes.lastIndex
        }
    }

    private var objectiveSeen = false

    private fun datatypeTerm(operator: SmtDatatypeOperator, arguments: List<Int>): Int {
        val constructor = operator.instance.constructors[operator.constructor]
        val name = operator.selector?.let { constructor.fields[it].name } ?: constructor.name
        val head = if (arguments.isEmpty()) "datatype:${polynomialSymbol(name)}" else polynomialSymbol(name)
        val kind = when {
            operator.tester -> SmtTypedDatatypeKind.TESTER
            operator.selector != null -> SmtTypedDatatypeKind.SELECTOR
            else -> SmtTypedDatatypeKind.CONSTRUCTOR
        }
        return term(head, arguments, operator.result, SmtTypedDatatypeOperator(name, kind))
    }
    private var querySeen = false
    private var exited = false

    fun command(expression: SExpr): Boolean = try {
        executeCommand(expression)
    } finally {
        if (!retainTerms) nodeSorts.clear()
    }

    private fun executeCommand(expression: SExpr): Boolean {
        val command = expression as? SExpr.SList ?: return false
        val head = command.polynomialHead()
        if (!acceptsCommand(head)) return false
        return when (head) {
            "declare-datatype", "declare-datatypes" -> {
                val addedSorts = ArrayList<String>()
                for ((spelling, arity) in datatypes.headers(command)) {
                    val name = polynomialSymbol(spelling)
                    if (name in freeSorts || name in sortAliases || name in globalSortParameters ||
                        theorySort(name) || reservedName(name)) return false
                    freeSorts[name] = arity
                    freeSortNames[name] = spelling
                    if (trackUndo) undoLog += UndoEntry.FreeSort(name)
                    addedSorts += name
                }
                datatypes.declare(command) { sort, parameters ->
                    if (parameters.keys.any { theorySort(it) || reservedName(it) }) {
                        smtUnsupported("invalid datatype sort parameter")
                    }
                    sourceSort(sort, allowGlobalParameters = false, localBindings = parameters)
                }
                if (trackUndo) undoLog += UndoEntry.Datatype(addedSorts)
                datatypes.operatorNames.none { it in globals || theoryFunction(it) || reservedName(it) }
            }
            "declare-sort-parameter" -> {
                command.polynomialSize(2)
                val name = command.polynomialName(1)
                if (name in freeSorts || name in sortAliases || name in globalSortParameters ||
                    theorySort(name) || reservedName(name)) return false
                globalSortParameters += name
                if (trackUndo) undoLog += UndoEntry.SortParameter(name)
                true
            }
            "declare-sort" -> {
                command.polynomialSize(3)
                val name = command.polynomialName(1)
                val arity = command.polynomialAtom(2).toIntOrNull() ?: return false
                if (arity < 0 || name in freeSorts || name in sortAliases ||
                    name in globalSortParameters || theorySort(name) || reservedName(name)) {
                    false
                } else {
                    freeSorts[name] = arity
                    freeSortNames[name] = (command.items[1] as SExpr.Atom).text
                    if (trackUndo) undoLog += UndoEntry.FreeSort(name)
                    true
                }
            }
            "define-sort" -> {
                command.polynomialSize(4)
                val name = command.polynomialName(1)
                if (name in freeSorts || name in sortAliases || name in globalSortParameters ||
                    theorySort(name) || reservedName(name)) return false
                val parameters = (command.items[2] as? SExpr.SList)?.items?.map {
                    (it as? SExpr.Atom)?.text?.let(::polynomialSymbol) ?: return false
                } ?: return false
                if (parameters.toSet().size != parameters.size || parameters.any {
                        theorySort(it) || reservedName(it)
                    }) return false
                val bindings = parameters.associateWith { aliasParameter() }
                val body = sourceSort(command.items[3], parameters.toSet(),
                    allowGlobalParameters = false, localBindings = bindings)
                sortAliases[name] = SortAlias(bindings.values.map { it.name }, body)
                if (trackUndo) undoLog += UndoEntry.SortAliasEntry(name)
                true
            }
            "declare-const", "declare-fun" -> {
                command.polynomialSize(if (head == "declare-const") 3 else 4)
                val parameters = if (head == "declare-fun") {
                    val arguments = command.items[2] as? SExpr.SList ?: return false
                    arguments.items.map(::sourceSort)
                } else emptyList()
                val name = command.polynomialName(1)
                val result = sourceSort(command.items[if (head == "declare-const") 2 else 3])
                if (name in globals || datatypes.hasOperator(name) || theoryFunction(name) || reservedName(name)) {
                    smtUnsupported("duplicate declaration of '$name'")
                } else {
                    val identity = symbolIdentity++
                    recordGlobal(name, Signature(parameters, result, identity))
                    if (retainDeclarations || retainTerms) {
                        val spelling = (command.items[1] as SExpr.Atom).text
                        val declaration = SmtSourceDeclaration(spelling, parameters, result)
                        originalDeclarations += declaration
                        if (retainTerms) typedSymbols += SmtTypedSymbol(identity, declaration)
                    }
                    true
                }
            }
            "define-fun" -> {
                command.polynomialSize(5)
                val label = command.items[1] as? SExpr.Atom ?: smtUnsupported("malformed polynomial symbol")
                val name = definitionName(label) ?: return false
                val parameters = command.items.getOrNull(2) as? SExpr.SList ?: return false
                val names = ArrayList<String>()
                val uniqueNames = HashSet<String>()
                val sorts = ArrayList<SmtSort>()
                for (parameter in parameters.items) {
                    cancellation.polynomialSourceCheckpoint(1)
                    val pair = parameter as? SExpr.SList ?: return false
                    if (pair.items.size != 2) return false
                    val parameterName = pair.polynomialName(0)
                    if (!uniqueNames.add(parameterName) || theoryFunction(parameterName) ||
                        reservedName(parameterName)) return false
                    names += parameterName
                    sorts += sourceSort(pair.items[1])
                }
                val result = sourceSort(command.items[3])
                val locals = names.indices.associate { index ->
                    names[index] to term("parameter:${symbolIdentity++}", emptyList(), sorts[index])
                }
                val body = sort(command.items.getOrNull(4) ?: return false, locals) ?: return false
                registerDefinition(name, SmtSourceDeclaration(label.text, sorts, result),
                    names.map { locals.getValue(it) }, body)
            }
            "assert", "minimize", "maximize" -> {
                command.polynomialSize(2)
                if (head != "assert" && objectiveSeen) smtUnsupported("multiple active objectives are unsupported")
                val result = sort(command.items[1], null) ?: return false
                if (retainTerms) sourceObligations += head to result
                if (head == "assert") {
                    if (retainDeclarations || retainTerms) assertionNodes += result
                    nodeSort(result) == SmtSort.Bool
                } else {
                    if (!numeric(nodeSort(result))) return false
                    objectiveSeen = true
                    true
                }
            }
            "set-logic" -> {
                command.polynomialSize(2)
                logicTheories = smtLogicTheories(command.polynomialName(1))
                true
            }
            "check-sat" -> {
                command.polynomialSize(1)
                querySeen = true
                true
            }
            "check-sat-assuming" -> {
                command.polynomialSize(2)
                val assumptions = command.items[1] as? SExpr.SList ?: return false
                for (assumption in assumptions.items) {
                    val node = sort(assumption, null) ?: return false
                    if (nodeSort(node) != SmtSort.Bool) return false
                    if (retainDeclarations || retainTerms) {
                        assertionNodes += node
                        if (retainTerms) sourceObligations += "assert" to node
                    }
                }
                querySeen = true
                true
            }
            "exit" -> {
                command.polynomialSize(1)
                exited = true
                true
            }
            "get-model", "get-objectives" -> {
                command.polynomialSize(1)
                true
            }
            "set-info", "set-option" -> {
                command.polynomialSize(3)
                true
            }
            else -> smtUnsupported("unsupported command '$head'")
        }
    }

    private fun acceptsCommand(head: String): Boolean = !exited &&
        (!querySeen || head in setOf("get-model", "get-objectives", "exit", "set-info", "set-option"))

    private fun definitionName(label: SExpr.Atom): String? {
        val name = SExpr.SList(listOf(label)).polynomialName(0)
        return name.takeUnless {
            it in globals || datatypes.hasOperator(it) || theoryFunction(it) || reservedName(it)
        }
    }

    private fun registerDefinition(name: String, declaration: SmtSourceDeclaration,
        parameters: List<Int>, body: Int): Boolean {
        if (!accepts(declaration.result, nodeSort(body))) return false
        val identity = symbolIdentity++
        recordGlobal(name, Signature(declaration.parameters, declaration.result, identity))
        if (retainTerms) typedSymbols += SmtTypedSymbol(identity, declaration, SmtTypedDefinition(parameters, body))
        return true
    }

    internal fun defineClosedConstant(label: SExpr.Atom, body: SExpr): SmtSort? = try {
        if (!acceptsCommand("define-fun")) null else {
            val name = definitionName(label)
            val node = if (name != null) sort(body, null) else null
            if (name == null || node == null) null else {
                val result = nodeSort(node)
                val declaration = SmtSourceDeclaration(label.text, emptyList(), result)
                if (registerDefinition(name, declaration, emptyList(), node)) result else null
            }
        }
    } finally {
        if (!retainTerms) nodeSorts.clear()
    }

    internal fun termSort(expression: SExpr): SmtSort? = try {
        sort(expression, null)?.let(::nodeSort)
    } finally {
        if (!retainTerms) nodeSorts.clear()
    }

    internal fun termSort(expression: SExpr, locals: Map<String, SmtSort>,
        resultSorts: MutableMap<SmtExpressionIdentity, SmtSort>,
        substitution: Map<String, SmtSort> = emptyMap()): SmtSort? = try {
        val parameters = locals.mapValues { (_, type) ->
            term("parameter:${symbolIdentity++}", emptyList(), type)
        }
        sort(expression, parameters, resultSorts, substitution)?.let(::nodeSort)
    } finally {
        if (!retainTerms) nodeSorts.clear()
    }

    internal fun modelValue(name: String, sort: SmtSort) {
        require(name.startsWith('@'))
        recordGlobal(polynomialSymbol(name), Signature(emptyList(), sort, symbolIdentity++))
    }

    internal fun <T> withModelValues(values: Map<String, SmtSort>, block: () -> T): T {
        if (values.isEmpty()) return block()
        val previous = ArrayList<Pair<String, Signature?>>(values.size)
        for ((name, sort) in values) {
            require(name.startsWith('@'))
            val key = polynomialSymbol(name)
            previous += key to globals.put(key, Signature(emptyList(), sort, symbolIdentity++))
        }
        return try {
            block()
        } finally {
            for (index in previous.lastIndex downTo 0) {
                val (key, prior) = previous[index]
                if (prior == null) globals.remove(key) else globals[key] = prior
            }
        }
    }

    internal fun sourceSort(expression: SExpr, localParameters: Set<String> = emptySet(),
        allowGlobalParameters: Boolean = true, localBindings: Map<String, SmtSort> = emptyMap()): SmtSort {
        val work = ArrayDeque<Pair<SExpr, Boolean>>()
        val values = ArrayDeque<SmtSort>()
        work.addLast(expression to false)
        while (work.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1)
            val (node, combine) = work.removeLast()
            when (node) {
                is SExpr.Atom -> values.addLast(when (polynomialSymbol(node.text)) {
                    "Bool" -> SmtSort.Bool
                    "Int" -> SmtSort.Int
                    "Real" -> SmtSort.Real
                    else -> {
                        val name = polynomialSymbol(node.text)
                        val alias = sortAliases[name]
                        when {
                            name in localBindings -> localBindings.getValue(name)
                            name in localParameters || (allowGlobalParameters && name in globalSortParameters) ->
                                SmtSort.Uninterpreted(name)
                            alias != null && alias.parameters.isEmpty() -> alias.body
                            freeSorts[name] == 0 -> SmtSort.Uninterpreted(freeSortNames.getValue(name))
                            else -> smtUnsupported("unsupported sort '$name'")
                        }
                    }
                })
                is SExpr.SList -> {
                    val head = node.polynomialHead()
                    if ((node.items.firstOrNull() as? SExpr.Atom)?.text == "_") {
                        node.polynomialSize(3)
                        if (node.polynomialAtom(1) != "BitVec") smtUnsupported("unsupported indexed source sort")
                        val widthText = (node.items[2] as? SExpr.Atom)?.text
                            ?: smtUnsupported("invalid bitvector width")
                        if (widthText.isEmpty() || widthText.any { it !in '0'..'9' }) {
                            smtUnsupported("invalid bitvector width")
                        }
                        if (widthText.all { it == '0' }) smtUnsupported("invalid bitvector width")
                        val width = widthText.toIntOrNull()
                            ?: throw PolynomialSourceRepresentationDeclined(
                                "bitvector width exceeds representable size",
                            )
                        values.addLast(SmtSort.BitVector(width))
                    } else if (combine) {
                        val args = List(node.items.size - 1) { values.removeLast() }.reversed()
                        val alias = sortAliases[head]
                        values.addLast(when {
                            head == "Array" -> SmtSort.Array(args[0], args[1])
                            alias != null ->
                                substituteSmtSort(alias.body, alias.parameters.zip(args).toMap(), cancellation)
                            else -> SmtSort.Uninterpreted(freeSortNames.getValue(polynomialSymbol(head)), args)
                        })
                    } else {
                        if (head in localParameters || head in localBindings) {
                            smtUnsupported("sort parameter '$head' takes no arguments")
                        }
                        val arity = if (head == "Array") 2 else sortAliases[head]?.parameters?.size ?: freeSorts[head]
                        if (arity == null || node.items.size != arity + 1) smtUnsupported("invalid source sort '$head'")
                        work.addLast(node to true)
                        for (argument in node.items.drop(1).asReversed()) work.addLast(argument to false)
                    }
                }
            }
        }
        return values.single()
    }

    private fun aliasParameter() = SmtSort.Uninterpreted(generateSequence {
        cancellation.polynomialSourceCheckpoint(1)
        ".klause.alias.parameter.${sortParameterIdentity++}"
    }.first { it !in freeSorts && it !in sortAliases && it !in globalSortParameters })

    private fun theorySort(name: String): Boolean = name in setOf("Bool", "Int", "Real", "Array", "BitVec")

    private fun sort(
        root: SExpr,
        initialLocals: Map<String, Int>?,
        resultSorts: MutableMap<SmtExpressionIdentity, SmtSort>? = null,
        substitution: Map<String, SmtSort> = emptyMap(),
    ): Int? {
        val work = ArrayDeque<Frame>()
        val values = ArrayDeque<Int>()
        val specialized = HashMap<SmtSort, SmtSort>()
        val localStacks = HashMap<String, ArrayDeque<Int>>()
        if (!initialLocals.isNullOrEmpty()) {
            for ((name, node) in initialLocals) {
                localStacks.getOrPut(name) { ArrayDeque() }.addLast(node)
            }
        }
        fun pushLocal(name: String, node: Int) {
            localStacks.getOrPut(name) { ArrayDeque() }.addLast(node)
        }
        fun popLocal(name: String) {
            val stack = localStacks[name] ?: return
            stack.removeLast()
            if (stack.isEmpty()) localStacks.remove(name)
        }
        work.addLast(Frame.Evaluate(root))
        fun pop(count: Int): List<Int> = List(count) { values.removeLast() }.reversed()
        while (work.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1)
            val frame = work.removeLast()
            if (frame is Frame.Evaluate && resultSorts != null) work.addLast(Frame.Record(frame.expression))
            when (frame) {
                is Frame.Evaluate -> when (val node = frame.expression) {
                    is SExpr.Atom -> {
                        val name = polynomialSymbol(node.text)
                        val result = literalSort(node.text)?.let {
                            term("literal:${if (it == SmtSort.Bool) name else node.text}", emptyList(), it)
                        }
                            ?: localStacks[name]?.lastOrNull() ?: globals[name]?.takeIf { it.parameters.isEmpty() }
                            ?.let { term("symbol:${it.identity}:$name", emptyList(), it.result) }
                            ?: datatypes.resolve(name, emptyList())?.let {
                                datatypeTerm(it, emptyList())
                            }
                            ?: if (node.text == "pi") term("pi", emptyList(), SmtSort.Real) else return null
                        values.addLast(result)
                    }
                    is SExpr.SList -> {
                        val identifier = node.items.firstOrNull() ?: return null
                        val qualified = (identifier as? SExpr.SList)?.takeIf {
                            (it.items.firstOrNull() as? SExpr.Atom)?.text == "as"
                        }
                        if (qualified != null && qualified.items.size != 3) return null
                        val qualification = qualified?.let { sourceSort(it.items[2]) }
                        val selected = qualified?.items?.get(1) ?: identifier
                        val indexed = selected as? SExpr.SList
                        if (indexed != null) {
                            val key = indexed.items.map { (it as? SExpr.Atom)?.text ?: return null }.joinToString(" ")
                            val tester = indexed.items.size == 3 && indexed.polynomialHead() == "_" &&
                                indexed.polynomialAtom(1) == "is"
                            work.addLast(if (tester) Frame.Combine(indexed.polynomialName(2), node.items.size - 1,
                                null, qualification, tester = true)
                            else Frame.Combine("($key)", node.items.size - 1, null, qualification, indexed))
                            for (argument in node.items.drop(1).asReversed()) {
                                work.addLast(Frame.Evaluate(argument))
                            }
                            continue
                        }
                        val syntax = (selected as? SExpr.Atom)?.text ?: return null
                        val head = polynomialSymbol(syntax)
                        if (syntax == "as" && qualified == null) {
                            if (node.items.size != 3) return null
                            val selectedIndex = node.items[1] as? SExpr.SList
                            if (selectedIndex != null) {
                                val type = smtIndexedBitVectorSort(selectedIndex, emptyList()) ?: return null
                                if (type != sourceSort(node.items[2])) return null
                                val key = selectedIndex.items.map { (it as? SExpr.Atom)?.text ?: return null }
                                    .joinToString(" ")
                                values.addLast(term("($key)", emptyList(), type))
                                continue
                            }
                            val raw = (node.items[1] as? SExpr.Atom)?.text ?: return null
                            val name = polynomialSymbol(raw)
                            val targetSort = sourceSort(node.items[2])
                            if (literalSort(raw) != null && name != "true" && name != "false") return null
                            val local = localStacks[name]?.lastOrNull()
                            if (local != null) {
                                if (nodeSort(local) != targetSort) return null
                                values.addLast(local)
                                continue
                            }
                            val signature = globals[name]
                            val result = signature?.takeIf { it.parameters.isEmpty() }?.let {
                                instantiateSmtRank(it.parameters, it.result, globalSortParameters, emptyList(),
                                    targetSort, cancellation)?.second
                            }
                                ?: literalSort(name)?.takeIf { name == "true" || name == "false" }
                                ?: datatypes.resolve(name, emptyList(), targetSort)?.result
                                ?: if (name == "pi") SmtSort.Real else return null
                            if (result != targetSort) return null
                            val datatype = if (signature == null) datatypes.resolve(name, emptyList(), result) else null
                            values.addLast(datatype?.let { datatypeTerm(it, emptyList()) }
                                ?: term(if (signature == null) name else "symbol:${signature.identity}:$name",
                                    emptyList(), result))
                        } else if (syntax == "_") {
                            val type = smtIndexedBitVectorSort(node, emptyList()) ?: return null
                            val key = node.items.map { (it as? SExpr.Atom)?.text ?: return null }.joinToString(" ")
                            values.addLast(term("($key)", emptyList(), type))
                        } else if (syntax == "!") {
                            if (node.items.size < 2) return null
                            work.addLast(Frame.Evaluate(node.items[1]))
                        } else if (syntax == "match") {
                            if (node.items.size != 3) return null
                            work.addLast(Frame.Match(node.items[2]))
                            work.addLast(Frame.Evaluate(node.items[1]))
                        } else if (syntax == "let") {
                            if (node.items.size != 3) return null
                            val bindings = node.items[1] as? SExpr.SList ?: return null
                            if (bindings.items.size == 1) {
                                cancellation.polynomialSourceCheckpoint(1)
                                val pair = bindings.items[0] as? SExpr.SList ?: return null
                                if (pair.items.size != 2) return null
                                val name = pair.polynomialName(0)
                                if (theoryFunction(name) || reservedName(name)) return null
                                work.addLast(Frame.SingleLet(name, node.items[2], frame))
                                frame.expression = pair.items[1]
                                work.addLast(frame)
                                continue
                            }
                            val names = ArrayList<String>()
                            val uniqueNames = HashSet<String>()
                            val arguments = ArrayList<SExpr>()
                            for (binding in bindings.items) {
                                cancellation.polynomialSourceCheckpoint(1)
                                val pair = binding as? SExpr.SList ?: return null
                                if (pair.items.size != 2) return null
                                val name = pair.polynomialName(0)
                                if (!uniqueNames.add(name) || theoryFunction(name) || reservedName(name)) return null
                                names += name
                                arguments += pair.items[1]
                            }
                            work.addLast(Frame.Let(names, node.items[2]))
                            for (argument in arguments.asReversed()) {
                                work.addLast(Frame.Evaluate(argument))
                            }
                        } else {
                            val name = polynomialSymbol(head)
                            if (name in localStacks) return null
                            val signature = globals[name]
                            work.addLast(Frame.Combine(head, node.items.size - 1, signature, qualification))
                            for (argument in node.items.drop(1).asReversed()) {
                                work.addLast(Frame.Evaluate(argument))
                            }
                        }
                    }
                }
                is Frame.Record -> {
                    val sourceSort = nodeSort(values.last())
                    val result = if (substitution.isEmpty()) sourceSort else {
                        sourceSort.checkpointStructure(cancellation)
                        specialized.getOrPut(sourceSort) { substituteSmtSort(sourceSort, substitution, cancellation) }
                    }
                    resultSorts!![SmtExpressionIdentity(frame.expression)] = result
                }
                is Frame.Let -> {
                    val boundNodes = pop(frame.names.size)
                    work.addLast(Frame.PopLocals(frame.names))
                    for (index in frame.names.indices) pushLocal(frame.names[index], boundNodes[index])
                    work.addLast(Frame.Evaluate(frame.body))
                }
                is Frame.SingleLet -> {
                    work.addLast(Frame.PopSingleLocal(frame.name))
                    pushLocal(frame.name, values.removeLast())
                    frame.cursor.expression = frame.body
                    work.addLast(frame.cursor)
                }
                is Frame.PopSingleLocal -> popLocal(frame.name)
                is Frame.PushLocals -> {
                    for (index in frame.names.indices) pushLocal(frame.names[index], frame.nodes[index])
                }
                is Frame.PopLocals -> {
                    for (index in frame.names.lastIndex downTo 0) popLocal(frame.names[index])
                }
                is Frame.Match -> {
                    val scrutinee = values.removeLast()
                    val type = nodeSort(scrutinee)
                    val instance = datatypes.instance(type) ?: return null
                    val cases = datatypes.cases(type, frame.cases)
                    work.addLast(Frame.MatchResult(scrutinee, cases))
                    for (case in cases.asReversed()) {
                        if (case.variables.any { theoryFunction(it) || reservedName(it) }) return null
                        if (case.variables.isEmpty()) {
                            work.addLast(Frame.Evaluate(case.body))
                        } else {
                            val nodes = List(case.variables.size) { index ->
                                if (case.constructor == null) scrutinee else datatypeTerm(
                                    SmtDatatypeOperator(instance, case.constructor, selector = index),
                                    listOf(scrutinee),
                                )
                            }
                            work.addLast(Frame.PopLocals(case.variables))
                            work.addLast(Frame.Evaluate(case.body))
                            work.addLast(Frame.PushLocals(case.variables, nodes))
                        }
                    }
                }
                is Frame.MatchResult -> {
                    val branches = pop(frame.cases.size)
                    val sorts = branches.map(::nodeSort)
                    val result = if (sorts.all { it == sorts[0] }) sorts[0] else numericResult(sorts) ?: return null
                    val instance = datatypes.instance(nodeSort(frame.scrutinee)) ?: return null
                    var branch = branches.last()
                    for (index in branches.lastIndex - 1 downTo 0) {
                        val constructor = frame.cases[index].constructor
                        branch = if (constructor == null) branches[index] else term("ite", listOf(
                            datatypeTerm(SmtDatatypeOperator(instance, constructor, tester = true),
                                listOf(frame.scrutinee)), branches[index], branch), result)
                    }
                    values.addLast(branch)
                }
                is Frame.Combine -> {
                    val arguments = pop(frame.count)
                    val args = arguments.map(::nodeSort)
                    val signature = frame.signature
                    val datatype = if (signature == null && frame.indexed == null)
                        datatypes.resolve(polynomialSymbol(frame.head), args, frame.qualification, frame.tester)
                    else null
                    val result = if (frame.indexed != null) {
                        val indexed = frame.indexed
                        if (indexed.items.size == 3 && (indexed.items[0] as? SExpr.Atom)?.text == "_" &&
                            indexed.polynomialAtom(1) == "divisible" && args == listOf(SmtSort.Int)) {
                            val index = (indexed.items[2] as? SExpr.Atom)?.text ?: return null
                            if (index.isNotEmpty() && index.any { it != '0' } && index.all { it in '0'..'9' })
                                SmtSort.Bool else null
                        } else smtIndexedBitVectorSort(indexed, args)
                    } else if (signature == null) datatype?.result
                        ?: if (frame.tester) null else operator(polynomialSymbol(frame.head), args) else {
                        instantiateSmtRank(signature.parameters, signature.result, globalSortParameters, args,
                            frame.qualification, cancellation)?.second ?: return null
                    }
                    val inferred = result ?: return null
                    val type = if (signature == null && frame.qualification == SmtSort.Real &&
                        inferred == SmtSort.Int && frame.head in setOf("+", "-", "*", "abs", "^", "ite")
                    ) SmtSort.Real else inferred
                    if (frame.qualification != null && frame.qualification != type) return null
                    val operator = if (signature == null) frame.head else "symbol:${signature.identity}:${frame.head}"
                    values.addLast(datatype?.let { datatypeTerm(it, arguments) } ?: term(operator, arguments, type))
                }
            }
        }
        return values.single()
    }

    internal fun literalSort(text: String): SmtSort? {
        val name = polynomialSymbol(text)
        if (name == "true" || name == "false") return SmtSort.Bool
        smtBitVectorLiteralSort(text)?.let { return it }
        if (text.isNotEmpty() && text.all { it in '0'..'9' }) return SmtSort.Int
        val dot = text.indexOf('.')
        return if (dot > 0 && dot < text.lastIndex && text.indices.all { it == dot || text[it] in '0'..'9' }) {
            SmtSort.Real
        } else null
    }

    private fun operator(head: String, args: List<SmtSort>): SmtSort? = when (head) {
        "+", "*" -> numericResult(args)
        "-" -> if (args.isEmpty()) null else numericResult(args)
        "/" -> if (args.size >= 2 && args.all(::numeric)) SmtSort.Real else null
        "^" -> if (args.size == 2 && numeric(args[0]) && args[1] == SmtSort.Int) args[0] else null
        "**" -> if (args == listOf(SmtSort.Int, SmtSort.Int)) SmtSort.Int else null
        "and", "or" -> if (args.all { it == SmtSort.Bool }) SmtSort.Bool else null
        "xor", "=>" -> if (args.size >= 2 && args.all { it == SmtSort.Bool }) SmtSort.Bool else null
        "not" -> if (args == listOf(SmtSort.Bool)) SmtSort.Bool else null
        "=", "distinct" -> if (args.size >= 2 &&
            (args.all { it == args[0] } || args.all(::numeric))) SmtSort.Bool else null
        "<", "<=", ">", ">=" -> if (args.size >= 2 && args.all(::numeric)) SmtSort.Bool else null
        "ite" -> {
            if (args.size != 3) smtUnsupported("ite expects 3 arguments")
            if (args[0] != SmtSort.Bool) null
            else if (args[1] == args[2]) args[1] else numericResult(args.drop(1))
        }
        "to_real" -> if (args == listOf(SmtSort.Int)) SmtSort.Real else null
        "to_int" -> if (args.size == 1 && numeric(args[0])) SmtSort.Int else null
        "is_int" -> if (args.size == 1 && numeric(args[0])) SmtSort.Bool else null
        "abs" -> if (args.size == 1 && numeric(args[0])) args[0] else null
        "div" -> if (args.size >= 2 && args.all { it == SmtSort.Int }) SmtSort.Int else null
        "mod" -> if (args == listOf(SmtSort.Int, SmtSort.Int)) SmtSort.Int else null
        "exp", "log", "sin", "cos" -> if (args.size == 1 && numeric(args[0])) SmtSort.Real else null
        "pi" -> if (args.isEmpty()) SmtSort.Real else null
        "select" -> (args.firstOrNull() as? SmtSort.Array)?.let {
            if (args.size == 2 && args[1] == it.index) it.element else null
        }
        "store" -> (args.firstOrNull() as? SmtSort.Array)?.let {
            if (args.size == 3 && args[1] == it.index && args[2] == it.element) it else null
        }
        else -> smtBitVectorOperatorSort(head, args)
    }

    private fun numeric(sort: SmtSort): Boolean = sort == SmtSort.Int || sort == SmtSort.Real
    private fun numericResult(args: List<SmtSort>): SmtSort? = if (!args.all(::numeric)) null
    else if (SmtSort.Real in args) SmtSort.Real else SmtSort.Int
    private fun accepts(expected: SmtSort, actual: SmtSort): Boolean = expected == actual ||
        (expected == SmtSort.Real && actual == SmtSort.Int)

    private fun reservedName(name: String): Boolean = !allowSolverSymbols &&
        (name.startsWith('@') || name.startsWith('.'))

    private fun theoryFunction(name: String): Boolean =
        name in smtCoreTheoryFunctions ||
            ((logicTheories.ints || logicTheories.reals) && name in smtSharedArithmeticFunctions) ||
            (logicTheories.ints && name in smtIntTheoryFunctions) ||
            (logicTheories.reals && name in smtRealTheoryFunctions) ||
            (logicTheories.ints && logicTheories.reals && name in smtRealsIntsTheoryFunctions) ||
            (logicTheories.arrays && name in smtArrayTheoryFunctions) ||
            (logicTheories.bitVectors && name in smtBitVectorTheoryFunctions) ||
            (logicTheories.bitVectors && logicTheories.ints && name in smtBitVectorIntTheoryFunctions)
}

internal data class SmtLogicTheories(
    val arrays: Boolean,
    val bitVectors: Boolean,
    val ints: Boolean,
    val reals: Boolean,
) {
    companion object {
        val ALL = SmtLogicTheories(arrays = true, bitVectors = true, ints = true, reals = true)
        val CORE = SmtLogicTheories(arrays = false, bitVectors = false, ints = false, reals = false)
    }
}

private fun smtLogicTheories(logic: String): SmtLogicTheories = when {
    logic == "ALL" || logic == "HORN" -> SmtLogicTheories.ALL
    else -> parseStandardSmtLogic(logic.removePrefix("QF_"))
}

private fun parseStandardSmtLogic(body: String): SmtLogicTheories = when {
    body == "AX" -> SmtLogicTheories(arrays = true, bitVectors = false, ints = false, reals = false)
    body == "SAT" || body == "UF" -> SmtLogicTheories.CORE
    body.isEmpty() -> SmtLogicTheories.ALL
    else -> {
        var pos = 0
        fun consume(token: String): Boolean {
            if (!body.startsWith(token, startIndex = pos)) return false
            pos += token.length
            return true
        }
        val arrays = consume("A")
        consume("UF")
        val bitVectors = consume("BV")
        consume("FP")
        consume("DT")
        consume("S")
        var ints = false
        var reals = false
        when {
            consume("NIRAT") || consume("LIRA") || consume("NIRA") -> {
                ints = true
                reals = true
            }
            consume("IDL") || consume("LIA") || consume("NIA") -> ints = true
            consume("RDL") || consume("LRA") || consume("NRAT") || consume("NRA") -> reals = true
        }
        if (pos == body.length) {
            SmtLogicTheories(arrays = arrays, bitVectors = bitVectors, ints = ints, reals = reals)
        } else {
            SmtLogicTheories.ALL
        }
    }
}

private val smtRealFunctionOperators = setOf("exp", "log", "sin", "cos", "pi")

private val smtCoreTheoryFunctions = setOf(
    "true", "false", "not", "and", "or", "xor", "=>", "=", "distinct", "ite",
)

private val smtSharedArithmeticFunctions = setOf(
    "+", "-", "*", "<", "<=", ">", ">=",
)

private val smtIntTheoryFunctions = setOf(
    "div", "mod", "abs", "**",
)

private val smtRealTheoryFunctions = setOf(
    "/",
)

private val smtRealsIntsTheoryFunctions = setOf(
    "to_real", "to_int", "is_int",
)

private val smtArrayTheoryFunctions = setOf(
    "select", "store",
)

private val smtBitVectorTheoryFunctions = setOf(
    "concat", "bvnot", "bvneg", "bvand", "bvor", "bvxor", "bvxnor", "bvnand", "bvnor",
    "bvcomp", "bvadd", "bvsub", "bvmul", "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod", "bvshl",
    "bvlshr", "bvashr", "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge",
    "bvnego", "bvuaddo", "bvsaddo", "bvumulo", "bvsmulo", "bvusubo", "bvssubo", "bvsdivo",
)

private val smtBitVectorIntTheoryFunctions = setOf(
    "ubv_to_int", "sbv_to_int",
)

internal fun factorSourceSymbol(text: String): String {
    val name = polynomialSymbol(text)
    if (name == text) return text
    val punctuation = "~!@$%^&*_+=<>.?/-"
    fun initial(character: Char): Boolean = character in 'a'..'z' || character in 'A'..'Z' || character in punctuation
    return if (name.isNotEmpty() && initial(name[0]) && name.all { initial(it) || it in '0'..'9' }) name else text
}

internal fun SExpr.factorSourceSymbols(cancellation: ExecutionControl): SExpr {
    if (!containsQuotedSymbol(this, cancellation)) return this
    val step = { cancellation.polynomialSourceCheckpoint(1) }
    return foldTree(this, step, { (it as? SExpr.SList)?.items.orEmpty() }) { node, operands ->
        when (node) {
            is SExpr.Atom -> {
                val name = factorSourceSymbol(node.text)
                if (name != node.text) SExpr.Atom(name) else node
            }
            is SExpr.SList -> {
                val unchanged = operands.indices.all { operands[it] === node.items[it] }
                if (unchanged) node else SExpr.SList(operands)
            }
        }
    }
}

private fun isQuotedSymbol(text: String): Boolean =
    text.length >= 2 && text[0] == '|' && text[text.lastIndex] == '|'

private fun containsQuotedSymbol(root: SExpr, cancellation: ExecutionControl): Boolean {
    var visited = 0L
    fun flush() {
        if (visited > 0L) {
            cancellation.polynomialSourceCheckpoint(visited)
            visited = 0L
        }
    }
    fun scanShallow(node: SExpr, depth: Int): Int {
        visited++
        if (visited >= QUOTED_SYMBOL_SCAN_POLL_CADENCE) flush()
        return when (node) {
            is SExpr.Atom -> if (isQuotedSymbol(node.text)) 1 else 0
            is SExpr.SList -> {
                if (depth >= QUOTED_SYMBOL_SHALLOW_SCAN_DEPTH) return -1
                val items = node.items
                for (index in items.indices) {
                    val found = scanShallow(items[index], depth + 1)
                    if (found != 0) return found
                }
                0
            }
        }
    }
    val shallow = scanShallow(root, 0)
    flush()
    if (shallow >= 0) return shallow == 1
    val pending = ArrayDeque<SExpr>()
    pending.addLast(root)
    while (pending.isNotEmpty()) {
        visited++
        if (visited >= QUOTED_SYMBOL_SCAN_POLL_CADENCE) flush()
        when (val node = pending.removeLast()) {
            is SExpr.Atom -> if (isQuotedSymbol(node.text)) {
                flush()
                return true
            }
            is SExpr.SList -> {
                val items = node.items
                for (index in items.indices) pending.addLast(items[index])
            }
        }
    }
    flush()
    return false
}
