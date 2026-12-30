package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl

// Stands for every argument that leads nowhere. No source symbol has this name.
private val UNRELATED_SORT = SmtSort.Uninterpreted("\u0000unrelated")

internal fun smtSelectorInterpretationKey(name: String, argumentSort: SmtSort, resultSort: SmtSort): String =
    "@selector:" + listOf(smtSymbol(name), argumentSort.toSmtLib(), resultSort.toSmtLib())
        .joinToString("") { "${it.length}:$it" }

internal data class SmtDatatypeField(val name: String, val sort: SmtSort)
internal data class SmtDatatypeConstructor(val name: String, val fields: List<SmtDatatypeField>)
internal data class SmtDatatypeDefinition(val name: String, val parameters: List<String>,
    val constructors: List<SmtDatatypeConstructor>)
internal data class SmtDatatypeInstance(val sort: SmtSort.Uninterpreted,
    val constructors: List<SmtDatatypeConstructor>)
internal data class SmtDatatypeCase(val constructor: Int?, val variables: List<String>, val body: SExpr)
internal data class SmtDatatypeOperator(val instance: SmtDatatypeInstance,
    val constructor: Int, val selector: Int? = null, val tester: Boolean = false) {
    val result: SmtSort get() = when {
        tester -> SmtSort.Bool
        selector != null -> instance.constructors[constructor].fields[selector].sort
        else -> instance.sort
    }
    val arguments: List<SmtSort> get() = if (tester || selector != null) listOf(instance.sort)
    else instance.constructors[constructor].fields.map { it.sort }
}

internal class SmtDatatypes(private val cancellation: ExecutionControl,
    private val checkpoint: ((Long) -> Unit)? = null) {
    private class IndexedOperator(
        val definition: SmtDatatypeDefinition,
        val constructor: Int,
        val selector: Int?,
    )

    private val definitions = LinkedHashMap<String, SmtDatatypeDefinition>()
    private val groups = HashMap<String, Set<String>>()
    private val operatorIndex = HashMap<String, IndexedOperator>()
    val names: Set<String> get() = definitions.keys
    val operatorNames: Set<String> get() = operatorIndex.keys

    fun snapshot(cancellation: ExecutionControl, checkpoint: ((Long) -> Unit)? = null): SmtDatatypes =
        SmtDatatypes(cancellation, checkpoint).also {
            it.definitions.putAll(definitions)
            it.groups.putAll(groups)
            it.operatorIndex.putAll(operatorIndex)
        }

    fun removeDeclared(names: Collection<String>) {
        for (name in names) {
            val removed = definitions.remove(name)
            groups.remove(name)
            if (removed != null) {
                for (constructor in removed.constructors) {
                    operatorIndex.remove(smtSymbol(constructor.name))
                    for (field in constructor.fields) {
                        operatorIndex.remove(smtSymbol(field.name))
                    }
                }
            }
        }
    }

    fun headers(command: SExpr.SList): List<Pair<String, Int>> = when (command.polynomialHead()) {
        "declare-datatype" -> {
            command.polynomialSize(3)
            val declaration = command.items[2] as? SExpr.SList ?: smtUnsupported("invalid datatype declaration")
            val parameters = if (declaration.headText?.let(::smtSymbol) == "par") {
                (declaration.items.getOrNull(1) as? SExpr.SList)?.items?.size
                    ?: smtUnsupported("invalid datatype parameters")
            } else 0
            listOf((command.items[1] as SExpr.Atom).text to parameters)
        }
        "declare-datatypes" -> {
            command.polynomialSize(3)
            val headers = command.items[1] as? SExpr.SList ?: smtUnsupported("invalid datatype headers")
            if (headers.items.isEmpty()) smtUnsupported("empty datatype group")
            headers.items.map {
                step()
                val header = it as? SExpr.SList ?: smtUnsupported("invalid datatype header")
                header.polynomialSize(2)
                val arity = header.polynomialAtom(1).toIntOrNull()
                    ?: smtUnsupported("invalid datatype arity")
                if (arity < 0) smtUnsupported("invalid datatype arity")
                (header.items[0] as SExpr.Atom).text to arity
            }
        }
        else -> emptyList()
    }

    fun declare(command: SExpr.SList, parseSort: (SExpr, Map<String, SmtSort>) -> SmtSort) {
        val headers = headers(command)
        val bodies = if (command.polynomialHead() == "declare-datatype") listOf(command.items[2])
        else (command.items[2] as? SExpr.SList)?.items ?: smtUnsupported("invalid datatype bodies")
        if (headers.size != bodies.size) smtUnsupported("datatype header count differs from body count")
        val group = headers.map { smtSymbol(it.first) }.toSet()
        if (group.size != headers.size || group.any { it in definitions }) smtUnsupported("duplicate datatype sort")
        val declared = ArrayList<SmtDatatypeDefinition>()
        val newOperators = HashSet<String>()
        for ((index, header) in headers.withIndex()) {
            step()
            val body = bodies[index] as? SExpr.SList ?: smtUnsupported("invalid datatype body")
            val polymorphic = body.headText?.let(::smtSymbol) == "par"
            val parameters = if (polymorphic) {
                body.polynomialSize(3)
                val params = body.items[1] as? SExpr.SList ?: smtUnsupported("invalid datatype parameters")
                params.items.map {
                    (it as? SExpr.Atom)?.text?.let(::smtSymbol)
                        ?: smtUnsupported("invalid datatype parameter")
                }
            } else emptyList()
            if (parameters.size != header.second || parameters.toSet().size != parameters.size) {
                smtUnsupported("datatype parameter arity or names are invalid")
            }
            val parameterIdentities = parameters.indices.map { "\u0000datatype:${smtSymbol(header.first)}:$it" }
            val parameterSubstitutions = parameters.zip(parameterIdentities.map { SmtSort.Uninterpreted(it) }).toMap()
            for (parameter in parameters) {
                parseSort(SExpr.Atom(parameter), parameterSubstitutions).let { }
            }
            val constructors = (if (polymorphic) body.items[2] as? SExpr.SList else body)
                ?: smtUnsupported("invalid datatype constructors")
            if (constructors.items.isEmpty()) smtUnsupported("datatype has no constructors")
            val constructorNames = HashSet<String>()
            val parsed = constructors.items.map { expression ->
                step()
                val ctor = expression as? SExpr.SList ?: smtUnsupported("invalid datatype constructor")
                val name = ctor.headText ?: smtUnsupported("missing datatype constructor name")
                val canonicalConstructor = smtSymbol(name)
                if (!constructorNames.add(canonicalConstructor)) smtUnsupported("duplicate datatype constructor")
                if (canonicalConstructor in operatorIndex || !newOperators.add(canonicalConstructor)) {
                    smtUnsupported("duplicate datatype function symbol")
                }
                val selectorNames = HashSet<String>()
                val fields = ctor.items.drop(1).map { fieldExpression ->
                    step()
                    val field = fieldExpression as? SExpr.SList ?: smtUnsupported("invalid datatype selector")
                    field.polynomialSize(2)
                    val selector = (field.items[0] as? SExpr.Atom)?.text ?: smtUnsupported("invalid selector name")
                    val canonicalSelector = smtSymbol(selector)
                    if (!selectorNames.add(canonicalSelector)) smtUnsupported("duplicate constructor selector")
                    if (canonicalSelector in operatorIndex || !newOperators.add(canonicalSelector)) {
                        smtUnsupported("duplicate datatype function symbol")
                    }
                    val sort = parseSort(field.items[1], parameterSubstitutions)
                    if (sort.children().asReversed().any { smtSortContainsAnyNamed(it, group, ::step) }) {
                        smtUnsupported("recursive datatype occurs below a field sort head")
                    }
                    SmtDatatypeField(selector, sort)
                }
                SmtDatatypeConstructor(name, fields)
            }
            declared += SmtDatatypeDefinition(header.first, parameterIdentities, parsed)
        }
        val founded = HashSet<String>()
        var changed = true
        while (changed) {
            changed = false
            for (definition in declared) {
                step()
                val name = smtSymbol(definition.name)
                if (name !in founded && definition.constructors.any { constructor ->
                        constructor.fields.all { field ->
                            val dependency = (field.sort as? SmtSort.Uninterpreted)?.name?.let(::smtSymbol)
                            dependency !in group || dependency in founded
                        }
                    }) {
                    founded += name
                    changed = true
                }
            }
        }
        if (founded != group) smtUnsupported("datatype group is not well founded")
        for (definition in declared) {
            val name = smtSymbol(definition.name)
            definitions[name] = definition
            groups[name] = group
            for ((constructorIndex, constructor) in definition.constructors.withIndex()) {
                operatorIndex[smtSymbol(constructor.name)] = IndexedOperator(definition, constructorIndex, null)
                for ((selectorIndex, field) in constructor.fields.withIndex()) {
                    operatorIndex[smtSymbol(field.name)] = IndexedOperator(definition, constructorIndex, selectorIndex)
                }
            }
        }
    }

    fun group(sort: SmtSort.Uninterpreted): Set<String> = groups.getValue(smtSymbol(sort.name))

    fun recursive(sort: SmtSort.Uninterpreted): Boolean {
        val start = smtSymbol(sort.name)
        val work = ArrayDeque<String>()
        val seen = HashSet<String>()
        work.addLast(start)
        while (work.isNotEmpty()) {
            step()
            val name = work.removeLast()
            if (!seen.add(name)) continue
            val definition = definitions[name] ?: continue
            for (constructor in definition.constructors) {
                for (field in constructor.fields) {
                    val child = (field.sort as? SmtSort.Uninterpreted)?.name?.let(::smtSymbol) ?: continue
                    if (child in definition.parameters) continue
                    if (child == start) return true
                    if (child in definitions) work.addLast(child)
                }
            }
        }
        return false
    }

    // The sorts of the fields of [instance] whose values can hold a value of its sort again.
    fun returning(instance: SmtDatatypeInstance): Set<SmtSort> {
        if (!recursive(instance.sort)) return emptySet()
        val group = group(instance.sort)
        val held = LinkedHashSet<SmtSort.Uninterpreted>()
        for (constructor in instance.constructors) {
            for (field in constructor.fields) {
                val sort = field.sort as? SmtSort.Uninterpreted ?: continue
                if (smtSymbol(sort.name) in group) held += sort
            }
        }
        return held.filterTo(HashSet()) { it == instance.sort || canHold(it, instance.sort) }
    }

    // Whether a value of [holder] can hold one of [sort], a datatype of the same declaration. A field can have further
    // arguments than its holder, so the sorts on the way may have no end. Fields only build on arguments though and
    // never take one apart, so an argument that is no part of [sort] cannot lead to it, whatever it is.
    fun canHold(holder: SmtSort.Uninterpreted, sort: SmtSort.Uninterpreted): Boolean {
        val group = group(sort)
        val parts = HashSet<SmtSort>()
        val unread = ArrayList(sort.arguments)
        while (unread.isNotEmpty()) {
            step()
            val part = unread.removeAt(unread.lastIndex)
            if (parts.add(part)) unread += part.children()
        }
        val seen = hashSetOf(holder)
        val pending = arrayListOf(holder)
        while (pending.isNotEmpty()) {
            step()
            val instance = checkNotNull(instance(pending.removeAt(pending.lastIndex)))
            for (constructor in instance.constructors) {
                for (field in constructor.fields) {
                    val held = field.sort as? SmtSort.Uninterpreted ?: continue
                    if (held == sort) return true
                    if (smtSymbol(held.name) !in group) continue
                    val next = held.copy(arguments = held.arguments.map { if (it in parts) it else UNRELATED_SORT })
                    if (seen.add(next)) pending += next
                }
            }
        }
        return false
    }

    // A value of a datatype with [defaultFor] in every field that has no datatype of the same declaration. A datatype
    // has one constructor in it at all arguments, and none is inside itself, so growing arguments come to an end.
    fun defaultValue(sort: SmtSort.Uninterpreted, defaultFor: (SmtSort) -> SmtValue): SmtValue {
        val group = group(sort)
        fun heldBy(field: SmtDatatypeField): String? =
            (field.sort as? SmtSort.Uninterpreted)?.name?.let(::smtSymbol)?.takeIf { it in group }
        val root = smtSymbol(sort.name)
        val reached = linkedSetOf(root)
        val unread = ArrayDeque(listOf(root))
        while (unread.isNotEmpty()) {
            for (constructor in definitions.getValue(unread.removeFirst()).constructors) {
                for (field in constructor.fields) {
                    val held = heldBy(field) ?: continue
                    if (reached.add(held)) unread.addLast(held)
                }
            }
        }
        // By name, in an order in which the fields of every constructor have theirs before it.
        val chosen = LinkedHashMap<String, Int>()
        while (root !in chosen) {
            for (name in reached) {
                step()
                if (name in chosen) continue
                val constructor = definitions.getValue(name).constructors.indexOfFirst { constructor ->
                    constructor.fields.all { field -> heldBy(field).let { it == null || it in chosen } }
                }
                if (constructor >= 0) chosen[name] = constructor
            }
        }
        val needed = HashMap<String, LinkedHashSet<SmtSort.Uninterpreted>>()
        needed[root] = linkedSetOf(sort)
        for (name in chosen.keys.reversed()) {
            val constructor = chosen.getValue(name)
            val fields = definitions.getValue(name).constructors[constructor].fields
            for (user in needed[name].orEmpty()) {
                val instance = checkNotNull(instance(user))
                for ((index, field) in fields.withIndex()) {
                    val held = heldBy(field) ?: continue
                    val fieldSort = instance.constructors[constructor].fields[index].sort as SmtSort.Uninterpreted
                    needed.getOrPut(held) { LinkedHashSet() } += fieldSort
                }
            }
        }
        val built = HashMap<SmtSort, SmtValue>()
        for ((name, constructor) in chosen) {
            val fields = definitions.getValue(name).constructors[constructor].fields
            for (user in needed[name].orEmpty()) {
                val instance = checkNotNull(instance(user))
                val arguments = instance.constructors[constructor].fields.mapIndexed { index, field ->
                    if (heldBy(fields[index]) == null) defaultFor(field.sort) else built.getValue(field.sort)
                }
                built[user] = SmtValue.Application(constructorName(instance, constructor), arguments)
            }
        }
        return built.getValue(sort)
    }

    fun constructorName(instance: SmtDatatypeInstance, constructor: Int): String {
        val name = instance.constructors[constructor].name
        return if (instance.sort.arguments.isEmpty()) name else "(as $name ${instance.sort.toSmtLib()})"
    }

    fun constructorNames(sort: SmtSort): Set<String>? =
        instance(sort)?.constructors?.map { smtSymbol(it.name) }?.toSet()

    fun instance(sort: SmtSort): SmtDatatypeInstance? {
        val named = sort as? SmtSort.Uninterpreted ?: return null
        val definition = definitions[smtSymbol(named.name)] ?: return null
        if (named.arguments.size != definition.parameters.size) smtUnsupported("invalid datatype instantiation")
        val substitutions = definition.parameters.zip(named.arguments).toMap()
        return SmtDatatypeInstance(named, definition.constructors.map { constructor ->
            step()
            constructor.copy(fields = constructor.fields.map { field ->
                field.copy(sort = substituteSmtSort(field.sort, substitutions, ::step))
            })
        })
    }

    // The sort a constructor builds when its name alone determines it, which parameters of the datatype prevent.
    fun monomorphicSort(constructor: String): SmtSort? {
        val entry = operatorIndex[constructor] ?: return null
        if (entry.selector != null || entry.definition.parameters.isNotEmpty()) return null
        return SmtSort.Uninterpreted(entry.definition.name)
    }

    fun hasOperator(name: String): Boolean = name in operatorIndex

    fun cases(sort: SmtSort, expression: SExpr): List<SmtDatatypeCase> {
        val instance = instance(sort) ?: smtUnsupported("match expects a datatype scrutinee")
        val cases = expression as? SExpr.SList ?: smtUnsupported("invalid match cases")
        if (cases.items.isEmpty()) smtUnsupported("match has no cases")
        val seen = HashSet<Int>()
        var catchAll = false
        val result = cases.items.map { caseExpression ->
            step()
            if (catchAll) smtUnsupported("match case follows a catch-all pattern")
            val case = caseExpression as? SExpr.SList ?: smtUnsupported("invalid match case")
            case.polynomialSize(2)
            val pattern = case.items[0]
            val parts = if (pattern is SExpr.SList) pattern.items else listOf(pattern)
            val name = (parts.firstOrNull() as? SExpr.Atom)?.text?.let(::smtSymbol)
                ?: smtUnsupported("invalid match pattern")
            val constructor = instance.constructors.indexOfFirst { smtSymbol(it.name) == name }
            if (constructor < 0) {
                if (pattern !is SExpr.Atom) smtUnsupported("unknown match constructor")
                if (name in setOf("true", "false")) smtUnsupported("invalid match variable")
                catchAll = true
                SmtDatatypeCase(null, listOf(name), case.items[1])
            } else {
                if (!seen.add(constructor)) smtUnsupported("duplicate match constructor")
                val fields = instance.constructors[constructor].fields
                if (parts.size != fields.size + 1) smtUnsupported("match constructor arity differs")
                val variables = parts.drop(1).map {
                    (it as? SExpr.Atom)?.text?.let(::smtSymbol)
                        ?: smtUnsupported("invalid match variable")
                }
                if (variables.toSet().size != variables.size) smtUnsupported("duplicate match variable")
                if (variables.any { it in setOf("true", "false") }) smtUnsupported("invalid match variable")
                SmtDatatypeCase(constructor, variables, case.items[1])
            }
        }
        if (!catchAll && seen.size != instance.constructors.size) smtUnsupported("match is not exhaustive")
        return result
    }

    @Suppress("ReturnCount")
    fun resolve(name: String, arguments: List<SmtSort>, qualification: SmtSort? = null,
        tester: Boolean = false): SmtDatatypeOperator? {
        step()
        val entry = operatorIndex[name] ?: return null
        val selector = entry.selector
        if (tester && selector != null) return null
        val definition = entry.definition
        val constructor = definition.constructors[entry.constructor]
        val expectedArity = if (tester || selector != null) 1 else constructor.fields.size
        if (expectedArity != arguments.size) return null
        val resultTemplate = SmtSort.Uninterpreted(
            definition.name,
            if (definition.parameters.isEmpty()) emptyList()
            else definition.parameters.map { SmtSort.Uninterpreted(it) },
        )
        val outputTemplate = when {
            tester -> SmtSort.Bool
            selector != null -> constructor.fields[selector].sort
            else -> resultTemplate
        }
        val parameters = if (definition.parameters.isEmpty()) emptySet() else definition.parameters.toSet()
        val substitutions = if (definition.parameters.isEmpty()) null else HashMap<String, SmtSort>()
        if (qualification != null && !unify(outputTemplate, qualification, parameters, substitutions, false)) {
            return null
        }
        if (tester || selector != null) {
            if (!unify(resultTemplate, arguments[0], parameters, substitutions)) return null
        } else {
            for (index in constructor.fields.indices) {
                if (!unify(constructor.fields[index].sort, arguments[index], parameters, substitutions)) return null
            }
        }
        if (substitutions != null && definition.parameters.any { it !in substitutions }) return null
        val sort = if (substitutions == null) {
            resultTemplate
        } else {
            substituteSmtSort(resultTemplate, substitutions, ::step)
        }
        val instance = instance(sort) ?: return null
        val operator = SmtDatatypeOperator(instance, entry.constructor, selector, tester)
        return if (qualification == null || operator.result == qualification) operator else null
    }

    @Suppress("ReturnCount")
    private fun unify(template: SmtSort, actual: SmtSort, parameters: Set<String>,
        substitutions: MutableMap<String, SmtSort>?, promotion: Boolean = true): Boolean {
        if (parameters.isEmpty() &&
            (template == actual || (promotion && template == SmtSort.Real && actual == SmtSort.Int))
        ) {
            step()
            return true
        }
        val work = ArrayDeque<Triple<SmtSort, SmtSort, Boolean>>()
        work.addLast(Triple(template, actual, promotion))
        while (work.isNotEmpty()) {
            step()
            val (first, second, promote) = work.removeLast()
            if (first is SmtSort.Uninterpreted && first.arguments.isEmpty() &&
                smtSymbol(first.name) in parameters) {
                val bindings = checkNotNull(substitutions)
                val name = smtSymbol(first.name)
                val previous = bindings[name]
                when {
                    previous == null -> bindings[name] = second
                    previous == second -> Unit
                    promote && previous == SmtSort.Real && second == SmtSort.Int -> Unit
                    promote && previous == SmtSort.Int && second == SmtSort.Real -> bindings[name] = second
                    else -> return false
                }
            } else when {
                first is SmtSort.Array && second is SmtSort.Array -> {
                    work.addLast(Triple(first.index, second.index, false))
                    work.addLast(Triple(first.element, second.element, false))
                }
                first is SmtSort.Uninterpreted && second is SmtSort.Uninterpreted -> {
                    if (smtSymbol(first.name) != smtSymbol(second.name) ||
                        first.arguments.size != second.arguments.size) return false
                    for (index in first.arguments.indices) {
                        work.addLast(Triple(first.arguments[index], second.arguments[index], false))
                    }
                }
                first == second || (promote && first == SmtSort.Real && second == SmtSort.Int) -> Unit
                else -> return false
            }
        }
        return true
    }

    private fun step() {
        val current = checkpoint
        if (current == null) cancellation.polynomialSourceCheckpoint(1) else current(1)
    }
}
