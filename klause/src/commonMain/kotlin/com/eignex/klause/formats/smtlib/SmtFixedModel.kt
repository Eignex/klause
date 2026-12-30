package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.ArithmeticInterrupted
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.certifiedOr
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.IdentityKey
import com.eignex.klause.util.foldTree
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.coroutines.cancellation.CancellationException

internal interface IncrementalAbstractModel {
    fun syncAbstractValues(synced: Int, accept: (String, SmtSort) -> Unit): Int
}

internal class SmtFixedModel(
    private val source: List<SExpr>,
    private val model: SmtSourceModel,
    private val retained: SmtModelValues,
    private val control: ExecutionControl,
    private val originalSource: SmtSourceSnapshot? = null,
    // Whether the source is a reduced one, whose reductions declared constants of their own.
    private val allowSolverSymbols: Boolean = false,
) : SmtSessionModel, IncrementalAbstractModel {
    private class Definition(
        val parameters: List<String>, val declaration: SmtSourceDeclaration, val body: SExpr,
    )
    private data class DefinitionRank(
        val definition: Definition, val parameters: List<SmtSort>, val result: SmtSort,
    )
    private class SortedTerm(
        val expression: SExpr, val sorts: Map<SmtExpressionIdentity, SmtSort>, val sort: SmtSort,
    )
    private data class ConstructorRank(val name: String, val arguments: List<SmtSort>, val qualification: SmtSort?)

    // The result by the keys of the arguments, or null when an argument has no key.
    private class TableIndex(val results: Map<List<Any>, SmtValue>?)

    // The latest element by the key of its index, or null when an index has no key.
    private class ArrayIndex(val elements: Map<Any, SmtValue>?)

    private val definitions = LinkedHashMap<String, Definition>()
    private val constructors = HashSet<String>()
    private val selectors = HashMap<String, List<Pair<String, Int>>>()
    private val authorities = HashMap<SmtValue.Real, ExactRealValue>()
    private val knownAbstractValues = LinkedHashMap<String, SmtSort>()
    private val abstractValueOrder = ArrayList<Pair<String, SmtSort>>()
    private val modelCompositeKeys = HashSet<IdentityKey>()
    private var abstractsInitialized = false
    private var queryScopeInitialized = false
    private val arithmetic by lazy { smtExactArithmetic(control) }
    private val sourceScope by lazy {
        smtSessionScope(source, control, allowSolverSymbols = allowSolverSymbols, trackUndo = !allowSolverSymbols)
    }
    private val queryScope by lazy {
        val scope = if (allowSolverSymbols) smtSessionScope(source, control, trackUndo = true) else sourceScope
        for ((name, sort) in ensureAbstractValues()) {
            scope.modelValue(name, sort)
        }
        queryScopeInitialized = true
        scope
    }
    private val declaredNames by lazy { sourceScope.declarations.map { symbol(it.name) }.toSet() }
    private val schemas: Map<String, SmtSourceDeclaration> by lazy {
        val typed = originalSource?.typed?.symbols.orEmpty().filter { it.definition == null }.map { it.declaration }
        val result = HashMap<String, SmtSourceDeclaration>()
        for (declaration in typed + sourceScope.declarations) {
            checkpoint()
            result.getOrPut(symbol(declaration.name)) { declaration }
        }
        result
    }
    private val interpretations by lazy { model.values.groupBy { symbol(it.first.name) } }

    // The interpretation never changes, so what one term needed of it serves every later term.
    private val constants = HashMap<Pair<String, SmtSort?>, SmtValue>()
    private val definitionBodies = HashMap<DefinitionRank, SortedTerm>()
    private val definitionResults = HashMap<FixedCall, SmtValue>()
    private val constructorRanks = HashMap<ConstructorRank, SmtDatatypeOperator>()
    private val constructorSymbols = HashMap<String, String>()
    private val constructorSorts = HashMap<String, SmtSort>()
    private val tableIndexes = HashMap<IdentityKey, TableIndex>()
    private val arrayIndexes = HashMap<IdentityKey, ArrayIndex>()
    private val arraysRead = HashSet<IdentityKey>()
    private val values = object : SmtModelValues by retained, SmtSortCardinalities {
        override val cancellation: ExecutionControl get() = control
        override fun checkpoint(units: Long) = this@SmtFixedModel.checkpoint(units)
        override fun exactReal(value: SmtValue.Real): ExactRealValue? =
            authorities[value] ?: retained.exactReal(value)?.also { authorities[value] = it }
        override fun equal(left: SmtValue, right: SmtValue): Boolean? =
            if (numeric(left) && numeric(right)) arithmetic.compare(exact(left), exact(right))?.let { it == 0 }
            else smtValuesEqual(this, left, right)
        override fun cardinality(sort: SmtSort, cap: Int): Int? =
            (retained as? SmtSortCardinalities)?.cardinality(sort, cap)
    }

    init {
        for (expression in source) {
            val command = expression as? SExpr.SList ?: continue
            when (command.head()) {
                "define-const" -> define(listOf(command.items[1], SExpr.SList(emptyList())) + command.items.drop(2))
                "define-fun" -> define(command.items.drop(1))
                "define-fun-rec", "define-funs-rec" -> smtRecursiveFields(command).forEach(::define)
                "declare-datatype" -> datatype(command.items[2])
                "declare-datatypes" -> (command.items[2] as SExpr.SList).items.forEach(::datatype)
            }
        }
    }

    private fun define(fields: List<SExpr>) {
        val name = (fields[0] as SExpr.Atom).text
        val parameters = (fields[1] as SExpr.SList).items.map { it as SExpr.SList }
        definitions[symbol(name)] = Definition(parameters.map { symbol((it.items[0] as SExpr.Atom).text) },
            SmtSourceDeclaration(name, parameters.map { sourceScope.sourceSort(it.items[1]) },
                sourceScope.sourceSort(fields[2])), fields[3])
    }

    override fun withRecursiveDefinitions(source: List<SExpr>): SmtSessionModel {
        val declared = source.mapNotNull { expression ->
            val command = expression as? SExpr.SList
            if (command?.head() in setOf("declare-const", "declare-fun")) {
                symbol((command!!.items[1] as SExpr.Atom).text)
            } else null
        }.toSet()
        val names = source.flatMap { expression ->
            (expression as? SExpr.SList)?.let(::smtRecursiveFields).orEmpty()
                .map { symbol((it[0] as SExpr.Atom).text) }
        }.toSet()
        val ordinary = SmtSourceModel(model.values.filter {
            symbol(it.first.name) in declared && symbol(it.first.name) !in names
        })
        return SmtFixedModel(source, ordinary, retained, control, originalSource)
    }

    // The same interpretation under another stop.
    fun under(control: ExecutionControl): SmtFixedModel = SmtFixedModel(
        source, model, (retained as? SmtRetainedValues)?.under(control) ?: retained, control, originalSource,
        allowSolverSymbols,
    )

    override fun render(): String = SExprReader(model.toSmtLib()).readAll().single().smtText()

    override fun abstractValues(): Map<String, SmtSort> = ensureAbstractValues()

    override fun syncAbstractValues(synced: Int, accept: (String, SmtSort) -> Unit): Int {
        ensureAbstractValues()
        for (index in synced until abstractValueOrder.size) {
            val (name, sort) = abstractValueOrder[index]
            accept(name, sort)
        }
        return abstractValueOrder.size
    }

    private fun ensureAbstractValues(): Map<String, SmtSort> {
        if (!abstractsInitialized) {
            abstractsInitialized = true
            for ((_, value) in model.values) {
                recordAbstractValues(value, rememberComposites = true)
            }
        }
        return knownAbstractValues
    }

    private fun recordAbstractValues(root: SmtValue, rememberComposites: Boolean = false) {
        when (root) {
            is SmtValue.Boolean, is SmtValue.Integer, is SmtValue.Real, is SmtValue.BitVector -> return
            is SmtValue.Uninterpreted -> {
                recordAbstractIdentity(root.identity, root.sort)
                return
            }
            else -> Unit
        }
        val rootKey = IdentityKey(root)
        if (!rememberComposites && rootKey in modelCompositeKeys) return
        val work = ArrayDeque<SmtValue>()
        val visited = HashSet<IdentityKey>()
        work.addLast(root)
        while (work.isNotEmpty()) {
            checkpoint()
            val value = work.removeLast()
            when (value) {
                is SmtValue.Boolean, is SmtValue.Integer, is SmtValue.Real, is SmtValue.BitVector -> continue
                is SmtValue.Uninterpreted -> recordAbstractIdentity(value.identity, value.sort)
                else -> {
                    val key = IdentityKey(value)
                    if (!rememberComposites && key in modelCompositeKeys) continue
                    if (!visited.add(key)) continue
                    if (rememberComposites) modelCompositeKeys.add(key)
                    work.addAll(value.parts())
                }
            }
        }
    }

    private fun recordAbstractIdentity(identity: String, sort: SmtSort) {
        val name = symbol(identity)
        val previous = knownAbstractValues.put(name, sort)
        if (previous != sort) {
            abstractValueOrder.add(name to sort)
            if (queryScopeInitialized) queryScope.modelValue(name, sort)
        }
    }

    override fun evaluate(term: SExpr): String = interruptible {
        val scope = queryScope
        val mark = scope.mark()
        val closed = try {
            scope.withActiveModelValues {
                val query = prepareSmtSessionQueries(scope, listOf(term), control)
                sorted(smtWithDefinitions(query.terms.single(), query.definitions), scope)
                    ?: unavailable("query is not a closed well-sorted term")
            }
        } finally {
            scope.rollback(mark)
        }
        val value = coerce(evaluateValue(closed), closed.sort)
        recordAbstractValues(value)
        value.toSmtLib()
    }

    // Whether this interpretation satisfies [assertion], a closed term over the source, or null when the retained
    // values or their exact arithmetic do not settle it.
    fun truth(assertion: SExpr): Boolean? = try {
        certifiedOr(withheld = null, invalid = null) {
            interruptible {
                sorted(assertion, sourceScope)?.let { evaluateValue(it) as? SmtValue.Boolean }?.value
            }
        }
    } catch (_: UnsupportedSmtException) {
        null
    } catch (_: PolynomialSourceRepresentationDeclined) {
        null
    }

    private inline fun <T> interruptible(block: () -> T): T = try {
        block()
    } catch (error: ArithmeticInterrupted) {
        throw CancellationException("SMT model evaluation interrupted", error)
    } catch (error: PolynomialSourceInterrupted) {
        throw CancellationException("SMT model evaluation interrupted", error)
    }

    private fun sorted(term: SExpr, scope: SmtLibScope, parameters: Map<String, SmtSort> = emptyMap(),
        substitution: Map<String, SmtSort> = emptyMap()): SortedTerm? {
        val expression = copyExpression(term)
        val sorts = HashMap<SmtExpressionIdentity, SmtSort>()
        val sort = scope.termSort(expression, parameters, sorts, substitution) ?: return null
        return SortedTerm(expression, sorts, sort)
    }

    private fun definitionBody(definition: Definition, parameters: List<SmtSort>, result: SmtSort): SortedTerm =
        definitionBodies.getOrPut(DefinitionRank(definition, parameters, result)) {
            val declaration = definition.declaration
            val substitution = sourceScope.sortParameters.associateWith { SmtSort.Bool } +
                smtRankSubstitution(declaration, parameters, result, sourceScope.sortParameters, control)
            sorted(definition.body, sourceScope, definition.parameters.zip(declaration.parameters).toMap(),
                substitution) ?: unavailable("helper body is not a well-sorted term")
        }

    private fun evaluateValue(term: SortedTerm): SmtValue {
        val work = ArrayDeque<FixedFrame>()
        val stack = ArrayDeque<SmtValue>()
        var active = FixedActivation(term.sorts)
        fun take(count: Int): List<SmtValue> = List(count) { stack.removeLast() }.reversed()

        // The work stack finishes a scope's body before it reaches the frame that ends the scope.
        fun bind(names: List<String>, bound: List<SmtValue>) {
            work += FixedFrame.Unbind(names, names.indices.map { active.locals.put(names[it], bound[it]) })
        }
        fun apply(head: SExpr, args: List<SmtValue>, result: SmtSort?) {
            val qualified = (head as? SExpr.SList)?.takeIf { it.headText == "as" }
            val selected = qualified?.items?.get(1) ?: head
            val name = (selected as? SExpr.Atom)?.text?.let(::symbol)
            val definition = definitions[name]
            if (definition != null) {
                if (args.size != definition.parameters.size) unavailable("function arity mismatch")
                val qualification = result ?: qualified?.let { sourceScope.sourceSort(it.items[2]) }
                val declaration = definition.declaration
                val rank = instantiateSmtRank(declaration.parameters, declaration.result,
                    sourceScope.sortParameters, args.map(::valueSort), qualification, control)
                    ?: unavailable("helper rank cannot be instantiated")
                val arguments = args.indices.map { coerce(args[it], rank.first[it]) }
                val call = FixedCall(definition, rank.first, rank.second, arguments.map(::callKey))
                val known = definitionResults[call]
                if (known != null) {
                    stack += known
                    return
                }
                val body = definitionBody(definition, rank.first, rank.second)
                work += FixedFrame.Return(active, call)
                work += FixedFrame.Coerce(rank.second)
                work += FixedFrame.Evaluate(body.expression)
                active = FixedActivation(body.sorts)
                for (index in arguments.indices) active.locals[definition.parameters[index]] = arguments[index]
            } else stack += operation(head, args, result)
        }
        work += FixedFrame.Evaluate(term.expression)
        while (work.isNotEmpty()) {
            checkpoint()
            val frame = work.removeLast()
            val result = (frame as? FixedFrame.Evaluate)?.let { active.sorts[SmtExpressionIdentity(it.expression)] }
            if (result == SmtSort.Real)
                work += FixedFrame.Coerce(SmtSort.Real)
            when (frame) {
                is FixedFrame.Evaluate -> when (val expression = frame.expression) {
                    is SExpr.Atom -> {
                        val literal = literalValue(expression.text)
                        if (literal != null) {
                            stack += literal
                            continue
                        }
                        val name = symbol(expression.text)
                        val local = active.locals[name]
                        when {
                            local != null -> stack += local
                            name in definitions -> apply(expression, emptyList(), result)
                            name in constructors -> stack += constructorValue(name, emptyList(), result)
                            name in declaredNames -> stack += function(name, emptyList(), result)
                            name in knownAbstractValues ->
                                stack += SmtValue.Uninterpreted(knownAbstractValues.getValue(name), expression.text)
                            name == "pi" -> stack += real(arithmetic.pi())
                            else -> stack += function(name, emptyList(), result)
                        }
                    }
                    is SExpr.SList -> when (expression.headText.orEmpty().let { syntax ->
                        val qualified = (expression.items.firstOrNull() as? SExpr.SList)
                            ?.takeIf { it.headText == "as" }
                        val selected = qualified?.items?.get(1) ?: expression.items.firstOrNull()
                        if ((selected as? SExpr.Atom)?.text?.let(::symbol) == "ite") "ite" else syntax
                    }) {
                        "let" -> {
                            val bindings = (expression.items[1] as SExpr.SList).items.map { it as SExpr.SList }
                            work += FixedFrame.Let(bindings.map { symbol((it.items[0] as SExpr.Atom).text) },
                                expression.items[2])
                            bindings.asReversed().forEach { work += FixedFrame.Evaluate(it.items[1]) }
                        }
                        "ite" -> {
                            work += FixedFrame.Choose(expression.items[2], expression.items[3])
                            work += FixedFrame.Evaluate(expression.items[1])
                        }
                        "match" -> {
                            work += FixedFrame.Match(expression.items[2] as SExpr.SList)
                            work += FixedFrame.Evaluate(expression.items[1])
                        }
                        "!" -> work += FixedFrame.Evaluate(expression.items[1])
                        "as" -> {
                            val selected = expression.items[1] as? SExpr.Atom
                            val local = selected?.takeIf { literalValue(it.text) == null }
                                ?.let { active.locals[symbol(it.text)] }
                            when {
                                local != null -> stack += local
                                selected != null && symbol(selected.text) in definitions ->
                                    apply(expression, emptyList(), result)
                                else -> stack += qualifiedConstant(expression, result)
                            }
                        }
                        "_" -> stack += indexed(expression, emptyList())
                        else -> {
                            work += FixedFrame.Apply(expression.items[0], expression.items.size - 1, result)
                            expression.items.drop(1).asReversed().forEach {
                                work += FixedFrame.Evaluate(it)
                            }
                        }
                    }
                }
                is FixedFrame.Let -> {
                    bind(frame.names, take(frame.names.size))
                    work += FixedFrame.Evaluate(frame.body)
                }
                is FixedFrame.Unbind -> for (index in frame.names.indices) {
                    val previous = frame.previous[index]
                    if (previous == null) active.locals.remove(frame.names[index])
                    else active.locals[frame.names[index]] = previous
                }
                is FixedFrame.Return -> {
                    active = frame.caller
                    definitionResults[frame.call] = stack.last()
                }
                is FixedFrame.Choose -> work += FixedFrame.Evaluate(
                    if (boolean(stack.removeLast())) frame.yes else frame.no)
                is FixedFrame.Apply -> apply(frame.head, take(frame.count), frame.result)
                is FixedFrame.Coerce -> stack.addLast(coerce(stack.removeLast(), frame.sort))
                is FixedFrame.Match -> {
                    val value = stack.removeLast() as SmtValue.Application
                    val scrutineeConstructors = sourceScope.datatypes.constructorNames(valueSort(value)) ?: constructors
                    var selected = false
                    for (case in frame.cases.items) {
                        val pair = case as SExpr.SList
                        val pattern = pair.items[0]
                        val constructor = if (pattern is SExpr.Atom) symbol(pattern.text)
                        else (pattern as SExpr.SList).head()
                        when {
                            constructor == constructorSymbol(value.constructor) -> {
                                val names = (pattern as? SExpr.SList)?.items?.drop(1).orEmpty().map {
                                    symbol((it as SExpr.Atom).text)
                                }
                                bind(names, value.arguments)
                            }
                            pattern is SExpr.Atom && constructor !in scrutineeConstructors ->
                                if (pattern.text != "_") bind(listOf(constructor), listOf(value))
                            else -> continue
                        }
                        work += FixedFrame.Evaluate(pair.items[1])
                        selected = true
                        break
                    }
                    if (!selected) unavailable("datatype match has no applicable case")
                }
            }
        }
        return stack.single()
    }

    // A composite argument counts as the same only when it is the same object, which spares its traversal.
    private fun callKey(value: SmtValue): Any = when (value) {
        is SmtValue.Application, is SmtValue.Array, is SmtValue.Function -> IdentityKey(value)
        else -> value
    }

    private fun coerce(value: SmtValue, sort: SmtSort): SmtValue =
        if (value is SmtValue.Integer && sort == SmtSort.Real) real(exact(value)) else value

    private fun operation(head: SExpr, args: List<SmtValue>, expected: SmtSort? = null): SmtValue {
        if (head is SExpr.SList) {
            if (head.headText == "_") return indexed(head, args)
            if (head.headText == "as") {
                val selected = head.items[1]
                val qualification = expected ?: sourceScope.sourceSort(head.items[2])
                if (selected is SExpr.SList) return indexed(selected, args)
                val name = symbol((selected as SExpr.Atom).text)
                if (name in constructors) return constructorValue(name, args, qualification)
                if (name in selectors) return selectorValue(name, args.single(), qualification)
                if (name == "const" && name !in declaredNames && qualification is SmtSort.Array) {
                    return SmtValue.Array(qualification, coerce(args.single(), qualification.element), emptyList())
                }
                return if (name in declaredNames) function(name, args, qualification)
                else operation(selected, args, expected).let {
                    if (qualification == SmtSort.Real && it is SmtValue.Integer) real(exact(it)) else it
                }
            }
            unavailable("invalid qualified operator")
        }
        val name = symbol((head as SExpr.Atom).text)
        if (name in declaredNames) return function(name, args, expected)
        if (name in constructors) return constructorValue(name, args, expected)
        if (name in selectors) return selectorValue(name, args.single(), expected)
        fun bool(value: Boolean) = SmtValue.Boolean(value)
        fun equality(a: SmtValue, b: SmtValue): Boolean = values.equal(a, b)
            ?: unavailable("model equality is not certified")
        fun compare(a: SmtValue, b: SmtValue): Int = arithmetic.compare(exact(a), exact(b))
            ?: unavailable("model comparison is not certified")
        val result = when (name) {
            "and" -> bool(args.all(::boolean))
            "or" -> bool(args.any(::boolean))
            "not" -> bool(!boolean(args.single()))
            "xor" -> bool(args.count(::boolean) % 2 == 1)
            "=>" -> bool(args.dropLast(1).any { !boolean(it) } || boolean(args.last()))
            "=" -> bool(args.zipWithNext().all { equality(it.first, it.second) })
            "distinct" -> bool(keys(args)?.let { it.toSet().size == it.size } ?: args.indices.all { i ->
                (i + 1 until args.size).all { j ->
                    !equality(args[i], args[j])
                }
            })
            "+" -> arithmetic(args, { xs -> xs.fold(BigFraction.ZERO) { a, b -> a + b } }) {
                arithmetic.add(it)
            }
            "*" -> arithmetic(args, { xs -> xs.fold(BigFraction.ONE) { a, b -> a * b } }) {
                arithmetic.multiply(it)
            }
            "-" -> arithmetic(args, { xs ->
                if (xs.size == 1) xs[0].negated() else xs.drop(1).fold(xs[0]) { a, b -> a - b }
            }) { xs ->
                if (xs.size == 1) arithmetic.negate(xs[0])
                else arithmetic.add(listOf(xs[0]) + xs.drop(1).map(arithmetic::negate))
            }
            "/" -> args.drop(1).fold(args[0]) { left, right ->
                if (compare(right, SmtValue.Integer("0")) == 0) underspecified("/", listOf(left, right))
                else real(arithmetic.multiply(listOf(exact(left), reciprocal(exact(right)))))
            }
            "div" -> args.drop(1).fold(args[0]) { a, b -> integerDivision(name, a, b) }
            "mod" -> integerDivision(name, args[0], args[1])
            "abs" -> if (compare(args.single(), SmtValue.Integer("0")) >= 0) args.single()
            else operation(SExpr.Atom("-"), args)
            "to_real" -> real(exact(args.single()))
            "to_int" -> SmtValue.Integer(floor(exact(args.single())).toString())
            "is_int" -> bool(compare(args.single(), SmtValue.Integer(floor(exact(args.single())).toString())) == 0)
            "^", "**" -> power(name, args)
            "<", "<=", ">", ">=" -> bool(args.zipWithNext().all { (a, b) ->
                val relation = compare(a, b)
                when (name) {
                    "<" -> relation < 0
                    "<=" -> relation <= 0
                    ">" -> relation > 0
                    else -> relation >= 0
                }
            })
            "exp", "log", "sin", "cos" -> real(arithmetic.function(
                ExactRealFunction.valueOf(name.uppercase()), exact(args.single())))
            "select" -> select(args[0] as SmtValue.Array, args[1])
            "store" -> smtArrayStore(args[0] as SmtValue.Array, args[1], args[2])
            else -> null
        }
        if (result != null) return result
        if (isSmtBitVectorOperator(name)) {
            return bitVector(name, emptyList(), args)
        }
        return function(name, args, null)
    }

    private fun integerDivision(name: String, left: SmtValue, right: SmtValue): SmtValue {
        val a = integer(left)
        val b = integer(right)
        return if (b.isZero()) underspecified(name, listOf(left, right)) else {
            var remainder = a.remainderOf(b)
            if (remainder.signum() < 0) remainder += b.abs()
            SmtValue.Integer((if (name == "mod") remainder else (a - remainder) / b).toString())
        }
    }

    private fun constructorValue(name: String, args: List<SmtValue>, qualification: SmtSort?): SmtValue {
        val registry = sourceScope.datatypes
        val sorts = args.map(::valueSort)
        val selected = constructorRanks.getOrPut(ConstructorRank(name, sorts, qualification)) {
            registry.resolve(name, sorts, qualification) ?: unavailable("constructor rank is not determined")
        }
        val fields = args.indices.map {
            checkpoint()
            coerce(args[it], selected.arguments[it])
        }
        return SmtValue.Application(registry.constructorName(selected.instance, selected.constructor), fields)
    }

    private fun constructorSymbol(text: String): String = constructorSymbols.getOrPut(text) {
        when (val identifier = SExprReader(text).readAll().single()) {
            is SExpr.Atom -> symbol(identifier.text)
            is SExpr.SList -> symbol((identifier.items[1] as SExpr.Atom).text)
        }
    }

    private fun selectorValue(name: String, argument: SmtValue, qualification: SmtSort?): SmtValue {
        val registry = sourceScope.datatypes
        val argumentSort = valueSort(argument)
        val operator = registry.resolve(name, listOf(argumentSort), qualification)
            ?.takeIf { it.selector != null } ?: unavailable("selector rank is not determined")
        val constructor = operator.instance.constructors[operator.constructor]
        if (argument is SmtValue.Application && constructorSymbol(argument.constructor) == symbol(constructor.name)) {
            return argument.arguments[requireNotNull(operator.selector)]
        }
        val key = smtSelectorInterpretationKey(name, argumentSort, operator.result)
        val retainedTable = retainedFunction(key)
        val interpretation = retainedTable ?: smtUnobservedSelectorInterpretation(
            registry, name, argumentSort, operator.result, values)
            ?: unavailable("the retained model has no total '$name' interpretation at this rank")
        return table(interpretation, listOf(argument))
    }

    private fun function(name: String, args: List<SmtValue>, result: SmtSort?): SmtValue =
        if (args.isEmpty()) constants.getOrPut(name to result) { interpretation(name, args, result) }
        else interpretation(name, args, result)

    private fun interpretation(name: String, args: List<SmtValue>, result: SmtSort?): SmtValue {
        val snapshot = originalSource
        val rank = schemas[name]?.let {
            instantiateSmtRank(it.parameters, it.result, sourceScope.sortParameters, args.map(::valueSort),
                result, control) ?: unavailable("function rank cannot be instantiated")
        }
        if (rank != null) {
            for (sort in rank.first + rank.second) sort.checkpointStructure { checkpoint() }
        }
        val candidates = interpretations[name].orEmpty().filter { (declaration, _) ->
            checkpoint()
            if (rank != null) {
                for (sort in declaration.parameters + declaration.result) sort.checkpointStructure { checkpoint() }
            }
            declaration.parameters.size == args.size &&
                (result == null || declaration.result == result) &&
                (rank == null || (declaration.parameters == rank.first && declaration.result == rank.second))
        }
        for ((declaration, value) in candidates) {
            if (!declaration.parameters.indices.all { accepts(declaration.parameters[it], args[it]) }) continue
            if (value !is SmtValue.Function) return value
            return table(value, args)
        }
        if (snapshot != null && rank != null) {
            val value = snapshot.polymorphicModel?.instantiate(name, rank.first, rank.second, values,
                ::familyPoint)
            if (value != null) return if (value is SmtValue.Function) table(value, args) else value
        }
        unavailable("the retained model has no interpretation for '$name'")
    }

    private fun valueSort(value: SmtValue): SmtSort = when (value) {
        is SmtValue.Boolean -> SmtSort.Bool
        is SmtValue.Integer -> SmtSort.Int
        is SmtValue.Real -> SmtSort.Real
        is SmtValue.BitVector -> SmtSort.BitVector(value.bits.length)
        is SmtValue.Array -> value.sort
        is SmtValue.Uninterpreted -> value.sort
        is SmtValue.Application -> constructorSorts[value.constructor] ?: applicationSort(value)
        is SmtValue.Function -> unavailable("functions cannot be first-order arguments")
    }

    // Only a constructor of a parametric datatype written without its sort needs the fields to tell the sort.
    private fun applicationSort(value: SmtValue.Application): SmtSort {
        val datatypes = sourceScope.datatypes
        val identifier = SExprReader(value.constructor).readAll().single()
        val sort = if (identifier is SExpr.SList && identifier.headText == "as")
            sourceScope.sourceSort(identifier.items[2])
        else {
            val name = symbol((identifier as SExpr.Atom).text)
            datatypes.monomorphicSort(name)
                ?: return datatypes.resolve(name, value.arguments.map(::valueSort))?.result
                    ?: unavailable("constructor result sort is not determined")
        }
        constructorSorts[value.constructor] = sort
        return sort
    }

    private fun familyPoint(sort: SmtSort, second: Boolean): SmtValue? {
        checkpoint()
        return when (sort) {
            is SmtSort.Array -> familyPoint(sort.element, second)?.let { SmtValue.Array(sort, it, emptyList()) }
            is SmtSort.Uninterpreted -> {
                val registry = originalSource?.typed?.datatypes
                if (registry?.instance(sort) != null) registry.modelPoint(sort, second, values)
                else smtPolymorphicPoint(sort, second, values)
            }
            else -> smtPolymorphicPoint(sort, second, values)
        }
    }

    private fun copyExpression(root: SExpr): SExpr {
        // Rank metadata must distinguish syntax occurrences shared across lexical scopes.
        return foldTree(root, { checkpoint() }, { (it as? SExpr.SList)?.items.orEmpty() }) { node, operands ->
            when (node) {
                is SExpr.Atom -> SExpr.Atom(node.text)
                is SExpr.SList -> SExpr.SList(operands.toMutableList())
            }
        }
    }

    private fun keys(arguments: List<SmtValue>): List<Any>? {
        return arguments.map { values.equalityKey(it) ?: return null }
    }

    private fun table(table: SmtValue.Function, args: List<SmtValue>): SmtValue {
        if (table.entries.isEmpty()) return table.default
        val results = tableIndexes.getOrPut(IdentityKey(table)) { TableIndex(indexTable(table)) }.results
        val key = if (results == null) null else keys(args)
        if (results != null && key != null) return results[key] ?: table.default
        for ((arguments, result) in table.entries) {
            checkpoint()
            var matches = true
            for (index in arguments.indices) {
                val same = values.equal(arguments[index], args[index])
                    ?: unavailable("function argument equality is not certified")
                if (!same) {
                    matches = false
                    break
                }
            }
            if (matches) return result
        }
        return table.default
    }

    private fun indexTable(table: SmtValue.Function): Map<List<Any>, SmtValue>? {
        val results = HashMap<List<Any>, SmtValue>()
        for ((arguments, result) in table.entries) {
            checkpoint()
            results.getOrPut(keys(arguments) ?: return null) { result }
        }
        return results
    }

    private fun underspecified(name: String, args: List<SmtValue>): SmtValue {
        val interpretation = retainedFunction("@operation:$name")
            ?: unavailable("the retained model has no total '$name' interpretation")
        return table(interpretation, args)
    }

    private fun retainedFunction(key: String): SmtValue.Function? = try {
        retained.value(key) as? SmtValue.Function
    } catch (error: CancellationException) {
        // An interruption is an illegal state too, and must not read as a missing interpretation.
        throw error
    } catch (_: IllegalStateException) {
        null
    }

    private fun select(array: SmtValue.Array, index: SmtValue): SmtValue {
        // An array read once is searched, so a chain of stores does not retain an index for each of its links.
        if (!arraysRead.add(IdentityKey(array))) {
            val elements = arrayIndexes.getOrPut(IdentityKey(array)) { ArrayIndex(indexArray(array)) }.elements
            val key = if (elements == null) null else values.equalityKey(index)
            if (elements != null && key != null) return elements[key] ?: array.default
        }
        for ((key, value) in array.entries.asReversed()) {
            checkpoint()
            val same = values.equal(key, index) ?: unavailable("array index equality is not certified")
            if (same) return value
        }
        return array.default
    }

    private fun indexArray(array: SmtValue.Array): Map<Any, SmtValue>? {
        val elements = HashMap<Any, SmtValue>()
        for ((index, value) in array.entries) {
            checkpoint()
            elements[values.equalityKey(index) ?: return null] = value
        }
        return elements
    }

    private fun qualifiedConstant(expression: SExpr.SList, result: SmtSort?): SmtValue {
        val selected = expression.items[1]
        val sort = result ?: sourceScope.sourceSort(expression.items[2])
        if (selected is SExpr.SList) return indexed(selected, emptyList())
        literalValue((selected as SExpr.Atom).text)?.let { return it }
        val name = symbol(selected.text)
        if (name.startsWith('@')) return SmtValue.Uninterpreted(sort, selected.text)
        if (name in constructors) return constructorValue(name, emptyList(), sort)
        if (name in declaredNames) return function(name, emptyList(), sort)
        if (name == "pi") return real(arithmetic.pi())
        return function(name, emptyList(), sort)
    }

    private fun indexed(identifier: SExpr.SList, args: List<SmtValue>): SmtValue {
        val name = symbol((identifier.items[1] as SExpr.Atom).text)
        if (name == "is") {
            val constructor = symbol((identifier.items[2] as SExpr.Atom).text)
            val value = args.single() as SmtValue.Application
            return SmtValue.Boolean(constructorSymbol(value.constructor) == constructor)
        }
        if (name.startsWith("bv") && args.isEmpty()) {
            val width = (identifier.items[2] as SExpr.Atom).text.toInt()
            return SmtValue.BitVector(smtBitVectorNumeralBits(name.drop(2), width, ::checkpoint)
                ?: unavailable("bitvector numeral exceeds its declared width"))
        }
        if (name == "divisible") {
            val divisor = parseBigInt((identifier.items[2] as SExpr.Atom).text)
            return SmtValue.Boolean(integer(args.single()).remainderOf(divisor).isZero())
        }
        val indices = identifier.items.drop(2).map { item ->
            val number = parseBigInt((item as SExpr.Atom).text)
            if (name in setOf("rotate_left", "rotate_right")) {
                val width = (args.single() as SmtValue.BitVector).bits.length
                number.remainderOf(parseBigInt(width.toString())).toString().toInt()
            } else number.toString().toInt()
        }
        return bitVector(name, indices, args)
    }

    private fun bitVector(name: String, indices: List<Int>, args: List<SmtValue>): SmtValue {
        val converted = args.map { value ->
            when (value) {
                is SmtValue.BitVector -> SmtBitVectorValue.Bits(value.bits.reversed().map { it == '1' })
                is SmtValue.Boolean -> SmtBitVectorValue.Boolean(value.value)
                is SmtValue.Integer -> SmtBitVectorValue.Integer(parseBigInt(value.value))
                else -> unavailable("bitvector operand has the wrong sort")
            }
        }
        return when (val value = evaluateSmtBitVector(name, indices, converted, ::checkpoint)) {
            is SmtBitVectorValue.Bits -> SmtValue.BitVector(value.bits.asReversed().joinToString("") {
                if (it) "1" else "0"
            })
            is SmtBitVectorValue.Boolean -> SmtValue.Boolean(value.value)
            is SmtBitVectorValue.Integer -> SmtValue.Integer(value.value.toString())
        }
    }

    private fun arithmetic(
        args: List<SmtValue>, rational: (List<BigFraction>) -> BigFraction,
        exact: (List<ExactRealValue>) -> ExactRealValue,
    ): SmtValue = if (args.all { it is SmtValue.Integer }) {
        SmtValue.Integer(rational(args.map { BigFraction.ofInteger(integer(it)) }).num.toString())
    } else real(exact(args.map(::exact)))

    private fun exact(value: SmtValue): ExactRealValue = when (value) {
        is SmtValue.Integer -> arithmetic.rational(BigFraction.ofInteger(parseBigInt(value.value)))
        is SmtValue.Real -> values.exactReal(value) ?: unavailable("real model value has no retained exact authority")
        else -> unavailable("expected an arithmetic model value")
    }
    private fun exactLiteral(text: String): ExactRealValue = smtRationalValue(text, control)
        ?: unavailable("invalid exact real literal")
    private fun literalValue(text: String): SmtValue? = when (sourceScope.literalSort(text)) {
        SmtSort.Bool -> SmtValue.Boolean(symbol(text) == "true")
        SmtSort.Int -> SmtValue.Integer(text)
        SmtSort.Real -> real(exactLiteral(text))
        is SmtSort.BitVector -> text.drop(2).let { digits ->
            SmtValue.BitVector(if (text.startsWith("#b")) digits else smtHexadecimalBits(digits) {})
        }
        else -> null
    }
    private fun real(value: ExactRealValue): SmtValue.Real = SmtValue.Real(smtSymbolicTerm(value, control)).also {
        authorities[it] = value
    }
    private fun reciprocal(value: ExactRealValue): ExactRealValue {
        value.algebraic?.let { return arithmetic.scalar(arithmetic.algebraic.reciprocal(it)) }
        val sign = arithmetic.compare(value, arithmetic.rational(BigFraction.ZERO))
            ?: unavailable("divisor sign is not certified")
        if (sign == 0) unavailable("zero divisor requires a retained interpretation")
        val magnitude = if (sign < 0) arithmetic.negate(value) else value
        val inverse = arithmetic.function(ExactRealFunction.EXP,
            arithmetic.negate(arithmetic.function(ExactRealFunction.LOG, magnitude)))
        return if (sign < 0) arithmetic.negate(inverse) else inverse
    }
    private fun floor(value: ExactRealValue): com.eignex.util.numbers.BigInt {
        value.rational?.let { return it.floorInteger() }
        var terms = 4
        while (true) {
            checkpoint()
            val interval = arithmetic.enclose(value, terms)
            val low = interval.lower.floorInteger()
            val high = interval.upper.floorInteger()
            if (low == high) return low
            val endpoint = arithmetic.rational(BigFraction.ofInteger(high))
            if (arithmetic.compare(value, endpoint, maximumTerms = terms) == 0) return high
            if (terms > ExactRealArithmetic.MAX_ENCLOSURE_TERMS / 2) {
                unavailable("floor certification exceeded representable precision")
            }
            terms *= 2
        }
    }
    private fun power(name: String, args: List<SmtValue>): SmtValue {
        var exponent = integer(args[1])
        val two = BIG_ONE + BIG_ONE
        if (name == "**" && exponent.signum() < 0) {
            val base = integer(args[0])
            val result = when {
                base == BIG_ONE -> BIG_ONE
                base == -BIG_ONE -> if (exponent.remainderOf(two).isZero()) BIG_ONE else -BIG_ONE
                else -> BIG_ZERO
            }
            return SmtValue.Integer(result.toString())
        }
        if (exponent.signum() < 0) unavailable("negative real power is outside this extension")
        if (args[0] is SmtValue.Integer) {
            var base = integer(args[0])
            when {
                exponent.isZero() || base == BIG_ONE -> return SmtValue.Integer("1")
                base.isZero() -> return SmtValue.Integer("0")
                base == -BIG_ONE -> return SmtValue.Integer(if (exponent.remainderOf(two).isZero()) "1" else "-1")
            }
            var result = BIG_ONE
            while (exponent > BIG_ZERO) {
                checkpoint()
                if (!exponent.remainderOf(two).isZero()) {
                    val bits = result.magnitudeBitLength().toLong() + base.magnitudeBitLength().toLong()
                    checkpoint(maxOf(1L, bits / Long.SIZE_BITS))
                    if (bits > Int.MAX_VALUE) unavailable("integer power exceeds representable bit width")
                    result *= base
                }
                exponent /= two
                if (exponent > BIG_ZERO) {
                    val bits = base.magnitudeBitLength().toLong() * 2L
                    checkpoint(maxOf(1L, bits / Long.SIZE_BITS))
                    if (bits > Int.MAX_VALUE) unavailable("integer power exceeds representable bit width")
                    base *= base
                }
            }
            return SmtValue.Integer(result.toString())
        }
        val exactBase = exact(args[0])
        exponent.toString().toIntOrNull()?.let { return real(arithmetic.power(exactBase, it)) }
        var result = arithmetic.rational(BigFraction.ONE)
        for (digit in exponent.toString()) {
            checkpoint()
            result = arithmetic.power(result, 10)
            val step = digit.digitToInt()
            if (step != 0) result = arithmetic.multiply(listOf(result, arithmetic.power(exactBase, step)))
        }
        return real(result)
    }
    private fun datatype(expression: SExpr) {
        val body = expression as SExpr.SList
        val declarations = if (body.head() == "par") (body.items[2] as SExpr.SList).items else body.items
        for (item in declarations) {
            val constructor = item as SExpr.SList
            val name = symbol((constructor.items[0] as SExpr.Atom).text)
            constructors += name
            constructor.items.drop(1).forEachIndexed { index, field ->
                val selector = symbol(((field as SExpr.SList).items[0] as SExpr.Atom).text)
                selectors[selector] = selectors[selector].orEmpty() + (name to index)
            }
        }
    }
    private fun accepts(sort: SmtSort, value: SmtValue): Boolean = when (sort) {
        SmtSort.Bool -> value is SmtValue.Boolean
        SmtSort.Int -> value is SmtValue.Integer
        SmtSort.Real -> numeric(value)
        is SmtSort.BitVector -> value is SmtValue.BitVector && value.bits.length == sort.width
        is SmtSort.Array -> value is SmtValue.Array && value.sort == sort
        is SmtSort.Uninterpreted -> (value is SmtValue.Uninterpreted && value.sort == sort) ||
            (value is SmtValue.Application && valueSort(value) == sort)
    }
    private fun boolean(value: SmtValue): Boolean = (value as? SmtValue.Boolean)?.value
        ?: unavailable("expected a Boolean model value")
    private fun integer(value: SmtValue) = parseBigInt((value as? SmtValue.Integer)?.value
        ?: unavailable("expected an integer model value"))
    private fun numeric(value: SmtValue): Boolean = value is SmtValue.Integer || value is SmtValue.Real
    private fun symbol(text: String): String = smtSymbol(text)
    private fun SExpr.SList.head(): String = headText?.let(::symbol).orEmpty()
    private fun unavailable(message: String): Nothing = throw UnsupportedSmtException(message)
    private fun checkpoint(units: Long = 1) {
        retained.checkpoint(units)
        if (retained.cancellation !== control && control.stoppedAfter(units)) {
            throw CancellationException("SMT model evaluation interrupted")
        }
    }
}

private data class FixedCall(
    val definition: Any, val parameters: List<SmtSort>, val result: SmtSort, val arguments: List<Any>,
)

// The sorts of the terms under evaluation, with the local variables in scope there.
private class FixedActivation(val sorts: Map<SmtExpressionIdentity, SmtSort>) {
    val locals = HashMap<String, SmtValue>()
}

private sealed interface FixedFrame {
    data class Evaluate(val expression: SExpr) : FixedFrame
    data class Apply(val head: SExpr, val count: Int, val result: SmtSort?) : FixedFrame
    data class Choose(val yes: SExpr, val no: SExpr) : FixedFrame
    data class Let(val names: List<String>, val body: SExpr) : FixedFrame
    data class Unbind(val names: List<String>, val previous: List<SmtValue?>) : FixedFrame
    data class Match(val cases: SExpr.SList) : FixedFrame
    data class Coerce(val sort: SmtSort) : FixedFrame
    class Return(val caller: FixedActivation, val call: FixedCall) : FixedFrame
}
