package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl

// A definition expanded where it is used. Its body sees the globals bound before [visible], and its parameters.
internal class SmtMacro<S>(
    val parameters: List<String>,
    val sorts: List<S>,
    val result: S,
    val body: SExpr,
    val visible: Int,
    val usage: SmtBindingUsage = SmtBindingUsage(BooleanArray(parameters.size), emptyMap()),
)

// What a global name stands for.
internal class SmtBinding<T, S>(val value: T? = null, val macro: SmtMacro<S>? = null)

// Global names in declaration order. An earlier [size] stays a valid visibility cutoff, also for a redeclared name.
internal class SmtBindings<T, S> {
    private class Entry<T, S>(val version: Int, val binding: SmtBinding<T, S>)

    private val entries = HashMap<String, Entry<T, S>>()

    // How many declarations were made, redeclarations included.
    var size = 0
        private set

    operator fun contains(name: String): Boolean = name in entries

    operator fun get(name: String): SmtBinding<T, S>? = entries[name]?.binding

    operator fun set(name: String, binding: SmtBinding<T, S>) {
        entries[name] = Entry(size++, binding)
    }

    fun visible(name: String, cutoff: Int): SmtBinding<T, S>? =
        entries[name]?.takeIf { it.version < cutoff }?.binding
}

// Evaluates SMT-LIB terms to values of type [T] without recursion, however deeply they nest.
// The walk owns the work and value stacks, lexical scopes, `let` and macro expansion. A client supplies the atoms,
// the operators and what sharing, coercion and definedness mean for its values. Work is last in, first out: whatever
// an [application] schedules last runs first. Each piece of work costs one [step].
internal abstract class SmtTermWalk<T : Any, S>(
    protected val cancellation: ExecutionControl,
    protected val bindings: SmtBindings<T, S> = SmtBindings(),
    private val stepUnits: Long = 1,
) {
    private class Scope<T>(val visible: Int, val usage: SmtBindingUsage) {
        val locals = HashMap<String, ArrayDeque<T>>()
    }

    private sealed class Work(val guard: SExpr?) {
        class Evaluate(val expression: SExpr, guard: SExpr?) : Work(guard)
        class Run(val action: () -> Unit, guard: SExpr?) : Work(guard)
    }

    private data class MacroCall<S>(val macro: SmtMacro<S>, val arguments: List<Any>)

    // Whether any walked term may contain a `let`, whose bindings then need a sharing analysis.
    private var hasLet = false

    // The condition under which the current term is reached, or `null` when it always is.
    protected var guard: SExpr? = null
        private set

    private val work = ArrayDeque<Work>()
    private val values = ArrayDeque<T>()
    private val cachedMacros = HashMap<MacroCall<S>, T>()
    private var scope = Scope<T>(0, SmtBindingUsage.EMPTY)

    // The value of a lexical literal, or `null` when [node] is a symbol.
    protected abstract fun literal(node: SExpr.Atom): T?

    // The value of a symbol that neither a local, a global value nor a nullary macro binds.
    protected abstract fun unbound(node: SExpr.Atom): T

    // Schedules the work that evaluates any list other than `let` and `!`.
    protected abstract fun application(node: SExpr.SList)

    // Converts [value] to [sort], rejecting it when it cannot have that sort.
    protected open fun coerce(value: T, sort: S): T = value

    // Names a value that is about to be used more than once.
    protected open fun share(value: T): T = value

    // Cache key for a macro argument; subclasses with recursive AST values override this to avoid tree traversal.
    protected open fun callKey(value: T): Any = value

    protected open fun cacheable(value: T): Boolean = true

    // Whether [retain] runs for each `let` and macro call.
    protected open val retainsDomains: Boolean get() = false

    // Keeps [value] undefined wherever one of the bound [arguments] is, even if the body never reads it.
    protected open fun retain(value: T, arguments: List<T>): T = value

    // Observes cancellation between bound names, without charging work.
    protected open fun poll() = Unit

    protected fun step() = cancellation.polynomialSourceCheckpoint(stepUnits)

    // Evaluates [root] against the globals bound before [visible], with [locals] in scope.
    fun evaluate(root: SExpr, visible: Int = bindings.size, locals: Map<String, T> = emptyMap()): T {
        work.clear()
        values.clear()
        guard = null
        scope = Scope(visible, usage(root, emptyList()))
        for ((name, value) in locals) scope.locals[name] = ArrayDeque(listOf(value))
        schedule(root)
        while (work.isNotEmpty()) {
            step()
            val next = work.removeLast()
            guard = next.guard
            when (next) {
                is Work.Run -> next.action()
                is Work.Evaluate -> when (val node = next.expression) {
                    is SExpr.Atom -> atom(node)
                    is SExpr.SList -> when ((node.items.firstOrNull() as? SExpr.Atom)?.text) {
                        "let" -> expandLet(node)
                        "!" -> schedule(node.items.getOrNull(1) ?: smtUnsupported("malformed annotation"))
                        else -> application(node)
                    }
                }
            }
        }
        return values.single()
    }

    protected fun schedule(expression: SExpr, guard: SExpr? = this.guard) {
        work.addLast(Work.Evaluate(expression, guard))
    }

    protected fun defer(action: () -> Unit) {
        work.addLast(Work.Run(action, guard))
    }

    // Evaluates [arguments] from left to right and hands their values to [action].
    protected fun withOperands(arguments: List<SExpr>, action: (List<T>) -> Unit) {
        defer { action(pop(arguments.size)) }
        for (argument in arguments.asReversed()) schedule(argument)
    }

    private fun coerceLater(sort: S) = defer { push(coerce(values.removeLast(), sort)) }

    protected fun push(value: T) = values.addLast(value)

    protected fun pop(count: Int): List<T> = List(count) { values.removeLast() }.reversed()

    protected fun visible(name: String): SmtBinding<T, S>? = bindings.visible(name, scope.visible)

    protected fun lookup(name: String): T? = scope.locals[name]?.lastOrNull() ?: visible(name)?.value

    private fun bind(names: List<String>, bound: List<T>) {
        for (index in names.indices) {
            poll()
            scope.locals.getOrPut(names[index]) { ArrayDeque() }.addLast(bound[index])
        }
    }

    private fun unbind(names: List<String>) {
        for (index in names.lastIndex downTo 0) {
            poll()
            val stack = scope.locals[names[index]] ?: continue
            stack.removeLast()
            if (stack.isEmpty()) scope.locals.remove(names[index])
        }
    }

    // Expands [macro] with [arguments] evaluated in the caller's scope, reusing unguarded calls with equal arguments.
    protected fun call(macro: SmtMacro<S>, arguments: List<SExpr>) {
        if (arguments.size != macro.parameters.size) smtUnsupported("wrong macro arity")
        if (arguments.isEmpty()) return callNullary(macro)
        withOperands(arguments) { evaluated ->
            val bound = evaluated.mapIndexed { index, argument ->
                val coerced = coerce(argument, macro.sorts[index])
                if (macro.usage.sharedParams[index]) share(coerced) else coerced
            }
            val key = if (guard == null) MacroCall(macro, bound.map(::callKey)) else null
            val cached = key?.let(cachedMacros::get)
            if (cached != null) {
                push(if (retainsDomains) retain(cached, evaluated) else cached)
                return@withOperands
            }
            retainLater(evaluated)
            if (key != null) {
                defer {
                    val value = share(values.removeLast())
                    if (cacheable(value)) cachedMacros[key] = value
                    push(value)
                }
            }
            enter(macro)
            bind(macro.parameters, bound)
        }
    }

    // Expands a [macro] without parameters, once for all the uses that no guard restricts.
    protected fun callNullary(macro: SmtMacro<S>) {
        if (macro.parameters.isNotEmpty()) smtUnsupported("wrong macro arity")
        if (guard == null) {
            val key = MacroCall(macro, emptyList())
            cachedMacros[key]?.let { return push(it) }
            defer {
                val value = share(values.removeLast())
                if (cacheable(value)) cachedMacros[key] = value
                push(value)
            }
        }
        enter(macro)
    }

    // Binds [name] to a macro that sees every global bound so far.
    protected fun define(name: String, parameters: List<String>, sorts: List<S>, result: S, body: SExpr) {
        bindings[name] = SmtBinding(macro = SmtMacro(parameters, sorts, result, body, bindings.size,
            usage(body, parameters)))
    }

    // Binds the name that a well-formed `define-fun` introduces.
    protected fun define(command: SExpr.SList, sort: (SExpr) -> S) {
        val parameters = (command.items[2] as SExpr.SList).items.map {
            poll()
            it as SExpr.SList
        }
        define(command.polynomialName(1), parameters.map { it.polynomialName(0) },
            parameters.map { sort(it.items[1]) }, sort(command.items[3]), command.items[4])
    }

    // Every symbol of [commands], which also settles [hasLet].
    protected fun collectNames(commands: List<SExpr>): HashSet<String> {
        val names = HashSet<String>()
        commands.forEachAtom(::step) {
            if (it.text == "let") hasLet = true
            names += smtSymbol(it.text)
        }
        return names
    }

    private fun atom(node: SExpr.Atom) {
        val name = smtSymbol(node.text)
        val value = literal(node) ?: lookup(name)
        if (value != null) return push(value)
        val macro = visible(name)?.macro?.takeIf { it.parameters.isEmpty() }
        if (macro != null) callNullary(macro) else push(unbound(node))
    }

    private fun expandLet(node: SExpr.SList) {
        node.polynomialSize(3)
        val list = node.items[1] as? SExpr.SList ?: smtUnsupported("malformed let bindings")
        val pairs = list.items.map { pair ->
            (pair as? SExpr.SList)?.takeIf { it.items.size == 2 } ?: smtUnsupported("malformed let binding")
        }
        val names = pairs.map { it.polynomialName(0) }
        if (names.toSet().size != names.size) smtUnsupported("duplicate let binding")
        val shared = scope.usage.sharedLetBindings(node)
        withOperands(pairs.map { it.items[1] }) { evaluated ->
            val bound = if (shared == null) evaluated else evaluated.mapIndexed { index, value ->
                if (shared[index]) share(value) else value
            }
            retainLater(bound)
            defer { unbind(names) }
            bind(names, bound)
            schedule(node.items[2])
        }
    }

    private fun enter(macro: SmtMacro<S>) {
        val caller = scope
        coerceLater(macro.result)
        defer { scope = caller }
        scope = Scope(macro.visible, macro.usage)
        schedule(macro.body)
    }

    private fun retainLater(arguments: List<T>) {
        if (retainsDomains) defer { push(retain(values.removeLast(), arguments)) }
    }

    private fun usage(body: SExpr, parameters: List<String>): SmtBindingUsage =
        if (hasLet || parameters.isNotEmpty()) analyzeSmtBindingUsage(body, parameters, ::step)
        else SmtBindingUsage.EMPTY
}
