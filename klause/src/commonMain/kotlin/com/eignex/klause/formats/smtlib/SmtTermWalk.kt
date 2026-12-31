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

    operator fun set(name: String, binding: SmtBinding<T, S>) {
        entries[name] = Entry(size++, binding)
    }

    fun visible(name: String, cutoff: Int): SmtBinding<T, S>? =
        entries[name]?.takeIf { it.version < cutoff }?.binding
}

// Evaluates SMT-LIB terms to values of type [T] without recursion, however deeply they nest.
// The walk owns the work and value stacks, lexical scopes, `let` and macro expansion. A client supplies the atoms,
// the operators and what coercion and definedness mean for its values. Work is last in, first out: whatever
// an [application] schedules last runs first. Each piece of work costs one [step].
internal abstract class SmtTermWalk<T : Any, S>(
    protected val cancellation: ExecutionControl,
    private val bindings: SmtBindings<T, S> = SmtBindings(),
    private val stepUnits: Long = 1,
) {
    private class Scope<T>(val visible: Int) {
        val locals = HashMap<String, ArrayDeque<T>>()
    }

    private sealed interface Work {
        class Evaluate(val expression: SExpr) : Work
        class Run(val action: () -> Unit) : Work
    }

    private data class MacroCall<S>(val macro: SmtMacro<S>, val arguments: List<Any>)

    private val work = ArrayDeque<Work>()
    private val values = ArrayDeque<T>()
    private val cachedMacros = HashMap<MacroCall<S>, T>()
    private var scope = Scope<T>(0)

    // The value of a lexical literal, or `null` when [node] is a symbol.
    protected abstract fun literal(node: SExpr.Atom): T?

    // The value of a symbol that neither a local, a global value nor a nullary macro binds.
    protected abstract fun unbound(node: SExpr.Atom): T

    // Schedules the work that evaluates any list other than `let` and `!`.
    protected abstract fun application(node: SExpr.SList)

    // Converts [value] to [sort], rejecting it when it cannot have that sort.
    protected open fun coerce(value: T, sort: S): T = value

    // Cache key for a macro argument; subclasses with recursive AST values override this to avoid tree traversal.
    protected open fun callKey(value: T): Any = value

    // Whether [retain] runs for each `let` and macro call.
    protected open val retainsDomains: Boolean get() = false

    // Keeps [value] undefined wherever one of the bound [arguments] is, even if the body never reads it.
    protected open fun retain(value: T, arguments: List<T>): T = value

    protected fun step() = cancellation.polynomialSourceCheckpoint(stepUnits)

    // Evaluates [root] against the globals bound before [visible], with [locals] in scope.
    fun evaluate(root: SExpr, visible: Int = bindings.size, locals: Map<String, T> = emptyMap()): T {
        work.clear()
        values.clear()
        scope = Scope(visible)
        for ((name, value) in locals) scope.locals[name] = ArrayDeque(listOf(value))
        schedule(root)
        while (work.isNotEmpty()) {
            step()
            when (val next = work.removeLast()) {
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

    private fun schedule(expression: SExpr) {
        work.addLast(Work.Evaluate(expression))
    }

    private fun defer(action: () -> Unit) {
        work.addLast(Work.Run(action))
    }

    // Evaluates [arguments] from left to right and hands their values to [action].
    protected fun withOperands(arguments: List<SExpr>, action: (List<T>) -> Unit) {
        defer { action(pop(arguments.size)) }
        for (argument in arguments.asReversed()) schedule(argument)
    }

    private fun coerceLater(sort: S) = defer { push(coerce(values.removeLast(), sort)) }

    protected fun push(value: T) = values.addLast(value)

    private fun pop(count: Int): List<T> = List(count) { values.removeLast() }.reversed()

    protected fun visible(name: String): SmtBinding<T, S>? = bindings.visible(name, scope.visible)

    protected fun lookup(name: String): T? = scope.locals[name]?.lastOrNull() ?: visible(name)?.value

    private fun bind(names: List<String>, bound: List<T>) {
        for (index in names.indices) {
            scope.locals.getOrPut(names[index]) { ArrayDeque() }.addLast(bound[index])
        }
    }

    private fun unbind(names: List<String>) {
        for (index in names.lastIndex downTo 0) {
            val stack = scope.locals[names[index]] ?: continue
            stack.removeLast()
            if (stack.isEmpty()) scope.locals.remove(names[index])
        }
    }

    // Expands [macro] with [arguments] evaluated in the caller's scope, reusing calls with equal arguments.
    protected fun call(macro: SmtMacro<S>, arguments: List<SExpr>) {
        if (arguments.size != macro.parameters.size) smtUnsupported("wrong macro arity")
        if (arguments.isEmpty()) return callNullary(macro)
        withOperands(arguments) { evaluated ->
            val bound = evaluated.mapIndexed { index, argument ->
                coerce(argument, macro.sorts[index])
            }
            val key = MacroCall(macro, bound.map(::callKey))
            val cached = cachedMacros[key]
            if (cached != null) {
                push(if (retainsDomains) retain(cached, evaluated) else cached)
                return@withOperands
            }
            retainLater(evaluated)
            cacheLater(key)
            enter(macro)
            bind(macro.parameters, bound)
        }
    }

    private fun callNullary(macro: SmtMacro<S>) {
        val key = MacroCall(macro, emptyList())
        cachedMacros[key]?.let { return push(it) }
        cacheLater(key)
        enter(macro)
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
        withOperands(pairs.map { it.items[1] }) { bound ->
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
        scope = Scope(macro.visible)
        schedule(macro.body)
    }

    private fun cacheLater(key: MacroCall<S>) = defer { cachedMacros[key] = values.last() }

    private fun retainLater(arguments: List<T>) {
        if (retainsDomains) defer { push(retain(values.removeLast(), arguments)) }
    }
}
