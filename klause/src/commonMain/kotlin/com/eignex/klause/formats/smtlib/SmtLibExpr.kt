package com.eignex.klause.formats.smtlib

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.LinComb
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.lowering.reifyLinear
import com.eignex.klause.lowering.trueLit

private sealed interface AssertionFrame {
    class Visit(val expression: SExpr) : AssertionFrame
    class RestoreBindings(val scope: Compiler.Builder.BindingScope) : AssertionFrame
    object PopScope : AssertionFrame
}

// An explicit worklist keeps deep `and`/`let` nesting off the stack. Relations, arithmetic equalities and
// `distinct` post directly; everything else is reified and forced true.
internal fun Compiler.Builder.assert(top: SExpr) = withScopedBindings {
    val work = ArrayDeque<AssertionFrame>()
    work.addLast(AssertionFrame.Visit(top))
    while (work.isNotEmpty()) {
        sourceCancellation.polynomialSourceCheckpoint(1)
        var node = when (val frame = work.removeLast()) {
            is AssertionFrame.Visit -> frame.expression
            is AssertionFrame.PopScope -> {
                popLetScope()
                continue
            }
            is AssertionFrame.RestoreBindings -> {
                bindingScope = frame.scope
                continue
            }
        }
        var lets = 0
        while (node is SExpr.SList && (node.items.firstOrNull() as? SExpr.Atom)?.text == "let") {
            pushLetScope(node.items[1])
            lets++
            node = node.items[2]
        }
        // Pop markers go under the conjuncts, so the scope stays active while they are processed.
        repeat(lets) { work.addLast(AssertionFrame.PopScope) }
        // A `let`-bound Bool with no literal yet is asserted through this loop rather than reified, so it
        // allocates no auxiliary literal. Once its literal exists the binding is shared.
        if (node is SExpr.Atom) {
            val bound = lookup(node.text)
            val src = bound?.takeIf { it.isBool && it.lit == null }?.srcBool
            if (src != null) {
                val sourceScope = checkNotNull(bound.sourceScope)
                bound.srcBool = null
                bound.sourceScope = null
                bound.lit = trueLit()
                work.addLast(AssertionFrame.RestoreBindings(bindingScope))
                bindingScope = Compiler.Builder.BindingScope(sourceScope)
                work.addLast(AssertionFrame.Visit(src))
                continue
            }
        }
        if (node is SExpr.SList && node.items.isNotEmpty()) {
            val h = (node.items[0] as? SExpr.Atom)?.text
            val args = node.items.drop(1)
            when {
                h == "and" -> {
                    for (i in args.indices.reversed()) work.addLast(AssertionFrame.Visit(args[i]))
                    continue
                }

                // An asserted disjunction is a clause, so it needs no auxiliary literal. Empty `(or)` is false
                // and takes the general path.
                h == "or" && args.isNotEmpty() -> {
                    factors.add(Clause(IntArray(args.size) { compileBool(args[it]) }))
                    continue
                }

                // Right-associative `(=> a1 .. an)` asserts the clause `!a1 or .. or !a(n-1) or an`.
                h == "=>" && args.size >= 2 -> {
                    val consequent = args.last()
                    if (consequent is SExpr.SList && (consequent.items.firstOrNull() as? SExpr.Atom)?.text == "=" &&
                        consequent.items.size == 3 && !isArithmeticRelation(consequent)
                    ) {
                        val guards = IntArray(args.size - 1) { Lit.negate(compileBool(args[it])) }
                        val left = compileBool(consequent.items[1])
                        val right = compileBool(consequent.items[2])
                        if (left != right) {
                            if (left == Lit.negate(right)) {
                                factors.add(Clause(guards))
                            } else {
                                factors.add(Clause(IntArray(guards.size + 2) { idx ->
                                    when (idx) {
                                        guards.size -> Lit.negate(left)
                                        guards.size + 1 -> right
                                        else -> guards[idx]
                                    }
                                }))
                                factors.add(Clause(IntArray(guards.size + 2) { idx ->
                                    when (idx) {
                                        guards.size -> left
                                        guards.size + 1 -> Lit.negate(right)
                                        else -> guards[idx]
                                    }
                                }))
                            }
                        }
                        continue
                    }
                    val lits = IntArray(args.size) { compileBool(args[it]) }
                    for (k in 0 until lits.size - 1) lits[k] = Lit.negate(lits[k])
                    factors.add(Clause(lits))
                    continue
                }

                h == "<=" || h == "<" || h == ">=" || h == ">" -> {
                    if (isRealRelation(node)) assertRealLinear(node) else assertLinear(node)
                    continue
                }

                h == "=" && args.size >= 2 -> {
                    if (isArithmeticRelation(node)) {
                        if (isRealRelation(node)) assertRealLinear(node) else assertLinear(node)
                        continue
                    }
                    if (args.size == 2) {
                        assertBoolEquality(args[0], args[1])
                        continue
                    }
                }

                h == "distinct" -> {
                    assertDistinct(args)
                    continue
                }
            }
        }
        forceTrue(compileBool(node))
    }
}

private fun Compiler.Builder.directBoolVarLit(expr: SExpr): Int? {
    val atom = expr as? SExpr.Atom ?: return null
    val name = atom.text
    if (name == "true" || name == "false" || lookup(name) != null || name in macros) return null
    val variable = boolNames[name] ?: return null
    return Lit.make(variable, true)
}

private fun Compiler.Builder.assertBoolEquality(left: SExpr, right: SExpr) {
    val leftVar = directBoolVarLit(left)
    if (leftVar != null && right is SExpr.SList && assertBoolGateDefinition(leftVar, right)) return
    val rightVar = directBoolVarLit(right)
    if (rightVar != null && left is SExpr.SList && assertBoolGateDefinition(rightVar, left)) return
    val a = compileBool(left)
    val b = compileBool(right)
    if (a == b) return
    if (a == Lit.negate(b)) {
        forceTrue(Lit.negate(trueLit()))
        return
    }
    if (trueLitCache >= 0) {
        when {
            a == trueLitCache -> {
                forceTrue(b)
                return
            }
            b == trueLitCache -> {
                forceTrue(a)
                return
            }
            a == Lit.negate(trueLitCache) -> {
                forceTrue(Lit.negate(b))
                return
            }
            b == Lit.negate(trueLitCache) -> {
                forceTrue(Lit.negate(a))
                return
            }
        }
    }
    factors.add(Clause(intArrayOf(Lit.negate(a), b)))
    factors.add(Clause(intArrayOf(a, Lit.negate(b))))
}

private fun Compiler.Builder.assertBoolGateDefinition(gate: Int, definition: SExpr.SList): Boolean {
    if (definition.items.isEmpty()) return false
    val head = (definition.items[0] as? SExpr.Atom)?.text ?: return false
    val count = definition.items.size - 1
    when (head) {
        "not" -> if (count == 1) {
            val a = compileBool(definition.items[1])
            val negA = Lit.negate(a)
            if (gate == negA) return true
            if (gate == a) {
                forceTrue(Lit.negate(trueLit()))
                return true
            }
            factors.add(Clause(intArrayOf(Lit.negate(gate), negA)))
            factors.add(Clause(intArrayOf(gate, a)))
            return true
        }
        "and" -> if (count >= 2) {
            val lits = IntArray(count) { compileBool(definition.items[it + 1]) }
            val negGate = Lit.negate(gate)
            for (l in lits) factors.add(Clause(intArrayOf(negGate, l)))
            factors.add(Clause(IntArray(count + 1) { idx -> if (idx == 0) gate else Lit.negate(lits[idx - 1]) }))
            return true
        }
        "or" -> if (count >= 2) {
            val lits = IntArray(count) { compileBool(definition.items[it + 1]) }
            for (l in lits) factors.add(Clause(intArrayOf(gate, Lit.negate(l))))
            factors.add(Clause(IntArray(count + 1) { idx -> if (idx == 0) Lit.negate(gate) else lits[idx - 1] }))
            return true
        }
        "xor" -> if (count == 2) {
            val a = compileBool(definition.items[1])
            val b = compileBool(definition.items[2])
            val negGate = Lit.negate(gate)
            val negA = Lit.negate(a)
            val negB = Lit.negate(b)
            factors.add(Clause(intArrayOf(negGate, a, b)))
            factors.add(Clause(intArrayOf(negGate, negA, negB)))
            factors.add(Clause(intArrayOf(gate, negA, b)))
            factors.add(Clause(intArrayOf(gate, a, negB)))
            return true
        }
        "ite" -> if (count == 3) {
            val c = compileBool(definition.items[1])
            val x = compileBool(definition.items[2])
            val y = compileBool(definition.items[3])
            val negC = Lit.negate(c)
            val negGate = Lit.negate(gate)
            factors.add(Clause(intArrayOf(negC, Lit.negate(x), gate)))
            factors.add(Clause(intArrayOf(negC, x, negGate)))
            factors.add(Clause(intArrayOf(c, Lit.negate(y), gate)))
            factors.add(Clause(intArrayOf(c, y, negGate)))
            return true
        }
    }
    return false
}

internal fun Compiler.Builder.forceTrue(lit: Int) {
    if (trueLitCache >= 0 && lit == trueLitCache) {
        // Definition pruning can remove the cached unit, so keep its first source assertion.
        if (trueAssertionEmitted) return
        trueAssertionEmitted = true
    }
    factors.add(Clause(intArrayOf(lit)))
}

internal fun Compiler.Builder.compileBool(t: SExpr): Int = (evalTerm(t, Sort.BOOL) as Res.B).lit

internal fun Compiler.Builder.boolBinding(name: String, b: Compiler.Builder.Binding): Int {
    if (!b.isBool) throw UnsupportedSmtException("'$name' used as Bool but bound to an Int term")
    return boolLit(b)
}

internal fun Compiler.Builder.tseitinIte(c: Int, x: Int, y: Int): Int {
    if (x == y) return x
    if (trueLitCache >= 0) {
        val falseLit = Lit.negate(trueLitCache)
        when {
            c == trueLitCache -> return x
            c == falseLit -> return y
            x == trueLitCache -> return reifyOr(listOf(c, y))
            x == falseLit -> return reifyAnd(listOf(Lit.negate(c), y))
            y == trueLitCache -> return reifyOr(listOf(Lit.negate(c), x))
            y == falseLit -> return reifyAnd(listOf(c, x))
        }
    }
    return when {
        c == x -> reifyOr(listOf(c, y))
        c == Lit.negate(x) -> reifyAnd(listOf(Lit.negate(c), y))
        c == y -> reifyAnd(listOf(c, x))
        c == Lit.negate(y) -> reifyOr(listOf(Lit.negate(c), x))
        x == Lit.negate(y) -> reifyIff(c, x)
        else -> {
            val start = factors.size
            val r = Lit.make(newBool(), true)
            val negC = Lit.negate(c)
            val negR = Lit.negate(r)
            factors.add(Clause(intArrayOf(negC, Lit.negate(x), r)))
            factors.add(Clause(intArrayOf(negC, x, negR)))
            factors.add(Clause(intArrayOf(c, Lit.negate(y), r)))
            factors.add(Clause(intArrayOf(c, y, negR)))
            conditionalEqualities.definePredicate(Lit.variable(r), factors.subList(start, factors.size))
            r
        }
    }
}

internal fun <T> Compiler.Builder.chainEqToFirst(items: List<T>, relate: (T, T) -> Int): Int =
    reifyAnd((1 until items.size).map { relate(items[0], items[it]) })

internal class LetExprBinding(val expr: SExpr, val scope: LetExprScope?)

internal class LetExprScope(
    private val bindings: Map<String, LetExprBinding>,
    private val parent: LetExprScope?,
) {
    fun lookup(name: String): LetExprBinding? {
        var current: LetExprScope? = this
        while (current != null) {
            current.bindings[name]?.let { return it }
            current = current.parent
        }
        return null
    }
}

internal fun Compiler.Builder.extendLetExprScope(bindingList: SExpr, parent: LetExprScope?): LetExprScope {
    val list = bindingList as? SExpr.SList ?: throw UnsupportedSmtException("malformed let bindings")
    val map = HashMap<String, LetExprBinding>(list.items.size * 2)
    for (item in list.items) {
        val pair = item as? SExpr.SList ?: throw UnsupportedSmtException("malformed let binding")
        map[pair.atomAt(0, "let binding name")] = LetExprBinding(pair.argAt(1, "let binding value"), parent)
    }
    return LetExprScope(map, parent)
}

// Iterative so a deeply nested `ite`/`let` chain cannot overflow the stack.
internal fun Compiler.Builder.isBoolExpr(t: SExpr): Boolean {
    var node = t
    var local: LetExprScope? = null
    while (true) {
        sourceCancellation.polynomialSourceCheckpoint(1)
        when (node) {
            is SExpr.Atom -> {
                val bound = local?.lookup(node.text)
                if (bound != null) {
                    node = bound.expr
                    local = bound.scope
                    continue
                }
                lookup(node.text)?.let { return it.isBool }
                val m = macros[node.text]
                if (m != null && m.params.isEmpty()) return m.isBool
                return node.text == "true" || node.text == "false" ||
                    node.text in boolNames
            }

            is SExpr.SList -> when (val head = (node.items.firstOrNull() as? SExpr.Atom)?.text) {
                "and", "or", "not", "=>", "xor", "=", "distinct", "<", "<=", ">", ">=" -> return true
                "+", "-", "*", "/", "^", "to_real", "to_int", "abs", "div", "mod" -> return false
                "ite" -> node = node.argAt(2, "ite then branch")
                "let" -> {
                    local = extendLetExprScope(node.argAt(1, "let bindings"), local)
                    node = node.argAt(2, "let body")
                }
                else -> return macros[head]?.isBool ?: false
            }
        }
    }
}

internal fun Compiler.Builder.reifyEq(a: LinComb, b: LinComb): Int = reifyRelTerms(a, b, LinearOp.EQ)

internal fun Compiler.Builder.reifyRelTerms(a: LinComb, b: LinComb, op: LinearOp): Int {
    val (vars, coeffs, bound) = diff(a, b)
    return reifyLinear(coeffs, vars, op, bound)
}
