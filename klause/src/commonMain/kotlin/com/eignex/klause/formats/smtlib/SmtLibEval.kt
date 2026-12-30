package com.eignex.klause.formats.smtlib

import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.IntComb
import com.eignex.klause.lowering.LinComb
import com.eignex.klause.lowering.WideLinComb
import com.eignex.klause.lowering.constProduct
import com.eignex.klause.lowering.isConstant
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.lowering.scaleByConst
import com.eignex.klause.lowering.scaleIntComb
import com.eignex.klause.lowering.sumIntCombs
import com.eignex.klause.lowering.trueLit
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.parseBigInt
import kotlin.math.abs

internal sealed interface MacroArgKey {
    data class Bool(val lit: Int) : MacroArgKey
    data class NarrowInt(val coeffs: Map<Int, Long>, val constant: Long) : MacroArgKey
    data class WideInt(val coeffs: Map<Int, BigInt>, val constant: BigInt) : MacroArgKey
    data class Real(
        val intCoeffs: Map<Int, BigFraction>,
        val realCoeffs: Map<Int, BigFraction>,
        val constant: BigFraction,
    ) : MacroArgKey
}

internal data class MacroCallKey(val name: String, val args: List<MacroArgKey>)

internal enum class Sort { BOOL, INT, REAL }

internal sealed interface Res {
    class B(val lit: Int) : Res
    class I(val term: IntComb) : Res
    class R(val comb: RealComb) : Res
}

private fun Res.asLit(): Int = (this as Res.B).lit
private fun Res.asIntComb(): IntComb = (this as Res.I).term

private fun narrowRes(lin: LinComb): Res.I = Res.I(IntComb.Narrow(lin))

private fun Res.asReal(): RealComb = when (this) {
    is Res.R -> comb
    is Res.I -> term.toRealComb()
    is Res.B -> smtUnsupported("boolean term used as Real")
}

private sealed interface Frame {
    class Eval(val node: SExpr, val sort: Sort) : Frame
    class Combine(val node: SExpr.SList, val sort: Sort, val argc: Int) : Frame
    class MakeScope(val names: List<String>, val bools: BooleanArray) : Frame
    class ApplyMacro(val name: String, val macro: Compiler.Macro, val sort: Sort, val resultSort: Sort) : Frame
    class RestoreBindings(val scope: Compiler.Builder.BindingScope) : Frame
    class CacheMacro(val key: MacroCallKey) : Frame
    object PromoteReal : Frame
    object PopScope : Frame
}

// A heap work-stack, since formulas nest thousands of operators deep. `let` scoping runs through
// `Frame.MakeScope`/`Frame.PopScope` frames, so `let` chains stay off the call stack too.
internal fun Compiler.Builder.evalTerm(root: SExpr, sort: Sort): Res = withScopedBindings {
    val work = ArrayDeque<Frame>()
    val vals = ArrayDeque<Res>()
    work.addLast(Frame.Eval(root, sort))

    while (work.isNotEmpty()) {
        sourceCancellation.polynomialSourceCheckpoint(1)
        when (val fr = work.removeLast()) {
            is Frame.PopScope -> popLetScope()

            is Frame.PromoteReal -> vals.addLast(Res.R(vals.removeLast().asReal()))

            is Frame.CacheMacro -> {
                val res = vals.last()
                if (res is Res.I) {
                    (res.term as? IntComb.Narrow)?.lin?.asSimpleVar()?.let { closeIteChain(it) }
                }
                macroCallCache[fr.key] = res
            }

            is Frame.RestoreBindings -> bindingScope = fr.scope

            is Frame.ApplyMacro -> applyMacro(fr, work, vals)

            is Frame.MakeScope -> {
                val k = fr.names.size
                // Values were pushed in binding order, so the top-of-stack is the last binding.
                val popped = ArrayList<Res>(k)
                repeat(k) { popped.add(vals.removeLast()) }
                val bound = ArrayList<Pair<String, Compiler.Builder.Binding>>(k)
                for (i in 0 until k) {
                    val res = popped[k - 1 - i]
                    val isReal = res is Res.R
                    val b = Compiler.Builder.Binding(isBool = fr.bools[i], isReal = isReal)
                    when {
                        fr.bools[i] -> b.lit = res.asLit()
                        isReal -> b.real = res.comb
                        else -> b.lin = res.asIntComb()
                    }
                    bound.add(fr.names[i] to b)
                }
                pushScopeBindings(bound)
            }

            is Frame.Combine -> {
                val args = ArrayList<Res>(fr.argc)
                repeat(fr.argc) { args.add(vals.removeLast()) }
                args.reverse()
                vals.addLast(combine(fr.node, fr.sort, args))
            }

            is Frame.Eval -> {
                when (val node = fr.node) {
                    is SExpr.Atom -> {
                        // A bare reference to a 0-parameter `define-fun` inlines its body.
                        val m = macros[node.text]
                        if (m != null && m.params.isEmpty() && lookup(node.text) == null) {
                            scheduleMacro(SExpr.SList(listOf(node)), node.text, fr.sort, work, vals)
                        } else {
                            vals.addLast(evalAtom(node, fr.sort))
                        }
                    }

                    is SExpr.SList -> {
                        val head = node.headText
                        when {
                            head == "let" -> scheduleLet(node, fr.sort, work)

                            head != null && macros.containsKey(head) -> scheduleMacro(node, head, fr.sort, work, vals)

                            else -> {
                                val kids = childTasks(node, fr.sort)
                                work.addLast(Frame.Combine(node, fr.sort, kids.size))
                                for (i in kids.indices.reversed()) {
                                    work.addLast(Frame.Eval(kids[i].first, kids[i].second))
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    vals.removeLast()
}

private fun Compiler.Builder.scheduleLet(node: SExpr.SList, sort: Sort, work: ArrayDeque<Frame>) {
    val bindingList = node.argAt(1, "let bindings") as? SExpr.SList
        ?: smtUnsupported("malformed let bindings")
    val pairs = bindingList.items.map { it as? SExpr.SList ?: smtUnsupported("malformed let binding") }
    val names = pairs.map { it.atomAt(0, "let binding name") }
    val valueExprs = pairs.map { it.argAt(1, "let binding value") }
    val bools = BooleanArray(pairs.size) { isBoolExpr(valueExprs[it]) }
    // LIFO: values first, then build the scope, then the body, then pop.
    work.addLast(Frame.PopScope)
    work.addLast(Frame.Eval(node.argAt(2, "let body"), sort))
    work.addLast(Frame.MakeScope(names, bools))
    for (i in valueExprs.indices.reversed()) {
        val kidSort = when {
            bools[i] -> Sort.BOOL
            isRealExpr(valueExprs[i]) -> Sort.REAL
            else -> Sort.INT
        }
        work.addLast(Frame.Eval(valueExprs[i], kidSort))
    }
}

private fun Compiler.Builder.scheduleMacro(
    node: SExpr.SList,
    head: String,
    sort: Sort,
    work: ArrayDeque<Frame>,
    vals: ArrayDeque<Res>,
) {
    val m = macros.getValue(head)
    val callArgs = node.items.drop(1)
    if (callArgs.size != m.params.size) {
        smtUnsupported("'$head' applied to ${callArgs.size} args, expected ${m.params.size}")
    }
    val resultSort = when {
        m.isBool -> Sort.BOOL
        m.isReal -> Sort.REAL
        else -> Sort.INT
    }
    if ((sort == Sort.BOOL) != m.isBool || (sort == Sort.INT && m.isReal)) {
        smtUnsupported("'$head' result has an incompatible sort")
    }
    if (m.params.isEmpty()) {
        val key = if (!inferringBounds) MacroCallKey(head, emptyList()) else null
        val cached = key?.let(macroCallCache::get)
        if (cached != null) {
            vals.addLast(if (sort == Sort.REAL && resultSort == Sort.INT) Res.R(cached.asReal()) else cached)
            return
        }
        // Free names in the body see declarations only, never the caller's locals.
        work.addLast(Frame.RestoreBindings(bindingScope))
        if (sort == Sort.REAL && resultSort == Sort.INT) work.addLast(Frame.PromoteReal)
        if (key != null) work.addLast(Frame.CacheMacro(key))
        work.addLast(Frame.Eval(m.body, resultSort))
        bindingScope = Compiler.Builder.BindingScope()
        return
    }
    // Arguments see the caller; once evaluated, `ApplyMacro` checks the cache or enters an isolated body scope.
    work.addLast(Frame.ApplyMacro(head, m, sort, resultSort))
    for (i in callArgs.indices.reversed()) work.addLast(Frame.Eval(callArgs[i], m.parameterSorts[i]))
}

private fun Compiler.Builder.applyMacro(
    fr: Frame.ApplyMacro,
    work: ArrayDeque<Frame>,
    vals: ArrayDeque<Res>,
) {
    val k = fr.macro.params.size
    val argVals = ArrayList<Res>(k)
    repeat(k) { argVals.add(vals.removeLast()) }
    argVals.reverse()
    val key = if (!inferringBounds) MacroCallKey(fr.name, argVals.map { macroArgKey(it) }) else null
    val cached = key?.let(macroCallCache::get)
    if (cached != null) {
        val value = if (fr.sort == Sort.REAL && fr.resultSort == Sort.INT) Res.R(cached.asReal()) else cached
        vals.addLast(value)
        return
    }
    val bound = ArrayList<Pair<String, Compiler.Builder.Binding>>(k)
    for (i in 0 until k) {
        val res = argVals[i]
        val isBool = fr.macro.parameterSorts[i] == Sort.BOOL
        val isReal = res is Res.R
        val b = Compiler.Builder.Binding(isBool = isBool, isReal = isReal)
        when {
            isBool -> b.lit = res.asLit()
            isReal -> b.real = res.comb
            else -> b.lin = res.asIntComb()
        }
        bound.add(fr.macro.params[i] to b)
    }
    // Free names in the body see declarations and its own parameters, never the caller's locals.
    work.addLast(Frame.RestoreBindings(bindingScope))
    if (fr.sort == Sort.REAL && fr.resultSort == Sort.INT) work.addLast(Frame.PromoteReal)
    if (key != null) work.addLast(Frame.CacheMacro(key))
    work.addLast(Frame.Eval(fr.macro.body, fr.resultSort))
    bindingScope = Compiler.Builder.BindingScope()
    pushScopeBindings(bound)
}

private fun Compiler.Builder.macroArgKey(res: Res): MacroArgKey = when (res) {
    is Res.B -> MacroArgKey.Bool(res.lit)
    is Res.I -> when (val term = res.term) {
        is IntComb.Narrow -> {
            val coeffs = term.lin.coeffs
            if (coeffs.isNotEmpty()) sourceCancellation.polynomialSourceCheckpoint(coeffs.size.toLong())
            val normalized = if (coeffs.values.all { it != 0L }) coeffs else coeffs.filterValues { it != 0L }
            MacroArgKey.NarrowInt(normalized, term.lin.constant)
        }
        is IntComb.Wide -> {
            val coeffs = term.lin.coeffs
            if (coeffs.isNotEmpty()) sourceCancellation.polynomialSourceCheckpoint(coeffs.size.toLong())
            val normalized = if (coeffs.values.all { it != BIG_ZERO }) coeffs
            else coeffs.filterValues { it != BIG_ZERO }
            MacroArgKey.WideInt(normalized, term.lin.constant)
        }
    }
    is Res.R -> {
        val comb = res.comb
        val size = comb.intCoeffs.size + comb.realCoeffs.size
        if (size > 0) sourceCancellation.polynomialSourceCheckpoint(size.toLong())
        val ints = if (comb.intCoeffs.values.all { !it.isZero }) comb.intCoeffs
        else comb.intCoeffs.filterValues { !it.isZero }
        val reals = if (comb.realCoeffs.values.all { !it.isZero }) comb.realCoeffs
        else comb.realCoeffs.filterValues { !it.isZero }
        MacroArgKey.Real(ints, reals, comb.constant)
    }
}

private fun Compiler.Builder.childTasks(node: SExpr.SList, sort: Sort): List<Pair<SExpr, Sort>> {
    val head = node.headText
        ?: smtUnsupported("malformed operator")
    val args = node.items.drop(1)
    val kids = when (sort) {
        Sort.BOOL -> when (head) {
            "not" -> {
                requireArgCount(head, args, 1)
                args.map { it to Sort.BOOL }
            }

            "and", "or", "xor", "=>" -> args.map { it to Sort.BOOL }

            "<=", "<", ">=", ">" ->
                args.map { it to (if (isRealRelation(node)) Sort.REAL else Sort.INT) }

            "ite" -> iteChildren(args, Sort.BOOL)

            "distinct" -> args.map { arg ->
                val argSort = when {
                    isBoolExpr(arg) -> Sort.BOOL
                    isRealExpr(arg) -> Sort.REAL
                    else -> Sort.INT
                }
                arg to argSort
            }

            "=" -> if (isArithmeticRelation(node)) {
                args.map { it to (if (isRealRelation(node)) Sort.REAL else Sort.INT) }
            } else {
                args.map { it to Sort.BOOL }
            }

            else -> null
        }

        Sort.INT -> when (head) {
            "+", "-", "*" -> args.map { it to Sort.INT }

            "^" -> {
                requireArgCount(head, args, 2)
                args.map { it to Sort.INT }
            }

            "to_real", "abs" -> {
                requireArgCount(head, args, 1)
                args.map { it to Sort.INT }
            }

            "to_int" -> {
                requireArgCount(head, args, 1)
                args.map { it to (if (isRealExpr(it)) Sort.REAL else Sort.INT) }
            }

            "div", "mod" -> {
                requireArgCount(head, args, 2)
                args.map { it to Sort.INT }
            }

            "ite" -> iteChildren(args, Sort.INT)

            "/" -> smtUnsupported("real division '/' in an integer context")

            else -> null
        }

        Sort.REAL -> when (head) {
            "+", "-", "*", "/" -> args.map { it to (if (isRealExpr(it)) Sort.REAL else Sort.INT) }

            "^" -> {
                requireArgCount(head, args, 2)
                listOf(args[0] to Sort.REAL, args[1] to Sort.INT)
            }

            "to_real" -> {
                requireArgCount(head, args, 1)
                args.map { it to Sort.INT }
            }

            "abs" -> {
                requireArgCount(head, args, 1)
                args.map { it to Sort.REAL }
            }

            "ite" -> iteChildren(args, Sort.REAL)

            else -> null
        }
    }
    return kids ?: smtUnsupported(
        "unsupported ${if (sort == Sort.BOOL) "boolean" else "int"} op '$head'",
    )
}

private fun iteChildren(args: List<SExpr>, resultSort: Sort): List<Pair<SExpr, Sort>> {
    if (args.size != 3) smtUnsupported("ite expects 3 arguments")
    return listOf(args[0] to Sort.BOOL, args[1] to resultSort, args[2] to resultSort)
}

private fun requireArgCount(head: String, args: List<SExpr>, count: Int) {
    if (args.size != count) smtUnsupported("$head expects $count argument${if (count == 1) "" else "s"}")
}

private fun Compiler.Builder.combine(node: SExpr.SList, sort: Sort, args: List<Res>): Res {
    val head = node.atomAt(0, "operator")
    return when (sort) {
        Sort.BOOL -> combineBool(node, head, args)
        Sort.INT -> combineInt(head, args)
        Sort.REAL -> combineReal(head, args)
    }
}

// `*` and `/` need a constant side.
private fun Compiler.Builder.combineReal(head: String, args: List<Res>): Res = when (head) {
    "+" -> Res.R(sumRealCombs(args.map { it.asReal() }))

    "-" -> if (args.size == 1) {
        Res.R(args[0].asReal().scaled(BigFraction.MINUS_ONE))
    } else {
        Res.R(sumRealCombs(args.map { it.asReal() }, negateTail = true))
    }

    "*" -> {
        val parts = args.map { it.asReal() }
        val nonConst = parts.filter { !it.isConstant }
        if (nonConst.size > 1) {
            realProduct(parts)
        } else {
            val k = parts.filter { it.isConstant }.fold(BigFraction.ONE) { a, c -> a * c.constant }
            if (nonConst.isEmpty()) {
                Res.R(RealComb(emptyMap(), emptyMap(), k))
            } else {
                Res.R(nonConst[0].scaled(k))
            }
        }
    }

    "/" -> {
        val den = args.drop(1).map { it.asReal() }
        if (den.any { !it.isConstant || it.constant.isZero }) {
            smtUnsupported("non-constant or zero divisor in real division")
        }
        Res.R(den.fold(args[0].asReal()) { acc, d -> acc.scaled(d.constant.reciprocal()) })
    }

    "^" -> realPower(
        args[0].asReal(),
        (args[1] as? Res.I)?.term ?: smtUnsupported("power requires an integer exponent"),
    )

    "to_real" -> Res.R(args[0].asReal())

    "abs" -> Res.R(realAbs(args[0].asReal()))

    "ite" -> Res.R(realSelection(args[0].asLit(), args[1].asReal(), args[2].asReal()))

    else -> smtUnsupported("unsupported real op '$head'")
}

private fun Compiler.Builder.combineBool(node: SExpr.SList, head: String, args: List<Res>): Res = when (head) {
    "not" -> Res.B(Lit.negate(args[0].asLit()))

    "and" -> Res.B(reifyAnd(args.map { it.asLit() }))

    "or" -> Res.B(reifyOr(args.map { it.asLit() }))

    "xor" -> {
        val variable = newBool()
        val result = Lit.make(variable, true)
        val literals = IntArray(args.size + 1) { i ->
            sourceCancellation.polynomialSourceCheckpoint(1)
            if (i == args.size) result else args[i].asLit()
        }
        val parity = Xor(literals, targetParity = 0)
        factors.add(parity)
        conditionalEqualities.definePredicate(variable, listOf(parity))
        Res.B(result)
    }

    "=>" -> {
        val lits = args.map { it.asLit() }
        Res.B(lits.dropLast(1).foldRight(lits.last()) { a, acc -> reifyOr(listOf(Lit.negate(a), acc)) })
    }

    "<=", "<", ">=", ">" -> if (args.any { it is Res.R }) {
        requireChainableRelation(node, head)
        val terms = args.map { it.asReal() }
        Res.B(chainReified(terms.size) { i -> reifyRealRel(head, terms[i], terms[i + 1]) })
    } else {
        Res.B(reifyRelArgs(node, head, args))
    }

    "distinct" -> Res.B(distinctFromArgs(args))

    "ite" -> Res.B(tseitinIte(args[0].asLit(), args[1].asLit(), args[2].asLit()))

    "=" -> if (isArithmeticRelation(node)) {
        if (args.any { it is Res.R }) {
            Res.B(chainEqToFirst(args.map { it.asReal() }) { a, b -> reifyRealRel("=", a, b) })
        } else if (args.size == 2) {
            Res.B(reifyRelArgs(node, head, args))
        } else {
            Res.B(chainEqToFirst(args.map { it.asIntComb() }) { x, y -> reifyRelation("=", x, y) })
        }
    } else {
        Res.B(chainEqToFirst(args.map { it.asLit() }, ::reifyIff))
    }

    else -> smtUnsupported("unsupported boolean op '$head'")
}

private fun Compiler.Builder.combineInt(head: String, args: List<Res>): Res = when (head) {
    "+" -> Res.I(sumIntCombs(args.map { it.asIntComb() }))

    "-" -> if (args.size == 1) {
        Res.I(scaleIntComb(args[0].asIntComb(), -1L))
    } else {
        Res.I(sumIntCombs(args.map { it.asIntComb() }, negateTail = true))
    }

    "*" -> {
        val parts = args.map { it.asIntComb() }
        val nonConst = parts.filterNot { it.isConstant() }
        if (nonConst.size > 1) {
            Res.I(integerProduct(parts))
        } else {
            val k = constProduct(parts.filter { it.isConstant() })
            if (nonConst.isEmpty()) Res.I(k) else Res.I(scaleByConst(nonConst[0], k))
        }
    }

    "^" -> Res.I(integerPower(
        args[0].asIntComb(),
        (args[1] as? Res.I)?.term ?: smtUnsupported("power requires an integer exponent"),
    ))

    "to_real" -> Res.I(args[0].asIntComb())

    // A fractional real gets the floor definition: a fresh integer with `n ≤ r < n + 1`.
    "to_int" -> when (val a = args[0]) {
        is Res.I -> a
        is Res.R -> narrowRes(a.comb.toLinCombOrNull() ?: realFloor(a.comb))
        else -> smtUnsupported("to_int over a boolean term")
    }

    "abs" -> when (val x = args[0].asIntComb()) {
        is IntComb.Narrow -> narrowRes(absTerm(x.lin))
        is IntComb.Wide -> Res.I(wideAbsTerm(x.lin))
    }

    "div" -> Res.I(retainedEuclideanDivMod(args[0].asIntComb(), args[1].asIntComb(), quotient = true))

    "mod" -> Res.I(retainedEuclideanDivMod(args[0].asIntComb(), args[1].asIntComb(), quotient = false))

    "ite" -> iteRes(args[0].asLit(), args[1].asIntComb(), args[2].asIntComb())

    else -> smtUnsupported("unsupported int op '$head'")
}

// On the 64-bit path the fresh quantity's domain is the union of the branch ranges, so an unbounded default
// never enters the reified equality. Past 64 bits it is digit columns wide enough for either branch.
private fun Compiler.Builder.iteRes(cond: Int, a: IntComb, b: IntComb): Res {
    if (trueLitCache >= 0) {
        if (cond == trueLitCache) return Res.I(a)
        if (cond == Lit.negate(trueLitCache)) return Res.I(b)
    }
    if (a is IntComb.Narrow && b is IntComb.Narrow) {
        val thenTerm = branchUnder(a.lin, cond)
        val elseTerm = branchUnder(b.lin, Lit.negate(cond))
        // A chain of equality tests on one selector defines the same quantity, and defers its lowering
        // until the chain's extent is known.
        chainIte(cond, thenTerm, elseTerm)?.let { return narrowRes(it) }
        val (aLo, aHi) = linCombRange(thenTerm)
        val (bLo, bHi) = linCombRange(elseTerm)
        val loU = if (aLo == null || bLo == null) null else minOf(aLo, bLo)
        val hiU = if (aHi == null || bHi == null) null else maxOf(aHi, bHi)
        val self = LinComb(mapOf(newInt(loU, hiU) to 1), 0)
        val parts = exclusiveIntegerSelection(
            checkNotNull(self.asSimpleVar()), listOf(cond), listOf(thenTerm), elseTerm,
        )
        conditionalEqualities.define(
            checkNotNull(self.asSimpleVar()), listOf(cond), listOf(thenTerm), elseTerm, parts,
            listOf(iteChains.guardEquality(cond)),
        )
        return narrowRes(self)
    }
    val magA = intCombMagnitude(a)
    val magB = intCombMagnitude(b)
    val magnitude = if (magA == null || magB == null) null else maxOf(magA, magB)
    val self = freshWideInt(magnitude)
    wideIntegerSelection(cond, self, a, b, magnitude)
    return Res.I(self)
}

private fun Compiler.Builder.branchUnder(term: LinComb, knownLiteral: Int): LinComb {
    val variable = term.asSimpleVar() ?: return term
    // An inner definition can have independent consumers outside this branch.
    return iteChains.branchUnder(variable, knownLiteral)
        ?: conditionalEqualities.branchUnder(variable, knownLiteral)
        ?: term
}

// A variable-free relation is checked for consistency rather than posted as an empty `Linear` row.
internal fun Compiler.Builder.postLinearRel(a: LinComb, b: LinComb, op: LinearOp) {
    val (vars, coeffs, bound) = diff(a, b)
    assertLinearRow(coeffs, vars, op, bound)
}

private fun Compiler.Builder.absTerm(x: LinComb): LinComb {
    val (xLo, xHi) = linCombRange(x)
    val operand = integerColumn(x, xLo, xHi)
    val result = newInt(0L, absHi(xLo, xHi))
    factors.add(com.eignex.klause.factor.arithmetic.Abs(operand, result))
    return LinComb(mapOf(result to 1L), 0L)
}

private fun absHi(lo: Long?, hi: Long?): Long? {
    if (lo == null || hi == null) return null
    val a = if (lo == Long.MIN_VALUE) null else abs(lo)
    val b = if (hi == Long.MIN_VALUE) null else abs(hi)
    return if (a == null || b == null) null else maxOf(a, b)
}

internal fun Compiler.Builder.linCombRange(lin: LinComb): Pair<Long?, Long?> {
    var lo: Long? = lin.constant
    var hi: Long? = lin.constant
    for ((v, c) in lin.coeffs) {
        val domain = intDomains[v]
        val curLo = lo
        if (curLo != null) {
            val bnd = if (c >= 0) domain.lo else domain.hi
            lo = if (bnd == null) null else mulAdd(curLo, c, bnd)
        }
        val curHi = hi
        if (curHi != null) {
            val bnd = if (c >= 0) domain.hi else domain.lo
            hi = if (bnd == null) null else mulAdd(curHi, c, bnd)
        }
    }
    return lo to hi
}

private fun Compiler.Builder.reifyRelArgs(node: SExpr.SList, op: String, args: List<Res>): Int {
    requireChainableRelation(node, op)
    val terms = args.map { it.asIntComb() }
    return chainReified(terms.size) { i -> reifyRelation(op, terms[i], terms[i + 1]) }
}

// The native chain factor has no reified form, so a chain under Boolean structure is a conjunction of pairs.
private inline fun Compiler.Builder.chainReified(n: Int, reifyPair: (Int) -> Int): Int =
    if (n == 2) reifyPair(0) else reifyAnd((0 until n - 1).map(reifyPair))

private fun Compiler.Builder.evalAtom(node: SExpr.Atom, sort: Sort): Res = if (sort == Sort.REAL) {
    evalRealAtom(node)
} else if (sort == Sort.BOOL) {
    when (node.text) {
        "true" -> Res.B(trueLit())

        "false" -> Res.B(Lit.negate(trueLit()))

        else -> lookup(node.text)?.let { Res.B(boolBinding(node.text, it)) }
            ?: Res.B(
                Lit.make(
                    boolNames[node.text] ?: smtUnsupported("unknown bool '${node.text}'"),
                    true,
                ),
            )
    }
} else {
    val binding = lookup(node.text)
    val variable = intNames[node.text]
    val n = node.text.toLongOrNull()
    when {
        binding != null -> Res.I(intBinding(node.text, binding))

        variable != null -> narrowRes(LinComb(mapOf(variable to 1), 0))

        node.text in realNames -> smtUnsupported("real variable '${node.text}' used as Int")

        n != null -> narrowRes(LinComb(emptyMap(), n))

        isIntegerLiteral(node.text) -> Res.I(IntComb.Wide(WideLinComb(emptyMap(), parseBigInt(node.text))))

        isRealLiteral(node.text) ->
            smtUnsupported("real literal '${node.text}' (integer context)")

        node.text.startsWith("#") ->
            smtUnsupported("bitvector literal '${node.text}' (integer context)")

        else -> smtUnsupported("unknown int var '${node.text}'")
    }
}

private fun Compiler.Builder.evalRealAtom(node: SExpr.Atom): Res {
    val binding = lookup(node.text)
    if (binding != null) {
        return when {
            binding.isBool -> smtUnsupported("'${node.text}' used as Real but bound to a Bool term")

            binding.isReal -> Res.R(
                binding.real ?: smtUnsupported("'${node.text}' has no compiled Real value"),
            )

            else -> Res.R(intBinding(node.text, binding).toRealComb())
        }
    }
    val rv = realNames[node.text]
    if (rv != null) return Res.R(RealComb(emptyMap(), mapOf(rv to BigFraction.ONE), BigFraction.ZERO))
    val iv = intNames[node.text]
    if (iv != null) return Res.R(LinComb(mapOf(iv to 1), 0).toRealComb())
    val literal = parseRealLiteral(node.text) ?: smtUnsupported("unknown real var '${node.text}'")
    return Res.R(RealComb(emptyMap(), emptyMap(), literal))
}
