package com.eignex.klause.formats.smtlib

import com.eignex.klause.formats.smtlib.SmtLibIncrementalBackend.Bailout
import com.eignex.klause.formats.smtlib.SmtLibIncrementalBackend.Companion.bail
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TEN
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

internal class SmtFunDefinition(
    val params: List<String>,
    val paramSorts: List<SmtSort>,
    val resultSort: SmtSort,
    val body: SExpr,
    var cachedNullary: SmtLoweredCall? = null,
    var cachedApplications: HashMap<List<SmtTerm>, SmtLoweredCall>? = null,
)

// The body of a definition for one list of arguments. [entry] guards the domains in it, and every further call
// has to imply it. It is null when the body has none, or was first lowered where it is always evaluated.
internal class SmtLoweredCall(val result: SmtTerm, val entry: SmtTerm?)

internal class SmtIncrementalLowering(
    private val backend: SmtLibIncrementalBackend,
    private val termSession: SmtTermSession,
    private val bitVectors: SmtIncrementalBitVectors,
    private val arithmetic: SmtIncrementalArithmetic,
    private val guardsDomains: Boolean,
) {
    fun formula(expr: SExpr, queryStop: ExecutionControl = ExecutionControl.Never): SmtTerm =
        lowerFormula(expr, queryStop = queryStop)

    fun term(expr: SExpr): SmtTerm = lowerExpr(expr)

    private sealed class LowerWork(val guard: SmtTerm?) {
        class Eval(val expr: SExpr, val expectedSort: SmtTermSort?, guard: SmtTerm?) : LowerWork(guard)

        // Continues the lowering of [source].
        class Run(val action: () -> Unit, val source: SExpr?, guard: SmtTerm?) : LowerWork(guard)
    }

    private sealed interface RootAssertWork {
        class Visit(val expr: SExpr, val negated: Boolean = false) : RootAssertWork
        object PopLocals : RootAssertWork
        class RestoreLocals(val scope: LocalScope) : RootAssertWork
    }

    private class LocalBinding(
        var term: SmtTerm? = null,
        var deferredExpr: SExpr? = null,
        var deferredScope: ScopeSnapshot? = null,
    )

    private class ScopedLocal(val depth: Int, val binding: LocalBinding)

    private class ScopeSnapshot(val scope: LocalScope, val depth: Int)

    private class LocalScope(val parent: ScopeSnapshot? = null) {
        private val stacks = HashMap<String, ArrayDeque<ScopedLocal>>()
        private val frameNames = ArrayDeque<List<String>>()

        fun snapshot(): ScopeSnapshot = ScopeSnapshot(this, frameNames.size)

        fun push(names: List<String>, bindings: List<LocalBinding>) = pushFrame(names) { bindings[it] }

        fun pushTerms(names: List<String>, terms: List<SmtTerm>) = pushFrame(names) { LocalBinding(term = terms[it]) }

        private inline fun pushFrame(names: List<String>, binding: (Int) -> LocalBinding) {
            val depth = frameNames.size + 1
            for (i in names.indices) {
                stacks.getOrPut(names[i]) { ArrayDeque() }.addLast(ScopedLocal(depth, binding(i)))
            }
            frameNames.addLast(names)
        }

        fun pop() {
            val names = frameNames.removeLast()
            for (name in names.asReversed()) {
                val stack = stacks[name] ?: continue
                stack.removeLast()
                if (stack.isEmpty()) stacks.remove(name)
            }
        }

        fun lookup(name: String): LocalBinding? {
            var current: LocalScope? = this
            var depth = frameNames.size
            while (current != null) {
                val stack = current.stacks[name]
                if (stack != null && stack.isNotEmpty()) {
                    if (stack.last().depth <= depth) return stack.last().binding
                    var lo = 0
                    var hi = stack.lastIndex
                    while (lo <= hi) {
                        val mid = (lo + hi) ushr 1
                        if (stack[mid].depth <= depth) lo = mid + 1 else hi = mid - 1
                    }
                    if (hi >= 0) return stack[hi].binding
                }
                val inherited = current.parent
                current = inherited?.scope
                depth = inherited?.depth ?: 0
            }
            return null
        }
    }

    // Unpacks top-level root Boolean structure (conjunctions, clauses, implications, equivalences,
    // distinctness, and linear/bitvector comparisons) directly into root clauses and theory facts
    // without allocating unnecessary Tseitin gates.
    private fun assertRootEquality(left: SmtTerm, right: SmtTerm, negated: Boolean) {
        if (left.sort == SmtTermSort.Bool && right.sort == SmtTermSort.Bool) {
            if (!negated) {
                termSession.assertRootClause(listOf(termSession.not(left), right))
                termSession.assertRootClause(listOf(left, termSession.not(right)))
            } else {
                termSession.assertRootClause(listOf(left, right))
                termSession.assertRootClause(listOf(termSession.not(left), termSession.not(right)))
            }
        } else if (!negated && left.sort is SmtTermSort.BitVector && left.sort == right.sort) {
            termSession.assertRootBitVectorEqual(left, right)
        } else if (!negated && termSession.recordsClauses && left.sort is SmtTermSort.Array) {
            if (left.sort != right.sort) bail()
            termSession.recordedArrays.stateEqual(left, right)
        } else if (termSession.recordedDatatypes.nodeOrNull(left) != null) {
            if (left.sort != right.sort) bail()
            if (negated) termSession.assertRootDistinct(listOf(left, right))
            else termSession.recordedDatatypes.stateEqual(left, right)
        } else {
            val (cl, cr) = alignArithmeticPair(left, right)
            if (termSession.haveLinearForms(cl, cr) && !termSession.bothHaveCcNodes(cl, cr)) {
                termSession.assertPermanentLinearRelation(cl, if (negated) LinearOp.NE else LinearOp.EQ, cr)
            } else {
                val eqTerm = termSession.eq(cl, cr)
                termSession.assertFormula(if (negated) termSession.not(eqTerm) else eqTerm)
            }
            if (!negated) arithmetic.recordRootEquality(cl, cr)
        }
    }

    fun assertRootExpr(root: SExpr) {
        var locals = LocalScope()
        val work = ArrayDeque<RootAssertWork>()
        work.addLast(RootAssertWork.Visit(root, negated = false))
        while (work.isNotEmpty()) {
            backend.pollLowering(ExecutionControl.Never)
            when (val step = work.removeLast()) {
                RootAssertWork.PopLocals -> locals.pop()

                is RootAssertWork.RestoreLocals -> locals = step.scope

                is RootAssertWork.Visit -> {
                    val expr = step.expr
                    val negated = step.negated
                    if (expr is SExpr.Atom) {
                        val bound = locals.lookup(smtSymbol(expr.text))
                        val deferred = bound?.takeIf { it.term == null }?.deferredExpr
                        if (deferred != null) {
                            val snapshot = checkNotNull(bound.deferredScope)
                            bound.deferredExpr = null
                            bound.deferredScope = null
                            bound.term = termSession.boolConst(!negated)
                            work.addLast(RootAssertWork.RestoreLocals(locals))
                            locals = LocalScope(snapshot)
                            work.addLast(RootAssertWork.Visit(deferred, negated))
                            continue
                        }
                    }
                    val list = expr as? SExpr.SList
                    val rawHead = (list?.items?.firstOrNull() as? SExpr.Atom)?.text
                    val unshadowed = rawHead != null && isUnshadowed(rawHead)
                    when {
                        rawHead == "!" && list.items.size >= 2 -> {
                            work.addLast(RootAssertWork.Visit(list.items[1], negated))
                        }

                        rawHead == "let" && list.items.size == 3 -> {
                            val bindings = (list.items[1] as? SExpr.SList)?.items ?: bail()
                            val names = ArrayList<String>(bindings.size)
                            val values = ArrayList<LocalBinding>(bindings.size)
                            val deferBool = termSession.recordsClauses && !guardsDomains
                            val snapshot = if (deferBool) locals.snapshot() else null
                            for (binding in bindings) {
                                backend.pollLowering(ExecutionControl.Never)
                                val pair = binding as? SExpr.SList ?: bail()
                                if (pair.items.size != 2) bail()
                                names.add(smtSymbol((pair.items[0] as? SExpr.Atom)?.text ?: bail()))
                                val rhs = pair.items[1]
                                if (deferBool && isDeferredBoolFormula(rhs, locals)) {
                                    val existing = (rhs as? SExpr.Atom)?.let { locals.lookup(smtSymbol(it.text)) }
                                    values.add(existing ?: LocalBinding(deferredExpr = rhs, deferredScope = snapshot))
                                } else {
                                    values.add(LocalBinding(term = lowerExpr(rhs, initialLocals = locals)))
                                }
                            }
                            work.addLast(RootAssertWork.PopLocals)
                            locals.push(names, values)
                            work.addLast(RootAssertWork.Visit(list.items[2], negated))
                        }

                        unshadowed && rawHead == "not" && list.items.size == 2 -> {
                            work.addLast(RootAssertWork.Visit(list.items[1], !negated))
                        }

                        unshadowed && ((!negated && rawHead == "and") || (negated && rawHead == "or")) -> {
                            for (i in list.items.lastIndex downTo 1) {
                                work.addLast(RootAssertWork.Visit(list.items[i], negated))
                            }
                        }

                        unshadowed && negated && rawHead == "=>" && list.items.size >= 3 -> {
                            work.addLast(RootAssertWork.Visit(list.items.last(), negated = true))
                            for (i in list.items.lastIndex - 1 downTo 1) {
                                work.addLast(RootAssertWork.Visit(list.items[i], negated = false))
                            }
                        }

                        unshadowed && ((!negated && (rawHead == "or" || rawHead == "=>")) ||
                            (negated && rawHead == "and")) -> {
                            assertRootDisjunction(expr, negated, locals)
                        }

                        unshadowed && !negated && rawHead == "ite" && list.items.size == 4 -> {
                            val cond = lowerFormula(list.items[1], locals)
                            val thenTerm = lowerFormula(list.items[2], locals, guard = branchGuard(null, cond))
                            val elseTerm = lowerFormula(
                                list.items[3], locals, guard = branchGuard(null, termSession.not(cond)),
                            )
                            termSession.assertRootClause(listOf(termSession.not(cond), thenTerm))
                            termSession.assertRootClause(listOf(cond, elseTerm))
                        }

                        unshadowed && !negated && rawHead == "distinct" -> {
                            val loweredArgs = ArrayList<SmtTerm>(list.items.size - 1)
                            for (i in 1 until list.items.size) {
                                loweredArgs.add(lowerExpr(list.items[i], initialLocals = locals))
                            }
                            termSession.assertRootDistinct(alignArithmeticList(loweredArgs))
                        }

                        unshadowed && negated && rawHead == "distinct" && list.items.size == 3 -> {
                            val left = lowerExpr(list.items[1], initialLocals = locals)
                            val right = lowerExpr(list.items[2], initialLocals = locals)
                            assertRootEquality(left, right, negated = false)
                        }

                        unshadowed && rawHead == "xor" && list.items.size >= 3 && termSession.recordsClauses -> {
                            val operands = collectRootXorOperands(list.items.drop(1), locals)
                            termSession.assertRootXor(operands, if (negated) 0 else 1)
                        }

                        unshadowed && rawHead == "=" && list.items.size == 3 -> {
                            val leftExpr = list.items[1]
                            val rightExpr = list.items[2]
                            if (termSession.recordsClauses &&
                                (isUnshadowedXor(leftExpr) || isUnshadowedXor(rightExpr))
                            ) {
                                val operands = collectRootXorOperands(listOf(leftExpr, rightExpr), locals)
                                termSession.assertRootXor(operands, if (negated) 1 else 0)
                            } else {
                                val left = lowerExpr(leftExpr, initialLocals = locals)
                                val right = lowerExpr(rightExpr, initialLocals = locals)
                                assertRootEquality(left, right, negated)
                            }
                        }

                        unshadowed && !negated && rawHead == "=" && list.items.size > 3 -> {
                            val operands = list.items.drop(1).map { lowerExpr(it, initialLocals = locals) }
                            alignArithmeticList(operands).zipWithNext { left, right ->
                                assertRootEquality(left, right, negated = false)
                            }
                        }

                        unshadowed && !negated &&
                            (rawHead == "<" || rawHead == "<=" || rawHead == ">" || rawHead == ">=") &&
                            list.items.size >= 3 -> {
                            val operands = alignArithmeticList(
                                list.items.drop(1).map { lowerExpr(it, initialLocals = locals) },
                            )
                            for (i in 0 until operands.lastIndex) {
                                assertRootLinearComparison(rawHead, operands[i], operands[i + 1])
                            }
                        }

                        unshadowed && negated &&
                            (rawHead == "<" || rawHead == "<=" || rawHead == ">" || rawHead == ">=") &&
                            list.items.size == 3 -> {
                            val effectiveOp = when (rawHead) {
                                "<" -> ">="
                                "<=" -> ">"
                                ">" -> "<="
                                else -> "<"
                            }
                            assertRootLinearComparison(
                                effectiveOp,
                                lowerExpr(list.items[1], initialLocals = locals),
                                lowerExpr(list.items[2], initialLocals = locals),
                            )
                        }

                        unshadowed && !negated && termSession.recordsClauses && rawHead in STRICT_WORD_ORDERS &&
                            list.items.size == 3 -> {
                            val left = lowerExpr(list.items[1], initialLocals = locals)
                            val right = lowerExpr(list.items[2], initialLocals = locals)
                            termSession.assertFormula(bitVectors.applyOperator(rawHead, listOf(left, right)))
                            termSession.recordDifferentWords(left, right)
                        }

                        else -> termSession.assertFormula(lowerFormula(expr, locals, negated))
                    }
                }
            }
        }
    }

    private fun isDeferredBoolFormula(expr: SExpr, locals: LocalScope): Boolean {
        var current = expr
        while (true) {
            backend.pollLowering(ExecutionControl.Never)
            when (current) {
                is SExpr.Atom -> return locals.lookup(smtSymbol(current.text))?.deferredExpr != null
                is SExpr.SList -> {
                    val head = (current.items.firstOrNull() as? SExpr.Atom)?.text ?: return false
                    when {
                        head == "!" && current.items.size >= 2 -> current = current.items[1]
                        isUnshadowed(head) ->
                            return head in DEFINITE_BOOL_OPERATORS
                        else -> return false
                    }
                }
            }
        }
    }

    private fun isUnshadowed(name: String): Boolean =
        backend.findDefinition(name) == null && backend.findFunction(name) == null

    private fun isUnshadowedXor(expr: SExpr): Boolean {
        val list = expr as? SExpr.SList ?: return false
        val head = (list.items.firstOrNull() as? SExpr.Atom)?.text ?: return false
        return head == "xor" && list.items.size >= 3 && isUnshadowed(head)
    }

    private fun collectRootXorOperands(
        roots: List<SExpr>,
        locals: LocalScope,
    ): List<SmtTerm> {
        val operands = ArrayList<SmtTerm>(roots.size)
        val stack = ArrayDeque<SExpr>()
        for (i in roots.lastIndex downTo 0) stack.addLast(roots[i])
        while (stack.isNotEmpty()) {
            backend.pollLowering(ExecutionControl.Never)
            val expr = stack.removeLast()
            if (isUnshadowedXor(expr)) {
                val items = (expr as SExpr.SList).items
                for (i in items.lastIndex downTo 1) stack.addLast(items[i])
            } else {
                operands.add(lowerFormula(expr, locals))
            }
        }
        return operands
    }

    private fun assertRootDisjunction(
        root: SExpr,
        rootNegated: Boolean,
        locals: LocalScope,
    ) {
        val disjuncts = ArrayList<SmtTerm>()
        val equalities = ArrayList<Pair<SmtTerm, SmtTerm>>()
        val stack = ArrayDeque<Pair<SExpr, Boolean>>()
        stack.addLast(root to rootNegated)
        while (stack.isNotEmpty()) {
            backend.pollLowering(ExecutionControl.Never)
            val (expr, negated) = stack.removeLast()
            val list = expr as? SExpr.SList
            val rawHead = (list?.items?.firstOrNull() as? SExpr.Atom)?.text
            val unshadowed = rawHead != null && isUnshadowed(rawHead)
            when {
                rawHead == "!" && list.items.size >= 2 -> stack.addLast(list.items[1] to negated)
                unshadowed && rawHead == "not" && list.items.size == 2 -> stack.addLast(list.items[1] to !negated)
                unshadowed && !negated && rawHead == "or" -> {
                    for (i in list.items.lastIndex downTo 1) stack.addLast(list.items[i] to false)
                }
                unshadowed && !negated && rawHead == "=>" && list.items.size >= 3 -> {
                    stack.addLast(list.items.last() to false)
                    for (i in list.items.lastIndex - 1 downTo 1) stack.addLast(list.items[i] to true)
                }
                unshadowed && negated && rawHead == "and" -> {
                    for (i in list.items.lastIndex downTo 1) stack.addLast(list.items[i] to true)
                }
                unshadowed && !negated && rawHead == "=" && list.items.size == 3 -> {
                    val left = lowerExpr(list.items[1], initialLocals = locals)
                    val right = lowerExpr(list.items[2], initialLocals = locals)
                    if (left.sort is SmtTermSort.BitVector) {
                        equalities.add(left to right)
                    } else {
                        val (alignedLeft, alignedRight) = alignArithmeticPair(left, right)
                        disjuncts.add(termSession.eq(alignedLeft, alignedRight))
                    }
                }
                else -> disjuncts.add(lowerFormula(expr, locals, negated))
            }
        }
        val only = equalities.singleOrNull()
        if (only != null) {
            termSession.assertRootBitVectorEqualUnless(disjuncts, only.first, only.second)
        } else {
            equalities.mapTo(disjuncts) { (left, right) -> bitVectors.equal(left, right) }
            termSession.assertRootClause(disjuncts)
        }
    }

    private fun assertRootLinearComparison(op: String, left: SmtTerm, right: SmtTerm) {
        val (cl, cr) = alignArithmeticPair(left, right)
        if (cl.sort != SmtTermSort.Int && cl.sort != SmtTermSort.Real) bail()
        when (op) {
            "<" -> termSession.assertPermanentLinearRelation(cl, LinearOp.LE, cr, strict = true)
            "<=" -> termSession.assertPermanentLinearRelation(cl, LinearOp.LE, cr, strict = false)
            ">" -> termSession.assertPermanentLinearRelation(cr, LinearOp.LE, cl, strict = true)
            else -> termSession.assertPermanentLinearRelation(cr, LinearOp.LE, cl, strict = false)
        }
    }

    private fun lowerFormula(
        expr: SExpr,
        locals: LocalScope? = null,
        negated: Boolean = false,
        queryStop: ExecutionControl = ExecutionControl.Never,
        guard: SmtTerm? = null,
    ): SmtTerm {
        val formula = lowerExpr(expr, SmtTermSort.Bool, queryStop, locals, guard)
        if (formula.sort != SmtTermSort.Bool) bail()
        return if (negated) termSession.not(formula) else formula
    }

    private fun lowerExpr(
        root: SExpr,
        expectedSort: SmtTermSort? = null,
        queryStop: ExecutionControl = ExecutionControl.Never,
        initialLocals: LocalScope? = null,
        guard: SmtTerm? = null,
    ): SmtTerm = TermBuilder(queryStop, initialLocals ?: LocalScope(), guard).lower(root, expectedSort)

    private fun branchGuard(outer: SmtTerm?, condition: SmtTerm): SmtTerm? =
        if (guardsDomains) smtBranchGuard(termSession, outer, condition) else null

    // Lowers a term without recursion, however deeply it nests. Work is last in, first out, and each piece polls once.
    private inner class TermBuilder(
        private val queryStop: ExecutionControl,
        private var locals: LocalScope,
        // The condition under which the current term is evaluated, or null when it always is.
        private var guard: SmtTerm?,
    ) {
        private val work = ArrayDeque<LowerWork>()
        private val results = ArrayDeque<SmtTerm>()
        private var source: SExpr? = null

        fun lower(root: SExpr, expectedSort: SmtTermSort?): SmtTerm {
            schedule(root, expectedSort)
            try {
                while (work.isNotEmpty()) advance(work.removeLast())
            } catch (declined: Bailout) {
                // A live session has a fallback for the term, and a recorded script has none.
                if (!termSession.recordsClauses) throw declined
                smtUnsupported("unsupported use of '${source?.let(::operatorOf)}'")
            }
            return results.removeLast()
        }

        private fun advance(step: LowerWork) {
            backend.pollLowering(queryStop)
            guard = step.guard
            when (step) {
                is LowerWork.Run -> {
                    source = step.source
                    step.action()
                }
                is LowerWork.Eval -> {
                    source = step.expr
                    when (val expr = step.expr) {
                        is SExpr.Atom -> atom(expr.text, step.expectedSort)
                        is SExpr.SList -> list(expr.items, step.expectedSort)
                    }
                }
            }
        }

        private fun operatorOf(expr: SExpr): String =
            (expr as? SExpr.SList)?.items?.firstOrNull()?.smtText() ?: expr.smtText()

        private fun schedule(expr: SExpr, expectedSort: SmtTermSort?, guard: SmtTerm? = this.guard) {
            work.addLast(LowerWork.Eval(expr, expectedSort, guard))
        }

        private fun defer(action: () -> Unit) {
            work.addLast(LowerWork.Run(action, source, guard))
        }

        private fun push(term: SmtTerm, target: SmtTermSort? = null) {
            results.addLast(coerceIfNeeded(term, target))
        }

        private fun popArgs(arity: Int): List<SmtTerm> {
            val args = ArrayList<SmtTerm>(arity)
            repeat(arity) { args.add(results.removeLast()) }
            args.reverse()
            return args
        }

        // Lowers [args] from left to right, expecting [sort], and hands their terms to [action].
        private inline fun withOperands(
            args: List<SExpr>,
            sort: SmtTermSort?,
            crossinline action: (List<SmtTerm>) -> Unit,
        ) {
            defer { action(popArgs(args.size)) }
            for (i in args.indices.reversed()) schedule(args[i], sort)
        }

        private inline fun combine(
            args: List<SExpr>,
            sort: SmtTermSort?,
            target: SmtTermSort? = null,
            crossinline finish: (List<SmtTerm>) -> SmtTerm,
        ) = withOperands(args, sort) { push(finish(it), target) }

        private fun bind(names: List<String>, values: List<SmtTerm>) {
            locals.pushTerms(names, values)
        }

        private fun atom(raw: String, target: SmtTermSort?) {
            val name = smtSymbol(raw)
            when {
                name == "true" -> push(termSession.boolConst(true))
                name == "false" -> push(termSession.boolConst(false))
                raw.startsWith("#b") -> push(bitVectors.parseBinaryLiteral(raw))
                raw.startsWith("#x") -> push(bitVectors.parseHexLiteral(raw))
                isSmtNumeral(raw) -> {
                    val value = parseBigInt(raw)
                    push(
                        if (target == SmtTermSort.Real || (target == null && backend.isPureRealLogic)) {
                            termSession.realConst(BigFraction.ofInteger(value))
                        } else {
                            termSession.intConst(value)
                        },
                    )
                }
                isSmtDecimal(raw) -> push(termSession.realConst(checkNotNull(parseRealLiteral(raw))))
                else -> symbol(name, target)
            }
        }

        private fun symbol(name: String, target: SmtTermSort?) {
            locals.lookup(name)?.let { binding ->
                binding.term?.let { return push(it, target) }
                val deferred = binding.deferredExpr
                if (deferred != null) {
                    val savedLocals = locals
                    val scope = LocalScope(checkNotNull(binding.deferredScope))
                    defer {
                        val evaluated = results.removeLast()
                        binding.term = evaluated
                        binding.deferredExpr = null
                        binding.deferredScope = null
                        locals = savedLocals
                        push(evaluated, target)
                    }
                    locals = scope
                    schedule(deferred, SmtTermSort.Bool, null)
                    return
                }
            }
            backend.findDefinition(name)?.let { return call(it, emptyList(), target) }
            backend.findConstant(name)?.let { return push(it.term, target) }
            if (!backend.datatypes.hasOperator(name)) {
                if (name == "pi" && termSession.recordsClauses) return push(backend.realFunctions.pi(), target)
                bail()
            }
            val op = backend.datatypes.resolve(name, emptyList(), target?.let(backend::toSmtSort))
            if (op == null || op.selector != null || op.tester) bail()
            push(construct(op, emptyList()), target)
        }

        private fun construct(op: SmtDatatypeOperator, args: List<SmtTerm>): SmtTerm =
            termSession.construct(backend.toTermSort(op.instance.sort) as SmtTermSort.Datatype, op.constructor, args)

        private fun list(items: List<SExpr>, target: SmtTermSort?) {
            if (items.isEmpty()) bail()
            val args = items.subList(1, items.size)
            val raw = when (val head = items[0]) {
                is SExpr.SList -> return qualifiedCall(head, args, target)
                is SExpr.Atom -> head.text
            }
            when {
                raw == "_" && items.size == 3 -> {
                    val numeral = (items[1] as? SExpr.Atom)?.text?.let(::smtSymbol) ?: bail()
                    val widthText = (items[2] as? SExpr.Atom)?.text ?: bail()
                    push(bitVectors.parseIndexedLiteral(numeral, widthText))
                }
                raw == "!" -> schedule(args.firstOrNull() ?: bail(), target)
                raw == "as" && items.size == 3 -> {
                    val sort = backend.toTermSort(backend.resolveSmtSort(items[2], emptyMap()))
                    if (sort == SmtTermSort.Int) coerceLater(target)
                    schedule(items[1], sort)
                }
                raw == "match" && items.size == 3 -> {
                    defer { match(results.removeLast(), items[2], target) }
                    schedule(items[1], null)
                }
                raw == "let" && items.size == 3 -> bindLet(items[1], items[2], target)
                else -> call(smtSymbol(raw), args, target)
            }
        }

        private fun qualifiedCall(head: SExpr.SList, args: List<SExpr>, target: SmtTermSort?) {
            when (head.headText) {
                "_" -> indexedCall(head, args, target, qualified = false)
                "as" -> {
                    if (head.items.size != 3) bail()
                    val sort = backend.toTermSort(backend.resolveSmtSort(head.items[2], emptyMap()))
                    if (sort == SmtTermSort.Int) coerceLater(target)
                    val inner = head.items[1]
                    if (inner is SExpr.SList && inner.headText == "_") {
                        indexedCall(inner, args, sort, qualified = true)
                    } else {
                        val name = (inner as? SExpr.Atom)?.text?.let(::smtSymbol) ?: bail()
                        if (name == "const" && !termSession.recordsClauses) bail()
                        if (name == "const" && isUnshadowed(name)) {
                            if (sort !is SmtTermSort.Array || args.size != 1) bail()
                            combine(args, sort.element) { (element) -> termSession.constantArray(sort, element) }
                        } else {
                            call(name, args, sort)
                        }
                    }
                }
                else -> bail()
            }
        }

        // The context of a qualified integer may expect a real.
        private fun coerceLater(target: SmtTermSort?) {
            if (target == SmtTermSort.Real) defer { push(results.removeLast(), target) }
        }

        private fun bindLet(bindings: SExpr, body: SExpr, target: SmtTermSort?) {
            val pairs = (bindings as? SExpr.SList)?.items?.map { binding ->
                (binding as? SExpr.SList)?.items?.takeIf { it.size == 2 } ?: bail()
            } ?: bail()
            val names = pairs.map { smtSymbol((it[0] as? SExpr.Atom)?.text ?: bail()) }
            withOperands(pairs.map { it[1] }, null) { values ->
                defer { locals.pop() }
                bind(names, values)
                schedule(body, target)
            }
        }

        private fun match(scrutinee: SmtTerm, casesExpr: SExpr, target: SmtTermSort?) {
            val scrutineeSort = backend.toSmtSort(scrutinee.sort)
            val cases = try {
                backend.datatypes.cases(scrutineeSort, casesExpr)
            } catch (_: UnsupportedSmtException) {
                bail()
            }
            if (cases.isEmpty()) bail()
            defer { push(selectCase(scrutinee, cases, popArgs(cases.size)), target) }
            val guards = caseGuards(scrutinee, cases)
            for ((index, case) in cases.withIndex().reversed()) {
                val variables = case.variables
                if (variables.isNotEmpty()) defer { locals.pop() }
                schedule(case.body, target, guards[index])
                if (variables.isNotEmpty()) {
                    defer {
                        val constructor = case.constructor
                        val fields = variables.indices.map { i ->
                            if (constructor == null) scrutinee
                            else termSession.selectField(scrutinee, constructor, i, isMatched = true)
                        }
                        bind(variables, fields)
                    }
                }
            }
        }

        // Where each case is evaluated: the first one that matches is.
        private fun caseGuards(scrutinee: SmtTerm, cases: List<SmtDatatypeCase>): List<SmtTerm?> {
            if (!guardsDomains) return List(cases.size) { null }
            var remaining = guard
            return cases.map { case ->
                val reached = remaining
                val constructor = case.constructor
                if (constructor == null) {
                    remaining = termSession.boolConst(false)
                    reached
                } else {
                    val matches = termSession.isConstructor(scrutinee, constructor)
                    remaining = branchGuard(reached, termSession.not(matches))
                    branchGuard(reached, matches)
                }
            }
        }

        private fun selectCase(scrutinee: SmtTerm, cases: List<SmtDatatypeCase>, branches: List<SmtTerm>): SmtTerm {
            val numeric = branches.all { it.sort == SmtTermSort.Int || it.sort == SmtTermSort.Real }
            val aligned = if (numeric) alignArithmeticList(branches) else branches
            var selected = aligned.last()
            for (i in aligned.lastIndex - 1 downTo 0) {
                val constructor = cases[i].constructor
                selected = if (constructor == null) aligned[i]
                else backend.choice(termSession.isConstructor(scrutinee, constructor), aligned[i], selected)
            }
            return selected
        }

        private fun call(definition: SmtFunDefinition, args: List<SExpr>, target: SmtTermSort?) {
            if (definition.params.size != args.size) bail()
            if (args.isEmpty()) {
                definition.cachedNullary?.let { return reuse(it, target) }
                val resultSort = backend.toTermSort(definition.resultSort)
                return enter(definition, resultSort, target) { definition.cachedNullary = it }
            }
            val sorts = definition.paramSorts.map { backend.toTermSort(it) }
            val resultSort = backend.toTermSort(definition.resultSort)
            defer {
                val values = popArgs(args.size)
                val cached = definition.cachedApplications?.get(values)
                if (cached != null) {
                    reuse(cached, target)
                } else {
                    enter(definition, resultSort, target) { result ->
                        val cache = definition.cachedApplications
                            ?: HashMap<List<SmtTerm>, SmtLoweredCall>().also { definition.cachedApplications = it }
                        cache[values] = result
                    }
                    bind(definition.params, values)
                }
            }
            for (i in args.indices.reversed()) schedule(args[i], sorts[i])
        }

        private fun reuse(call: SmtLoweredCall, target: SmtTermSort?) {
            if (call.entry != null) backend.realFunctions.reenter(call.entry, guard)
            push(call.result, target)
        }

        private val activeDefinitions = HashSet<SmtFunDefinition>()

        // Lowers the body of [definition] in an empty scope, and hands its term to [remember] before the coercion.
        private inline fun enter(
            definition: SmtFunDefinition,
            resultSort: SmtTermSort,
            target: SmtTermSort?,
            crossinline remember: (SmtLoweredCall) -> Unit,
        ) {
            if (!activeDefinitions.add(definition)) bail("recursive helper definition")
            defer { activeDefinitions.remove(definition) }
            val entry = guard?.let { caller ->
                termSession.declareConst("", SmtTermSort.Bool).also {
                    termSession.assertRootClause(listOf(termSession.not(caller), it))
                }
            }
            val domainsBefore = backend.realFunctions.domainCount
            if (target != null) defer { push(results.removeLast(), target) }
            defer {
                val needsEntry = backend.realFunctions.domainCount > domainsBefore
                remember(SmtLoweredCall(results.last(), if (needsEntry) entry else null))
            }
            val caller = locals
            defer { locals = caller }
            locals = LocalScope()
            schedule(definition.body, resultSort, entry)
        }

        // A call of an indexed identifier such as `(_ extract 3 0)`, whose [target] sort is [qualified] by `as` or only
        // expected by the context.
        private fun indexedCall(
            identifier: SExpr.SList,
            args: List<SExpr>,
            target: SmtTermSort?,
            qualified: Boolean,
        ) {
            if (identifier.items.size < 3) bail()
            val name = (identifier.items[1] as? SExpr.Atom)?.text?.let(::smtSymbol) ?: bail()
            val indices = identifier.items.drop(2).map { (it as? SExpr.Atom)?.text ?: bail() }
            if (indices.size == 1 && (name == "is" || name == "divisible")) {
                if (args.size != 1 || (qualified && target != SmtTermSort.Bool)) bail()
                if (name == "is") {
                    val constructor = smtSymbol(indices[0])
                    combine(args, null) { (argument) ->
                        val op = backend.datatypes.resolve(
                            constructor,
                            listOf(backend.toSmtSort(argument.sort)),
                            SmtSort.Bool,
                            tester = true,
                        ) ?: bail()
                        termSession.isConstructor(argument, op.constructor)
                    }
                } else {
                    combine(args, SmtTermSort.Int) { arithmetic.divisible(indices[0], it) }
                }
                return
            }
            if (name !in SmtIncrementalBitVectors.INDEXED_OPERATORS) bail()
            val argumentSort = if (name == "int_to_bv" || name == "int2bv") SmtTermSort.Int else null
            combine(args, argumentSort, target) { bitVectors.applyIndexedOperator(name, indices, it) }
        }

        private fun call(head: String, args: List<SExpr>, target: SmtTermSort?) {
            backend.findDefinition(head)?.let { return call(it, args, target) }
            val function = backend.findFunction(head)?.symbol
            if (function != null) {
                if (function.parameterSorts.size != args.size) bail()
                defer { push(termSession.apply(function, popArgs(args.size)), target) }
                for (i in args.indices.reversed()) schedule(args[i], function.parameterSorts[i])
            } else if (backend.datatypes.hasOperator(head)) {
                combine(args, null, target) { datatypeOperation(head, it, target) }
            } else {
                builtin(head, args, target)
            }
        }

        private fun datatypeOperation(head: String, args: List<SmtTerm>, target: SmtTermSort?): SmtTerm {
            val sorts = args.map { backend.toSmtSort(it.sort) }
            val op = backend.datatypes.resolve(head, sorts, target?.let(backend::toSmtSort))
                ?: integerSelector(head, sorts, target) ?: bail()
            val coerced = args.indices.map { coerceIfNeeded(args[it], backend.toTermSort(op.arguments[it])) }
            return if (op.selector != null) termSession.selectField(coerced.single(), op.constructor, op.selector)
            else construct(op, coerced)
        }

        // An integer field may stand where a real is expected.
        private fun integerSelector(head: String, sorts: List<SmtSort>, target: SmtTermSort?): SmtDatatypeOperator? =
            if (target == SmtTermSort.Real) backend.datatypes.resolve(head, sorts, SmtSort.Int) else null

        private fun builtin(head: String, args: List<SExpr>, target: SmtTermSort?) {
            val admitted = when (head) {
                "not", "abs", "to_int", "is_int", "to_real", "exp", "log", "sin", "cos" -> args.size == 1
                "mod", "^", "**", "select" -> args.size == 2
                "ite", "store" -> args.size == 3
                "+", "-", "*" -> args.isNotEmpty()
                "xor", "=>", "=", "/", "div", "<", "<=", ">", ">=" -> args.size >= 2
                else -> true
            }
            if (!admitted) bail("unsupported '$head' arity (${args.size})")
            when (head) {
                "not" -> combine(args, SmtTermSort.Bool) { termSession.not(it[0]) }
                "and" -> combine(args, SmtTermSort.Bool) { termSession.and(it) }
                "or" -> combine(args, SmtTermSort.Bool) { termSession.or(it) }
                "xor" -> combine(args, SmtTermSort.Bool) { it.reduce { left, right -> termSession.xor(left, right) } }
                "=>" -> combine(args, SmtTermSort.Bool) {
                    it.reduceRight { premise, conclusion -> termSession.implies(premise, conclusion) }
                }
                "ite" -> {
                    defer {
                        val (condition, yes, no) = popArgs(3)
                        val (alignedYes, alignedNo) = alignArithmeticPair(yes, no)
                        push(backend.choice(condition, alignedYes, alignedNo))
                    }
                    if (guardsDomains) {
                        defer {
                            val condition = results.last()
                            if (condition.sort != SmtTermSort.Bool) bail()
                            schedule(args[2], target, branchGuard(guard, termSession.not(condition)))
                            schedule(args[1], target, branchGuard(guard, condition))
                        }
                    } else {
                        schedule(args[2], target)
                        schedule(args[1], target)
                    }
                    schedule(args[0], SmtTermSort.Bool)
                }
                "=" -> combine(args, null) { terms -> chain(terms) { left, right -> backend.equality(left, right) } }
                "distinct" -> combine(args, null) { termSession.distinct(alignArithmeticList(it)) }
                "+" -> combine(args, target) { termSession.add(alignTo(target, it)) }
                "-" -> combine(args, target) { terms ->
                    val aligned = alignTo(target, terms)
                    when (aligned.size) {
                        1 -> termSession.neg(aligned[0])
                        2 -> termSession.sub(aligned[0], aligned[1])
                        else -> termSession.add(aligned.take(1) + aligned.drop(1).map { termSession.neg(it) })
                    }
                }
                "*" -> combine(args, target, target) { arithmetic.multiply(it, target) }
                "/" -> combine(args, SmtTermSort.Real) { arithmetic.divideReal(it) }
                "div" -> combine(args, SmtTermSort.Int, target) { arithmetic.intDiv(it) }
                "mod" -> combine(args, SmtTermSort.Int, target) { arithmetic.intMod(it) }
                "abs" -> combine(args, null, target) { arithmetic.abs(it, target) }
                "to_int" -> combine(args, SmtTermSort.Real, target) { arithmetic.toInt(it) }
                "is_int" -> combine(args, SmtTermSort.Real) { arithmetic.isInt(it) }
                "^", "**" -> {
                    defer { push(arithmetic.power(head, popArgs(2), target), target) }
                    schedule(args[1], SmtTermSort.Int)
                    schedule(args[0], null)
                }
                "to_real" -> combine(args, SmtTermSort.Int) { (argument) ->
                    if (argument.sort == SmtTermSort.Real) argument else termSession.toReal(argument)
                }
                "<" -> combine(args, null) { terms -> chain(terms) { left, right -> termSession.lt(left, right) } }
                "<=" -> combine(args, null) { terms -> chain(terms) { left, right -> termSession.le(left, right) } }
                ">" -> combine(args, null) { terms -> chain(terms) { left, right -> termSession.gt(left, right) } }
                ">=" -> combine(args, null) { terms -> chain(terms) { left, right -> termSession.ge(left, right) } }
                "select" -> {
                    defer {
                        val (array, index) = popArgs(2)
                        push(termSession.select(array, index), target)
                    }
                    withArray(args[0]) { schedule(args[1], it.index) }
                }
                "store" -> {
                    defer {
                        val (array, index, value) = popArgs(3)
                        push(termSession.store(array, index, value))
                    }
                    withArray(args[0]) {
                        schedule(args[2], it.element)
                        schedule(args[1], it.index)
                    }
                }
                "exp", "log", "sin", "cos" -> {
                    if (!termSession.recordsClauses) bail()
                    val function = checkNotNull(SmtRealFunctions.named(head))
                    combine(args, SmtTermSort.Real, target) { (argument) ->
                        if (argument.sort != SmtTermSort.Real) bail()
                        backend.realFunctions.apply(function, argument, guard)
                    }
                }
                "concat" -> {
                    if (args.size != 2) bail()
                    combine(flattenConcat(args), null, target) { bitVectors.concat(it) }
                }
                in SMT_WORD_OPERATORS, in SMT_WORD_TO_INT_OPERATORS ->
                    combine(args, null, target) { bitVectors.applyOperator(head, it) }
                else -> bail()
            }
        }

        // Flattens nested unshadowed `(concat a b)` trees into MSB-first leaf operands without recursion.
        private fun flattenConcat(initialArgs: List<SExpr>): List<SExpr> {
            val leaves = ArrayList<SExpr>(initialArgs.size)
            val stack = ArrayDeque<SExpr>(initialArgs.size)
            for (i in initialArgs.indices.reversed()) stack.addLast(initialArgs[i])
            while (stack.isNotEmpty()) {
                backend.pollLowering(queryStop)
                val expr = stack.removeLast()
                val list = expr as? SExpr.SList
                val head = (list?.items?.firstOrNull() as? SExpr.Atom)?.text?.let(::smtSymbol)
                if (head == "concat" && list.items.size == 3) {
                    stack.addLast(list.items[2])
                    stack.addLast(list.items[1])
                } else {
                    leaves.add(expr)
                }
            }
            return leaves
        }

        // Lowers [array], leaves its term as an operand and hands its sort to [action].
        private inline fun withArray(array: SExpr, crossinline action: (SmtTermSort.Array) -> Unit) {
            defer { action(results.last().sort as? SmtTermSort.Array ?: bail()) }
            schedule(array, null)
        }

        private fun alignTo(target: SmtTermSort?, terms: List<SmtTerm>): List<SmtTerm> =
            alignArithmeticList(terms, forceReal = target == SmtTermSort.Real)

        // A relation over several terms holds between each two neighbours.
        private inline fun chain(terms: List<SmtTerm>, relate: (SmtTerm, SmtTerm) -> SmtTerm): SmtTerm {
            val links = alignArithmeticList(terms).zipWithNext(relate)
            return if (links.size == 1) links[0] else termSession.and(links)
        }
    }

    private fun coerceIfNeeded(term: SmtTerm, expectedSort: SmtTermSort?): SmtTerm =
        if (expectedSort == SmtTermSort.Real && term.sort == SmtTermSort.Int) termSession.toReal(term) else term

    private fun alignArithmeticPair(a: SmtTerm, b: SmtTerm): Pair<SmtTerm, SmtTerm> = when {
        a.sort == b.sort -> a to b
        a.sort == SmtTermSort.Int && b.sort == SmtTermSort.Real -> termSession.toReal(a) to b
        a.sort == SmtTermSort.Real && b.sort == SmtTermSort.Int -> a to termSession.toReal(b)
        else -> bail()
    }

    private fun alignArithmeticList(terms: List<SmtTerm>, forceReal: Boolean = false): List<SmtTerm> {
        val hasReal = forceReal || terms.any { it.sort == SmtTermSort.Real }
        if (!hasReal) return terms
        return terms.map { if (it.sort == SmtTermSort.Int) termSession.toReal(it) else it }
    }

    private companion object {
        private val STRICT_WORD_ORDERS = setOf("bvult", "bvugt", "bvslt", "bvsgt")

        private val DEFINITE_BOOL_OPERATORS = setOf(
            "and", "or", "not", "=>", "xor", "=", "distinct", "<", "<=", ">", ">=",
        )
    }
}

private fun parseRealLiteral(s: String): BigFraction? {
    val negative = s.startsWith('-')
    val body = if (negative) s.substring(1) else s
    if (body.isEmpty()) return null
    val dot = body.indexOf('.')
    val digits = if (dot < 0) body else body.substring(0, dot) + body.substring(dot + 1)
    if (digits.isEmpty() || digits.any { it !in '0'..'9' }) return null
    var num = parseBigInt(digits)
    if (negative) num = -num
    var den = BIG_ONE
    val ten = BIG_TEN
    if (dot >= 0) repeat(body.length - dot - 1) { den *= ten }
    return BigFraction.of(num, den)
}
