package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.klause.solver.pipeline.SmtArraySelectEntry
import com.eignex.klause.solver.pipeline.SmtArrayStoreEntry
import com.eignex.klause.solver.pipeline.SmtDatatypeConstructor
import com.eignex.klause.solver.pipeline.SmtDatatypeDeclaration
import com.eignex.klause.solver.pipeline.SmtDatatypeField
import com.eignex.klause.solver.pipeline.SmtFunctionSymbol
import com.eignex.klause.solver.pipeline.SmtIncrementalQueryControls
import com.eignex.klause.solver.pipeline.SmtTerm
import com.eignex.klause.solver.pipeline.SmtTermCheckResult
import com.eignex.klause.solver.pipeline.SmtTermModel
import com.eignex.klause.solver.pipeline.SmtTermSession
import com.eignex.klause.solver.pipeline.SmtTermSort
import com.eignex.klause.solver.pipeline.SmtTermValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.coroutines.cancellation.CancellationException

internal data class IncrementalCheckOutcome(
    val result: SmtSessionResult,
    val unsatCoreNames: List<String>?,
    val unsatAssumptionIndices: List<Int>?,
)

/**
 * Thin S-expression adapter driving a persistent [SmtTermSession] for supported ground SMT-LIB
 * fragments (EUF, linear integer/real/mixed arithmetic, extensional arrays, and algebraic datatypes).
 *
 * Any command or term outside the live ground fragment disables the incremental backend for the
 * enclosing scope so [SmtLibSession] transparently falls back to its snapshot solver.
 */
internal class SmtLibIncrementalBackend(
    private val cancellation: ExecutionControl,
) : AutoCloseable {
    private val termSession = SmtTermSession(cancellation)
    private var datatypes = SmtDatatypes(cancellation)
    private var nextDatatypeEpoch = 0
    private val termSortToSmtSort = HashMap<SmtTermSort.Datatype, SmtSort.Uninterpreted>()
    private val frames = arrayListOf(Frame())
    private var logicalDepth = 0
    private var disabledAtDepth = Int.MAX_VALUE

    private class Bailout : RuntimeException()

    private sealed interface ConvertWork {
        class Visit(val value: SmtTermValue, val sort: SmtSort) : ConvertWork
        class Build(val constructor: String, val arity: Int) : ConvertWork
    }

    private data class SortAlias(val params: List<String>, val body: SExpr)

    private data class FunDefinition(
        val params: List<String>,
        val paramSorts: List<SmtSort>,
        val resultSort: SmtSort,
        val body: SExpr,
    )

    private data class DeclaredConstant(
        val declaration: SmtSourceDeclaration,
        val term: SmtTerm,
    )

    private data class DeclaredFunction(
        val declaration: SmtSourceDeclaration,
        val symbol: SmtFunctionSymbol,
    )

    private class Frame(
        val freeSorts: MutableMap<String, Pair<String, Int>> = LinkedHashMap(),
        val sortAliases: MutableMap<String, SortAlias> = LinkedHashMap(),
        val constants: MutableMap<String, DeclaredConstant> = LinkedHashMap(),
        val functions: MutableMap<String, DeclaredFunction> = LinkedHashMap(),
        val definitions: MutableMap<String, FunDefinition> = LinkedHashMap(),
        val datatypeNames: MutableList<String> = ArrayList(),
        val datatypeEpochs: MutableMap<String, Int> = LinkedHashMap(),
    )

    private fun isActive(): Boolean = logicalDepth < disabledAtDepth

    private fun disableCurrentScope() {
        if (logicalDepth < disabledAtDepth) disabledAtDepth = logicalDepth
    }

    fun onSetLogic(logicName: String) {
        if (!isActive()) return
        if (smtSessionSymbol(logicName) !in SUPPORTED_LOGICS) {
            disableCurrentScope()
        }
    }

    fun onPush(count: Int) {
        if (count <= 0) return
        if (isActive()) {
            termSession.push(count)
            repeat(count) { frames.add(Frame()) }
        }
        logicalDepth += count
    }

    fun onPop(count: Int, globalDeclarations: Boolean) {
        if (count <= 0) return
        logicalDepth -= count
        if (logicalDepth < disabledAtDepth) {
            if (disabledAtDepth != Int.MAX_VALUE) {
                if (globalDeclarations) {
                    // Declarations added while disabled at deeper scopes may be global; stay disabled until reset.
                    disabledAtDepth = 0
                    return
                }
                val termPop = termSession.scopeDepth - logicalDepth
                if (termPop > 0) termSession.pop(termPop)
                while (frames.size > logicalDepth + 1) popFrame()
                disabledAtDepth = Int.MAX_VALUE
            } else {
                termSession.pop(count)
                repeat(count) { popFrame() }
            }
        }
    }

    private fun popFrame() {
        val popped = frames.removeAt(frames.lastIndex)
        if (popped.datatypeNames.isNotEmpty()) {
            datatypes.removeDeclared(popped.datatypeNames)
        }
    }

    fun onResetAssertions(globalDeclarations: Boolean) {
        if (globalDeclarations) {
            logicalDepth = 0
            disabledAtDepth = 0
            return
        }
        termSession.reset()
        datatypes = SmtDatatypes(cancellation)
        termSortToSmtSort.clear()
        frames.clear()
        frames.add(Frame())
        logicalDepth = 0
        disabledAtDepth = Int.MAX_VALUE
    }

    fun onReset() {
        termSession.reset()
        datatypes = SmtDatatypes(cancellation)
        termSortToSmtSort.clear()
        frames.clear()
        frames.add(Frame())
        logicalDepth = 0
        disabledAtDepth = Int.MAX_VALUE
    }

    fun onCommand(command: SExpr.SList, global: Boolean, assertionName: String?) {
        if (!isActive()) return
        try {
            val head = (command.items.firstOrNull() as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: bail()
            val targetFrame = if (global) frames.first() else frames.last()
            when (head) {
                "declare-datatype", "declare-datatypes" -> {
                    val headers = try {
                        datatypes.headers(command)
                    } catch (_: UnsupportedSmtException) {
                        bail()
                    }
                    val epoch = nextDatatypeEpoch++
                    val added = ArrayList<String>(headers.size)
                    for ((spelling, arity) in headers) {
                        val key = smtSessionSymbol(spelling)
                        targetFrame.freeSorts[key] = spelling to arity
                        targetFrame.datatypeNames.add(key)
                        targetFrame.datatypeEpochs[key] = epoch
                        added.add(key)
                    }
                    try {
                        datatypes.declare(command) { sortExpr, params ->
                            resolveSmtSort(sortExpr, params)
                        }
                    } catch (_: UnsupportedSmtException) {
                        for (key in added) {
                            targetFrame.freeSorts.remove(key)
                            targetFrame.datatypeNames.remove(key)
                            targetFrame.datatypeEpochs.remove(key)
                        }
                        datatypes.removeDeclared(added)
                        bail()
                    }
                }

                "declare-sort" -> {
                    val spelling = (command.items[1] as SExpr.Atom).text
                    val key = smtSessionSymbol(spelling)
                    val arity = (command.items[2] as SExpr.Atom).text.toIntOrNull() ?: bail()
                    targetFrame.freeSorts[key] = spelling to arity
                }

                "define-sort" -> {
                    val key = smtSessionSymbol((command.items[1] as SExpr.Atom).text)
                    val params = (command.items[2] as SExpr.SList).items.map {
                        smtSessionSymbol((it as SExpr.Atom).text)
                    }
                    targetFrame.sortAliases[key] = SortAlias(params, command.items[3])
                }

                "declare-const" -> {
                    val spelling = (command.items[1] as SExpr.Atom).text
                    val key = smtSessionSymbol(spelling)
                    val smtSort = resolveSmtSort(command.items[2], emptyMap())
                    val termSort = toTermSort(smtSort)
                    val term = termSession.declareConst(spelling, termSort)
                    val decl = SmtSourceDeclaration(spelling, emptyList(), smtSort)
                    targetFrame.constants[key] = DeclaredConstant(decl, term)
                }

                "declare-fun" -> {
                    val spelling = (command.items[1] as SExpr.Atom).text
                    val key = smtSessionSymbol(spelling)
                    val paramSmtSorts = (command.items[2] as SExpr.SList).items.map { resolveSmtSort(it, emptyMap()) }
                    val resultSmtSort = resolveSmtSort(command.items[3], emptyMap())
                    val resultTermSort = toTermSort(resultSmtSort)
                    val decl = SmtSourceDeclaration(spelling, paramSmtSorts, resultSmtSort)
                    if (paramSmtSorts.isEmpty()) {
                        val term = termSession.declareConst(spelling, resultTermSort)
                        targetFrame.constants[key] = DeclaredConstant(decl, term)
                    } else {
                        val paramTermSorts = paramSmtSorts.map(::toTermSort)
                        val sym = termSession.declareFun(spelling, paramTermSorts, resultTermSort)
                        targetFrame.functions[key] = DeclaredFunction(decl, sym)
                    }
                }

                "define-const" -> {
                    val key = smtSessionSymbol((command.items[1] as SExpr.Atom).text)
                    val resultSmtSort = resolveSmtSort(command.items[2], emptyMap())
                    toTermSort(resultSmtSort)
                    targetFrame.definitions[key] = FunDefinition(
                        emptyList(),
                        emptyList(),
                        resultSmtSort,
                        command.items[3],
                    )
                }

                "define-fun" -> {
                    val key = smtSessionSymbol((command.items[1] as SExpr.Atom).text)
                    val paramPairs = (command.items[2] as SExpr.SList).items.map { it as SExpr.SList }
                    val paramNames = paramPairs.map { smtSessionSymbol((it.items[0] as SExpr.Atom).text) }
                    val paramSmtSorts = paramPairs.map { resolveSmtSort(it.items[1], emptyMap()) }
                    val resultSmtSort = resolveSmtSort(command.items[3], emptyMap())
                    paramSmtSorts.forEach(::toTermSort)
                    toTermSort(resultSmtSort)
                    targetFrame.definitions[key] = FunDefinition(
                        paramNames,
                        paramSmtSorts,
                        resultSmtSort,
                        command.items[4],
                    )
                }

                "assert" -> {
                    val lowered = lowerExpr(command.items[1], emptyMap(), expectedSort = SmtTermSort.Bool)
                    if (lowered.sort != SmtTermSort.Bool) bail()
                    termSession.assertFormula(lowered, name = assertionName)
                }

                else -> bail()
            }
        } catch (_: Bailout) {
            disableCurrentScope()
        }
    }

    fun checkSat(
        assumptions: List<SExpr>,
        extraDefinitions: List<SExpr.SList>,
        globalDefinitions: Boolean,
        sourceCommands: List<SExpr.SList>,
        reproducibleResourceLimit: Long,
        minimizeCore: Boolean,
        controls: SmtIncrementalQueryControls,
    ): IncrementalCheckOutcome? {
        if (!isActive()) return null
        val targetFrame = if (globalDefinitions) frames.first() else frames.last()
        val addedDefKeys = ArrayList<Pair<String, FunDefinition?>>()
        val assumptionTerms = try {
            for (def in extraDefinitions) {
                val head = (def.items.firstOrNull() as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: bail()
                if (head != "define-fun") bail()
                val key = smtSessionSymbol((def.items[1] as SExpr.Atom).text)
                val paramPairs = (def.items[2] as SExpr.SList).items.map { it as SExpr.SList }
                val paramNames = paramPairs.map { smtSessionSymbol((it.items[0] as SExpr.Atom).text) }
                val paramSmtSorts = paramPairs.map { resolveSmtSort(it.items[1], emptyMap()) }
                val resultSmtSort = resolveSmtSort(def.items[3], emptyMap())
                paramSmtSorts.forEach(::toTermSort)
                toTermSort(resultSmtSort)
                val previous = targetFrame.definitions.put(
                    key,
                    FunDefinition(paramNames, paramSmtSorts, resultSmtSort, def.items[4]),
                )
                addedDefKeys.add(key to previous)
            }
            assumptions.map { expr ->
                val term = lowerExpr(expr, emptyMap(), expectedSort = SmtTermSort.Bool)
                if (term.sort != SmtTermSort.Bool) bail()
                term
            }
        } catch (_: Bailout) {
            for ((key, previous) in addedDefKeys.asReversed()) {
                if (previous == null) targetFrame.definitions.remove(key) else targetFrame.definitions[key] = previous
            }
            return null
        }

        val workLimit = when {
            reproducibleResourceLimit > 0L && controls.workLimit > 0L ->
                minOf(reproducibleResourceLimit, controls.workLimit)
            reproducibleResourceLimit > 0L -> reproducibleResourceLimit
            else -> controls.workLimit
        }
        val maxDecisions = if (reproducibleResourceLimit > 0L) {
            minOf(reproducibleResourceLimit, controls.maxDecisions)
        } else {
            controls.maxDecisions
        }
        val verdict = termSession.checkSat(
            assumptions = assumptionTerms,
            queryCancellation = controls.cancellation,
            maxDecisions = maxDecisions,
            workLimit = workLimit,
            minimizeCore = minimizeCore,
            nodeBudget = controls.nodeBudget,
        )
        val stats = listOf(
            "learned-clauses" to termSession.learnedClauseCount.toString(),
        )
        return when (verdict) {
            is SmtTermCheckResult.Satisfiable -> {
                val model = buildSessionModel(verdict.model, sourceCommands)
                IncrementalCheckOutcome(
                    result = SmtSessionResult("sat", model = model, statistics = stats),
                    unsatCoreNames = null,
                    unsatAssumptionIndices = null,
                )
            }

            is SmtTermCheckResult.Unsatisfiable -> {
                IncrementalCheckOutcome(
                    result = SmtSessionResult("unsat", statistics = stats),
                    unsatCoreNames = verdict.unsatCore,
                    unsatAssumptionIndices = verdict.unsatAssumptionIndices,
                )
            }

            is SmtTermCheckResult.Unknown -> {
                IncrementalCheckOutcome(
                    result = SmtSessionResult("unknown", reasonUnknown = verdict.reason, statistics = stats),
                    unsatCoreNames = null,
                    unsatAssumptionIndices = null,
                )
            }
        }
    }

    override fun close() {
        termSession.close()
    }

    private fun resolveSmtSort(expr: SExpr, subst: Map<String, SmtSort>): SmtSort = when (expr) {
        is SExpr.Atom -> {
            val key = smtSessionSymbol(expr.text)
            subst[key]?.let { return it }
            when (key) {
                "Bool" -> SmtSort.Bool
                "Int" -> SmtSort.Int
                "Real" -> SmtSort.Real
                else -> {
                    val alias = findSortAlias(key)
                    if (alias != null) {
                        if (alias.params.isNotEmpty()) bail()
                        resolveSmtSort(alias.body, emptyMap())
                    } else {
                        val free = findFreeSort(key) ?: bail()
                        if (free.second != 0) bail()
                        SmtSort.Uninterpreted(free.first, emptyList())
                    }
                }
            }
        }

        is SExpr.SList -> {
            val headAtom = expr.items.firstOrNull() as? SExpr.Atom ?: bail()
            val head = smtSessionSymbol(headAtom.text)
            if (head == "_") bail()
            if (head == "Array" && expr.items.size == 3) {
                SmtSort.Array(
                    resolveSmtSort(expr.items[1], subst),
                    resolveSmtSort(expr.items[2], subst),
                )
            } else {
                val args = expr.items.drop(1).map { resolveSmtSort(it, subst) }
                val alias = findSortAlias(head)
                if (alias != null) {
                    if (alias.params.size != args.size) bail()
                    resolveSmtSort(alias.body, alias.params.zip(args).toMap())
                } else {
                    val free = findFreeSort(head) ?: bail()
                    if (free.second != args.size) bail()
                    SmtSort.Uninterpreted(free.first, args)
                }
            }
        }
    }

    private fun toTermSort(sort: SmtSort, pendingDatatypes: Set<SmtTermSort.Datatype> = emptySet()): SmtTermSort =
        when (sort) {
            SmtSort.Bool -> SmtTermSort.Bool
            SmtSort.Int -> SmtTermSort.Int
            SmtSort.Real -> SmtTermSort.Real
            is SmtSort.BitVector, is SmtSort.FloatingPoint, SmtSort.RoundingMode -> bail()
            is SmtSort.Uninterpreted -> {
                if (datatypes.instance(sort) != null) {
                    val dtSort = makeDatatypeTermSort(sort, pendingDatatypes)
                    if (dtSort !in pendingDatatypes && !termSession.isDatatypeDeclared(dtSort)) {
                        val depth = sortDepth(sort)
                        // Indirect non-uniform polymorphic recursion through an enclosing sort can expand unboundedly.
                        if (pendingDatatypes.any { pending ->
                                pending.name == dtSort.name &&
                                    termSortToSmtSort[pending]?.let { depth > sortDepth(it) } == true
                            }
                        ) {
                            bail()
                        }
                        declareDatatypeGroup(sort, pendingDatatypes)
                    }
                    dtSort
                } else {
                    SmtTermSort.Uninterpreted(
                        smtSessionSymbol(sort.name),
                        sort.arguments.map { toTermSort(it, pendingDatatypes) },
                    )
                }
            }

            is SmtSort.Array -> SmtTermSort.Array(
                toTermSort(sort.index, pendingDatatypes),
                toTermSort(sort.element, pendingDatatypes),
            )
        }

    private fun makeDatatypeTermSort(
        sort: SmtSort.Uninterpreted,
        pendingDatatypes: Set<SmtTermSort.Datatype> = emptySet(),
    ): SmtTermSort.Datatype {
        val key = smtSessionSymbol(sort.name)
        val epoch = findDatatypeEpoch(key) ?: bail()
        val args = sort.arguments.map { toTermSort(it, pendingDatatypes) }
        val dtSort = SmtTermSort.Datatype("$key#$epoch", args)
        termSortToSmtSort[dtSort] = sort
        return dtSort
    }

    private fun declareDatatypeGroup(
        rootSort: SmtSort.Uninterpreted,
        outerPending: Set<SmtTermSort.Datatype>,
    ) {
        val groupNames = datatypes.group(rootSort)
        val collected = LinkedHashMap<SmtTermSort.Datatype, SmtSort.Uninterpreted>()
        val firstDepthForHead = HashMap<String, Int>()
        val queue = ArrayDeque<SmtSort.Uninterpreted>()
        val rootTermSort = makeDatatypeTermSort(rootSort, outerPending)
        collected[rootTermSort] = rootSort
        firstDepthForHead[smtSessionSymbol(rootSort.name)] = sortDepth(rootSort)
        queue.addLast(rootSort)

        while (queue.isNotEmpty()) {
            cancellation.charge(1L)
            if (cancellation()) bail()
            val current = queue.removeFirst()
            val instance = datatypes.instance(current) ?: bail()
            for (ctor in instance.constructors) {
                for (field in ctor.fields) {
                    val fieldNamed = field.sort as? SmtSort.Uninterpreted ?: continue
                    val fieldHead = smtSessionSymbol(fieldNamed.name)
                    if (fieldHead in groupNames) {
                        val fieldDtSort = makeDatatypeTermSort(fieldNamed, outerPending)
                        if (fieldDtSort !in collected) {
                            val depth = sortDepth(fieldNamed)
                            val initialDepth = firstDepthForHead[fieldHead]
                            // Non-uniform polymorphic recursion can expand unboundedly; decline incremental mode.
                            if (initialDepth != null && depth > initialDepth) bail()
                            collected[fieldDtSort] = fieldNamed
                            if (initialDepth == null) firstDepthForHead[fieldHead] = depth
                            queue.addLast(fieldNamed)
                        }
                    }
                }
            }
        }

        val pending = outerPending + collected.keys
        val declarations = ArrayList<SmtDatatypeDeclaration>(collected.size)
        for ((dtSort, smtSort) in collected) {
            if (termSession.isDatatypeDeclared(dtSort)) continue
            val instance = datatypes.instance(smtSort) ?: bail()
            val constructors = instance.constructors.map { ctor ->
                SmtDatatypeConstructor(
                    name = ctor.name,
                    fields = ctor.fields.map { field ->
                        SmtDatatypeField(field.name, toTermSort(field.sort, pending))
                    },
                )
            }
            declarations.add(SmtDatatypeDeclaration(dtSort, constructors))
        }
        if (declarations.isNotEmpty()) {
            try {
                termSession.declareDatatypes(declarations)
            } catch (_: IllegalArgumentException) {
                bail()
            }
        }
    }

    private fun toSmtSort(termSort: SmtTermSort): SmtSort = when (termSort) {
        SmtTermSort.Bool -> SmtSort.Bool
        SmtTermSort.Int -> SmtSort.Int
        SmtTermSort.Real -> SmtSort.Real
        is SmtTermSort.Array -> SmtSort.Array(toSmtSort(termSort.index), toSmtSort(termSort.element))
        is SmtTermSort.Datatype -> termSortToSmtSort[termSort] ?: bail()
        is SmtTermSort.Uninterpreted -> SmtSort.Uninterpreted(
            findFreeSort(termSort.name)?.first ?: termSort.name,
            termSort.arguments.map(::toSmtSort),
        )
    }

    private fun lowerExpr(expr: SExpr, locals: Map<String, SmtTerm>, expectedSort: SmtTermSort? = null): SmtTerm =
        when (expr) {
            is SExpr.Atom -> lowerAtom(expr.text, locals, expectedSort)
            is SExpr.SList -> lowerList(expr, locals, expectedSort)
        }

    private fun lowerAtom(raw: String, locals: Map<String, SmtTerm>, expectedSort: SmtTermSort?): SmtTerm {
        if (raw == "true") return termSession.boolConst(true)
        if (raw == "false") return termSession.boolConst(false)
        if (isNumeral(raw)) {
            val intVal = parseBigInt(raw)
            return if (expectedSort == SmtTermSort.Real) {
                termSession.realConst(BigFraction.of(intVal, BIG_ONE))
            } else {
                termSession.intConst(intVal)
            }
        }
        if (isDecimal(raw)) {
            return termSession.realConst(parseDecimalFraction(raw))
        }
        val key = smtSessionSymbol(raw)
        locals[key]?.let { return coerceIfNeeded(it, expectedSort) }
        findDefinition(key)?.let { def ->
            if (def.params.isNotEmpty()) bail()
            return coerceIfNeeded(lowerExpr(def.body, emptyMap(), toTermSort(def.resultSort)), expectedSort)
        }
        findConstant(key)?.let { return coerceIfNeeded(it.term, expectedSort) }
        if (datatypes.hasOperator(key)) {
            val expectedSmt = expectedSort?.let(::toSmtSort)
            val op = datatypes.resolve(key, emptyList(), expectedSmt)
            if (op != null && op.selector == null && !op.tester) {
                val dtSort = toTermSort(op.instance.sort) as SmtTermSort.Datatype
                return coerceIfNeeded(termSession.construct(dtSort, op.constructor, emptyList()), expectedSort)
            }
        }
        bail()
    }

    private fun lowerList(list: SExpr.SList, locals: Map<String, SmtTerm>, expectedSort: SmtTermSort?): SmtTerm {
        if (list.items.isEmpty()) bail()
        val headExpr = list.items[0]
        if (headExpr is SExpr.SList) {
            val headTag = (headExpr.items.firstOrNull() as? SExpr.Atom)?.text
            if (headTag == "_" && headExpr.items.size == 3 &&
                (headExpr.items[1] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) == "is"
            ) {
                val ctorName = (headExpr.items[2] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: bail()
                return lowerTester(ctorName, list.items.drop(1), locals)
            }
            if (headTag == "as" && headExpr.items.size == 3) {
                val targetSort = toTermSort(resolveSmtSort(headExpr.items[2], emptyMap()))
                val inner = headExpr.items[1]
                if (inner is SExpr.SList &&
                    (inner.items.firstOrNull() as? SExpr.Atom)?.text == "_" &&
                    inner.items.size == 3 &&
                    (inner.items[1] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) == "is"
                ) {
                    if (targetSort != SmtTermSort.Bool) bail()
                    val ctorName = (inner.items[2] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: bail()
                    return lowerTester(ctorName, list.items.drop(1), locals)
                }
                val innerName = (inner as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: bail()
                if (innerName == "const") bail()
                return lowerCall(innerName, list.items.drop(1), locals, targetSort)
            }
            bail()
        }
        val rawHead = (headExpr as? SExpr.Atom)?.text ?: bail()
        if (rawHead == "!") {
            if (list.items.size < 2) bail()
            return lowerExpr(list.items[1], locals, expectedSort)
        }
        if (rawHead == "as" && list.items.size == 3) {
            val targetSort = toTermSort(resolveSmtSort(list.items[2], emptyMap()))
            return lowerExpr(list.items[1], locals, targetSort)
        }
        if (rawHead == "match" && list.items.size == 3) {
            return lowerMatch(list.items[1], list.items[2], locals, expectedSort)
        }
        if (rawHead == "let" && list.items.size == 3) {
            val bindings = (list.items[1] as? SExpr.SList)?.items ?: bail()
            val extended = LinkedHashMap(locals)
            for (binding in bindings) {
                val pair = binding as? SExpr.SList ?: bail()
                if (pair.items.size != 2) bail()
                val name = smtSessionSymbol((pair.items[0] as? SExpr.Atom)?.text ?: bail())
                extended[name] = lowerExpr(pair.items[1], locals)
            }
            return lowerExpr(list.items[2], extended, expectedSort)
        }
        val head = smtSessionSymbol(rawHead)
        return lowerCall(head, list.items.drop(1), locals, expectedSort)
    }

    private fun lowerTester(ctorName: String, rawArgs: List<SExpr>, locals: Map<String, SmtTerm>): SmtTerm {
        if (rawArgs.size != 1) bail()
        val arg = lowerExpr(rawArgs[0], locals)
        val argSmtSort = toSmtSort(arg.sort)
        val op = datatypes.resolve(ctorName, listOf(argSmtSort), SmtSort.Bool, tester = true) ?: bail()
        return termSession.isConstructor(arg, op.constructor)
    }

    private fun lowerMatch(
        scrutineeExpr: SExpr,
        casesExpr: SExpr,
        locals: Map<String, SmtTerm>,
        expectedSort: SmtTermSort?,
    ): SmtTerm {
        val scrutinee = lowerExpr(scrutineeExpr, locals)
        val scrutineeSmtSort = toSmtSort(scrutinee.sort)
        val cases = try {
            datatypes.cases(scrutineeSmtSort, casesExpr)
        } catch (_: UnsupportedSmtException) {
            bail()
        }
        val branchTerms = ArrayList<SmtTerm>(cases.size)
        for (case in cases) {
            val extended = LinkedHashMap(locals)
            if (case.constructor == null) {
                for (v in case.variables) extended[v] = scrutinee
            } else {
                for (i in case.variables.indices) {
                    extended[case.variables[i]] = termSession.selectField(scrutinee, case.constructor, i)
                }
            }
            branchTerms.add(lowerExpr(case.body, extended, expectedSort))
        }
        val aligned = if (branchTerms.any { it.sort == SmtTermSort.Real } &&
            branchTerms.all { it.sort == SmtTermSort.Int || it.sort == SmtTermSort.Real }
        ) {
            alignArithmeticList(branchTerms, forceReal = true)
        } else {
            branchTerms
        }
        var acc = aligned.last()
        for (i in aligned.lastIndex - 1 downTo 0) {
            val ctor = cases[i].constructor
            acc = if (ctor == null) {
                aligned[i]
            } else {
                termSession.ite(termSession.isConstructor(scrutinee, ctor), aligned[i], acc)
            }
        }
        return coerceIfNeeded(acc, expectedSort)
    }

    private fun lowerCall(
        head: String,
        rawArgs: List<SExpr>,
        locals: Map<String, SmtTerm>,
        expectedSort: SmtTermSort?,
    ): SmtTerm {
        findDefinition(head)?.let { def ->
            if (def.params.size != rawArgs.size) bail()
            val paramBindings = LinkedHashMap<String, SmtTerm>(def.params.size)
            for (i in def.params.indices) {
                val paramTermSort = toTermSort(def.paramSorts[i])
                paramBindings[def.params[i]] = lowerExpr(rawArgs[i], locals, paramTermSort)
            }
            return coerceIfNeeded(lowerExpr(def.body, paramBindings, toTermSort(def.resultSort)), expectedSort)
        }
        findFunction(head)?.let { declFun ->
            val expectedParamSorts = declFun.symbol.parameterSorts
            if (expectedParamSorts.size != rawArgs.size) bail()
            val args = rawArgs.indices.map { i -> lowerExpr(rawArgs[i], locals, expectedParamSorts[i]) }
            return coerceIfNeeded(termSession.apply(declFun.symbol, args), expectedSort)
        }
        if (datatypes.hasOperator(head)) {
            val loweredArgs = rawArgs.map { lowerExpr(it, locals) }
            val argSmtSorts = loweredArgs.map { toSmtSort(it.sort) }
            val expectedSmt = expectedSort?.let(::toSmtSort)
            val op = datatypes.resolve(head, argSmtSorts, expectedSmt) ?: bail()
            val coerced = loweredArgs.indices.map { i ->
                coerceIfNeeded(loweredArgs[i], toTermSort(op.arguments[i]))
            }
            val result = if (op.selector != null) {
                termSession.selectField(coerced.single(), op.constructor, op.selector)
            } else {
                val dtSort = toTermSort(op.instance.sort) as SmtTermSort.Datatype
                termSession.construct(dtSort, op.constructor, coerced)
            }
            return coerceIfNeeded(result, expectedSort)
        }
        return when (head) {
            "not" -> {
                if (rawArgs.size != 1) bail()
                termSession.not(lowerExpr(rawArgs[0], locals, SmtTermSort.Bool))
            }

            "and" -> termSession.and(rawArgs.map { lowerExpr(it, locals, SmtTermSort.Bool) })

            "or" -> termSession.or(rawArgs.map { lowerExpr(it, locals, SmtTermSort.Bool) })

            "xor" -> {
                if (rawArgs.size < 2) bail()
                var acc = lowerExpr(rawArgs[0], locals, SmtTermSort.Bool)
                for (i in 1 until rawArgs.size) {
                    acc = termSession.xor(acc, lowerExpr(rawArgs[i], locals, SmtTermSort.Bool))
                }
                acc
            }

            "=>" -> {
                if (rawArgs.size < 2) bail()
                var acc = lowerExpr(rawArgs.last(), locals, SmtTermSort.Bool)
                for (i in rawArgs.lastIndex - 1 downTo 0) {
                    acc = termSession.implies(lowerExpr(rawArgs[i], locals, SmtTermSort.Bool), acc)
                }
                acc
            }

            "ite" -> {
                if (rawArgs.size != 3) bail()
                val cond = lowerExpr(rawArgs[0], locals, SmtTermSort.Bool)
                val t = lowerExpr(rawArgs[1], locals, expectedSort)
                val e = lowerExpr(rawArgs[2], locals, expectedSort)
                val (ct, ce) = alignArithmeticPair(t, e)
                termSession.ite(cond, ct, ce)
            }

            "=" -> {
                if (rawArgs.size < 2) bail()
                val lowered = rawArgs.map { lowerExpr(it, locals) }
                val aligned = alignArithmeticList(lowered)
                if (aligned.size == 2) {
                    termSession.eq(aligned[0], aligned[1])
                } else {
                    termSession.and((0 until aligned.lastIndex).map { i -> termSession.eq(aligned[i], aligned[i + 1]) })
                }
            }

            "distinct" -> {
                val lowered = rawArgs.map { lowerExpr(it, locals) }
                termSession.distinct(alignArithmeticList(lowered))
            }

            "+" -> {
                if (rawArgs.isEmpty()) bail()
                val lowered = rawArgs.map { lowerExpr(it, locals, expectedSort) }
                val aligned = alignArithmeticList(lowered, forceReal = expectedSort == SmtTermSort.Real)
                termSession.add(aligned)
            }

            "-" -> {
                if (rawArgs.isEmpty()) bail()
                if (rawArgs.size == 1) {
                    val arg = lowerExpr(rawArgs[0], locals, expectedSort)
                    val coerced = if (expectedSort == SmtTermSort.Real && arg.sort == SmtTermSort.Int) {
                        termSession.toReal(arg)
                    } else {
                        arg
                    }
                    termSession.neg(coerced)
                } else {
                    val lowered = rawArgs.map { lowerExpr(it, locals, expectedSort) }
                    val aligned = alignArithmeticList(lowered, forceReal = expectedSort == SmtTermSort.Real)
                    var acc = aligned[0]
                    for (i in 1 until aligned.size) acc = termSession.sub(acc, aligned[i])
                    acc
                }
            }

            "*" -> lowerLinearMultiply(rawArgs, locals, expectedSort)

            "/" -> lowerLinearDivide(rawArgs, locals)

            "to_real" -> {
                if (rawArgs.size != 1) bail()
                val arg = lowerExpr(rawArgs[0], locals, SmtTermSort.Int)
                if (arg.sort == SmtTermSort.Real) arg else termSession.toReal(arg)
            }

            "<", "<=", ">", ">=" -> {
                if (rawArgs.size < 2) bail()
                val lowered = rawArgs.map { lowerExpr(it, locals) }
                val aligned = alignArithmeticList(lowered)
                val comparisons = (0 until aligned.lastIndex).map { i ->
                    when (head) {
                        "<" -> termSession.lt(aligned[i], aligned[i + 1])
                        "<=" -> termSession.le(aligned[i], aligned[i + 1])
                        ">" -> termSession.gt(aligned[i], aligned[i + 1])
                        else -> termSession.ge(aligned[i], aligned[i + 1])
                    }
                }
                if (comparisons.size == 1) comparisons[0] else termSession.and(comparisons)
            }

            "select" -> {
                if (rawArgs.size != 2) bail()
                val arr = lowerExpr(rawArgs[0], locals)
                val arrSort = arr.sort as? SmtTermSort.Array ?: bail()
                val idx = lowerExpr(rawArgs[1], locals, arrSort.index)
                coerceIfNeeded(termSession.select(arr, idx), expectedSort)
            }

            "store" -> {
                if (rawArgs.size != 3) bail()
                val arr = lowerExpr(rawArgs[0], locals)
                val arrSort = arr.sort as? SmtTermSort.Array ?: bail()
                val idx = lowerExpr(rawArgs[1], locals, arrSort.index)
                val value = lowerExpr(rawArgs[2], locals, arrSort.element)
                termSession.store(arr, idx, value)
            }

            else -> bail()
        }
    }

    private fun lowerLinearMultiply(
        rawArgs: List<SExpr>,
        locals: Map<String, SmtTerm>,
        expectedSort: SmtTermSort?,
    ): SmtTerm {
        if (rawArgs.size < 2) bail()
        var isReal = expectedSort == SmtTermSort.Real
        var constFactor = BigFraction.ONE
        var nonConst: SmtTerm? = null
        for (raw in rawArgs) {
            val constant = tryEvalConstantRational(raw, locals)
            if (constant != null) {
                if (constant.second) isReal = true
                constFactor *= constant.first
            } else {
                if (nonConst != null) bail()
                val term = lowerExpr(raw, locals)
                if (term.sort == SmtTermSort.Real) isReal = true
                else if (term.sort != SmtTermSort.Int) bail()
                nonConst = term
            }
        }
        val target = nonConst
        if (target == null) {
            return if (isReal) {
                termSession.realConst(constFactor)
            } else {
                if (!constFactor.isInteger) bail()
                termSession.intConst(constFactor.num)
            }
        }
        return if (isReal) {
            val realTarget = if (target.sort == SmtTermSort.Int) termSession.toReal(target) else target
            termSession.mul(constFactor, realTarget)
        } else {
            if (!constFactor.isInteger) bail()
            termSession.mul(constFactor.num, target)
        }
    }

    private fun lowerLinearDivide(rawArgs: List<SExpr>, locals: Map<String, SmtTerm>): SmtTerm {
        if (rawArgs.size < 2) bail()
        val numerator = lowerExpr(rawArgs[0], locals, SmtTermSort.Real)
        val realNum = if (numerator.sort == SmtTermSort.Int) termSession.toReal(numerator) else numerator
        if (realNum.sort != SmtTermSort.Real) bail()
        var divisor = BigFraction.ONE
        for (i in 1 until rawArgs.size) {
            val c = tryEvalConstantRational(rawArgs[i], locals) ?: bail()
            if (c.first == BigFraction.ZERO) bail()
            divisor *= c.first
        }
        val reciprocal = BigFraction.of(divisor.den, divisor.num)
        return termSession.mul(reciprocal, realNum)
    }

    private fun tryEvalConstantRational(expr: SExpr, locals: Map<String, SmtTerm>): Pair<BigFraction, Boolean>? {
        return when (expr) {
            is SExpr.Atom -> {
                when {
                    isNumeral(expr.text) -> BigFraction.of(parseBigInt(expr.text), BIG_ONE) to false
                    isDecimal(expr.text) -> parseDecimalFraction(expr.text) to true
                    else -> null
                }
            }

            is SExpr.SList -> {
                val head = (expr.items.firstOrNull() as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: return null
                when {
                    head == "-" && expr.items.size == 2 -> {
                        val inner = tryEvalConstantRational(expr.items[1], locals) ?: return null
                        inner.first.negated() to inner.second
                    }

                    head == "/" && expr.items.size == 3 -> {
                        val num = tryEvalConstantRational(expr.items[1], locals) ?: return null
                        val den = tryEvalConstantRational(expr.items[2], locals) ?: return null
                        if (den.first == BigFraction.ZERO) return null
                        val inv = BigFraction.of(den.first.den, den.first.num)
                        (num.first * inv) to true
                    }

                    head == "to_real" && expr.items.size == 2 -> {
                        val inner = tryEvalConstantRational(expr.items[1], locals) ?: return null
                        inner.first to true
                    }

                    else -> null
                }
            }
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

    private fun buildSessionModel(
        termModel: SmtTermModel,
        sourceCommands: List<SExpr.SList>,
    ): SmtSessionModel {
        val freeSorts = LinkedHashMap<String, Int>()
        val declaredConstants = ArrayList<DeclaredConstant>()
        val declaredFunctions = ArrayList<DeclaredFunction>()
        for (frame in frames) {
            for ((k, v) in frame.freeSorts) freeSorts[k] = v.second
            declaredConstants.addAll(frame.constants.values)
            declaredFunctions.addAll(frame.functions.values)
        }

        val uninterpretedNames = HashMap<Pair<SmtSort, Int>, String>()
        var nextAbstract = 0
        fun abstractValue(sort: SmtSort, rep: Int): SmtValue.Uninterpreted {
            val id = uninterpretedNames.getOrPut(sort to rep) { "@val${nextAbstract++}" }
            return SmtValue.Uninterpreted(sort, id)
        }

        val arrayRepValues = HashMap<Pair<SmtSort.Array, Int>, SmtValue.Array>()
        lateinit var defaultValueFor: (SmtSort) -> SmtValue
        defaultValueFor = { sort: SmtSort ->
            when (sort) {
                SmtSort.Bool -> SmtValue.Boolean(false)
                SmtSort.Int -> SmtValue.Integer("0")
                SmtSort.Real -> SmtValue.Real("0.0")
                is SmtSort.BitVector -> SmtValue.BitVector("0".repeat(sort.width))
                is SmtSort.FloatingPoint -> SmtValue.FloatingPoint(
                    false,
                    "0".repeat(sort.exponentBits),
                    "0".repeat(sort.significandBits - 1),
                )
                SmtSort.RoundingMode -> SmtValue.RoundingMode("RNE")
                is SmtSort.Uninterpreted -> {
                    val instance = datatypes.instance(sort)
                    if (instance != null) {
                        minimalDatatypeValue(instance, defaultValueFor)
                    } else {
                        abstractValue(sort, -1)
                    }
                }

                is SmtSort.Array -> SmtValue.Array(sort, defaultValueFor(sort.element), emptyList())
            }
        }

        lateinit var valueOfTerm: (SmtTerm, SmtSort) -> SmtValue
        lateinit var convertTermValue: (SmtTermValue, SmtSort) -> SmtValue

        // Index array selects and stores by equivalence-class representative for extensional model synthesis.
        val selectsByArrayRep = HashMap<Int, ArrayList<SmtArraySelectEntry>>()
        for (sel in termModel.arraySelects) {
            val rep = termModel.representative(sel.array)
            if (rep >= 0) selectsByArrayRep.getOrPut(rep) { ArrayList() }.add(sel)
        }
        val storeByResultRep = HashMap<Int, SmtArrayStoreEntry>()
        for (st in termModel.arrayStores) {
            val rep = termModel.representative(st.result)
            val baseRep = termModel.representative(st.base)
            if (rep >= 0 && rep != baseRep && rep !in storeByResultRep) {
                storeByResultRep[rep] = st
            }
        }
        val buildingArrayReps = HashSet<Int>()

        fun arrayValueFor(sort: SmtSort.Array, rep: Int): SmtValue.Array {
            arrayRepValues[sort to rep]?.let { return it }
            val result = if (rep in buildingArrayReps) {
                SmtValue.Array(sort, defaultValueFor(sort.element), emptyList())
            } else {
                buildingArrayReps.add(rep)
                try {
                    val store = storeByResultRep[rep]
                    val baseArray = if (store != null) {
                        val baseRep = termModel.representative(store.base)
                        if (baseRep >= 0 && baseRep !in buildingArrayReps) {
                            arrayValueFor(sort, baseRep)
                        } else {
                            SmtValue.Array(sort, defaultValueFor(sort.element), emptyList())
                        }
                    } else {
                        SmtValue.Array(sort, defaultValueFor(sort.element), emptyList())
                    }
                    val entries = ArrayList<Pair<SmtValue, SmtValue>>(baseArray.entries)
                    for (sel in selectsByArrayRep[rep].orEmpty()) {
                        val idxVal = valueOfTerm(sel.index, sort.index)
                        val elemVal = valueOfTerm(sel.result, sort.element)
                        entries.add(idxVal to elemVal)
                    }
                    if (store != null) {
                        val idxVal = valueOfTerm(store.index, sort.index)
                        val elemVal = valueOfTerm(store.value, sort.element)
                        entries.add(idxVal to elemVal)
                    }
                    SmtValue.Array(sort, baseArray.default, entries)
                } finally {
                    buildingArrayReps.remove(rep)
                }
            }
            arrayRepValues[sort to rep] = result
            return result
        }

        convertTermValue = { rootValue: SmtTermValue, rootSort: SmtSort ->
            val work = ArrayDeque<ConvertWork>()
            val results = ArrayDeque<SmtValue>()
            work.addLast(ConvertWork.Visit(rootValue, rootSort))
            while (work.isNotEmpty()) {
                when (val item = work.removeLast()) {
                    is ConvertWork.Build -> {
                        val args = ArrayList<SmtValue>(item.arity)
                        repeat(item.arity) { args.add(results.removeLast()) }
                        args.reverse()
                        results.addLast(SmtValue.Application(item.constructor, args))
                    }

                    is ConvertWork.Visit -> {
                        val tv = item.value
                        val smtSort = item.sort
                        when (tv) {
                            is SmtTermValue.Bool -> results.addLast(SmtValue.Boolean(tv.value))
                            is SmtTermValue.Int -> results.addLast(SmtValue.Integer(tv.value.toString()))
                            is SmtTermValue.Real -> results.addLast(SmtValue.Real(formatExactReal(tv.value)))
                            is SmtTermValue.Uninterpreted ->
                                results.addLast(abstractValue(smtSort, tv.representative))
                            is SmtTermValue.Array ->
                                results.addLast(arrayValueFor(smtSort as SmtSort.Array, tv.representative))
                            is SmtTermValue.Datatype -> {
                                val instance = datatypes.instance(smtSort) ?: bail()
                                val ctorIndex = instance.constructors.indexOfFirst { it.name == tv.constructor }
                                if (ctorIndex < 0) bail()
                                val ctor = instance.constructors[ctorIndex]
                                val renderedCtor = datatypes.constructorName(instance, ctorIndex)
                                work.addLast(ConvertWork.Build(renderedCtor, ctor.fields.size))
                                for (f in ctor.fields.lastIndex downTo 0) {
                                    work.addLast(ConvertWork.Visit(tv.arguments[f], ctor.fields[f].sort))
                                }
                            }
                        }
                    }
                }
            }
            results.removeLast()
        }

        valueOfTerm = { term: SmtTerm, smtSort: SmtSort ->
            when (smtSort) {
                SmtSort.Bool -> SmtValue.Boolean(termModel.boolValue(term))
                SmtSort.Int -> SmtValue.Integer(termModel.intValue(term).toString())
                SmtSort.Real -> SmtValue.Real(formatExactReal(termModel.realValue(term)))
                is SmtSort.Uninterpreted -> {
                    if (term.sort is SmtTermSort.Datatype) {
                        convertTermValue(termModel.datatypeValue(term), smtSort)
                    } else {
                        abstractValue(smtSort, termModel.representative(term))
                    }
                }

                is SmtSort.Array -> arrayValueFor(smtSort, termModel.representative(term))
                is SmtSort.BitVector, is SmtSort.FloatingPoint, SmtSort.RoundingMode -> bail()
            }
        }

        val declarations = ArrayList<Pair<SmtSourceDeclaration, SmtValue>>()
        val captured = LinkedHashMap<String, SmtValue>()
        for (c in declaredConstants) {
            val value = valueOfTerm(c.term, c.declaration.result)
            declarations.add(c.declaration to value)
            captured[smtSessionSymbol(c.declaration.name)] = value
        }
        fun termModelKey(term: SmtTerm): Any = when (term.sort) {
            SmtTermSort.Bool -> termModel.boolValue(term)
            SmtTermSort.Int -> termModel.intValue(term)
            SmtTermSort.Real -> termModel.realValue(term)
            else -> termModel.representative(term)
        }

        for (f in declaredFunctions) {
            val apps = termModel.functionApplications(f.symbol)
            val entries = ArrayList<Pair<List<SmtValue>, SmtValue>>(apps.size)
            val seenTuples = HashSet<List<Any>>()
            for ((argTerms, resTerm) in apps) {
                val argKey = argTerms.map(::termModelKey)
                if (seenTuples.add(argKey)) {
                    val argVals = argTerms.indices.map { i -> valueOfTerm(argTerms[i], f.declaration.parameters[i]) }
                    entries.add(argVals to valueOfTerm(resTerm, f.declaration.result))
                }
            }
            val defaultVal = entries.lastOrNull()?.second ?: defaultValueFor(f.declaration.result)
            val fnVal = SmtValue.Function(f.declaration.parameters, entries, defaultVal)
            declarations.add(f.declaration to fnVal)
            captured[smtSessionSymbol(f.declaration.name)] = fnVal
        }
        // Populate observed wrong-constructor selector tables so SmtFixedModel evaluates them consistently.
        val selectorGroups = LinkedHashMap<String, Pair<SmtSort, ArrayList<Pair<List<SmtValue>, SmtValue>>>>()
        val selectorSeen = HashMap<String, IntHashSet>()
        for (sel in termModel.datatypeSelectors) {
            if (!isActiveDatatypeSort(sel.datatypeSort) || !isActiveDatatypeSort(sel.result.sort)) continue
            val argSmtSort = termSortToSmtSort[sel.datatypeSort] ?: continue
            val resSmtSort = toSmtSort(sel.result.sort)
            val key = smtSelectorInterpretationKey(sel.selectorName, argSmtSort, resSmtSort)
            val argRep = termModel.representative(sel.argument)
            val seen = selectorSeen.getOrPut(key) { IntHashSet() }
            if (seen.add(argRep)) {
                val argVal = valueOfTerm(sel.argument, argSmtSort)
                val resVal = valueOfTerm(sel.result, resSmtSort)
                selectorGroups.getOrPut(key) { argSmtSort to ArrayList() }.second.add(listOf(argVal) to resVal)
            }
        }
        for ((key, pair) in selectorGroups) {
            val (argSort, entries) = pair
            if (entries.isEmpty()) continue
            captured[key] = SmtValue.Function(listOf(argSort), entries, entries.last().second)
        }

        val datatypesSnapshot = datatypes.snapshot(cancellation)
        val retained = object : SmtModelValues, SmtSortCardinalities {
            override val cancellation: ExecutionControl = this@SmtLibIncrementalBackend.cancellation
            override fun checkpoint(units: Long) {
                cancellation.charge(units)
                if (cancellation()) throw CancellationException("SMT model evaluation interrupted")
            }

            override fun value(name: String): SmtValue {
                checkpoint()
                return captured[smtSessionSymbol(name)] ?: error("missing retained SMT value '$name'")
            }

            override fun boolean(name: String): Boolean = (value(name) as SmtValue.Boolean).value
            override fun integer(name: String): String = (value(name) as SmtValue.Integer).value
            override fun real(name: String): String = (value(name) as SmtValue.Real).term
            override fun exactReal(value: SmtValue.Real): ExactRealValue? = smtRationalValue(value.term, cancellation)
            override fun cardinality(sort: SmtSort, cap: Int): Int? {
                datatypesSnapshot.cardinality(sort, cap, cancellation)?.let { return it }
                return if (sort is SmtSort.Uninterpreted &&
                    freeSorts[smtSessionSymbol(sort.name)] == sort.arguments.size
                ) {
                    cap
                } else {
                    null
                }
            }
        }
        val normalized = normalizeSmtSourceCommands(sourceCommands, SmtLibScope(cancellation), cancellation)
        return SmtFixedModel(normalized, SmtSourceModel(declarations), retained, cancellation)
    }

    private fun formatExactReal(value: BigFraction): String {
        val negative = value.num < BIG_ZERO
        val absNum = if (negative) -value.num else value.num
        val body = if (value.den == BIG_ONE) "$absNum.0" else "(/ $absNum.0 ${value.den}.0)"
        return if (negative) "(- $body)" else body
    }

    private fun minimalDatatypeValue(
        root: SmtDatatypeInstance,
        defaultFor: (SmtSort) -> SmtValue,
    ): SmtValue.Application {
        val resolved = LinkedHashMap<SmtSort.Uninterpreted, SmtValue.Application>()
        val groupNames = datatypes.group(root.sort)
        val pending = LinkedHashMap<SmtSort.Uninterpreted, SmtDatatypeInstance>()
        val queue = ArrayDeque<SmtDatatypeInstance>()
        pending[root.sort] = root
        queue.addLast(root)
        while (queue.isNotEmpty()) {
            val inst = queue.removeFirst()
            for (ctor in inst.constructors) {
                for (field in ctor.fields) {
                    val named = field.sort as? SmtSort.Uninterpreted ?: continue
                    if (smtSessionSymbol(named.name) in groupNames && named !in pending) {
                        val dep = datatypes.instance(named) ?: continue
                        pending[named] = dep
                        queue.addLast(dep)
                    }
                }
            }
        }
        var progress = true
        while (progress && root.sort !in resolved) {
            progress = false
            for ((sort, inst) in pending) {
                if (sort in resolved) continue
                for (c in inst.constructors.indices) {
                    val ctor = inst.constructors[c]
                    val args = ArrayList<SmtValue>(ctor.fields.size)
                    var ok = true
                    for (field in ctor.fields) {
                        val named = field.sort as? SmtSort.Uninterpreted
                        if (named != null && named in pending) {
                            val v = resolved[named]
                            if (v == null) {
                                ok = false
                                break
                            }
                            args.add(v)
                        } else {
                            args.add(defaultFor(field.sort))
                        }
                    }
                    if (ok) {
                        resolved[sort] = SmtValue.Application(datatypes.constructorName(inst, c), args)
                        progress = true
                        break
                    }
                }
            }
        }
        return resolved[root.sort] ?: bail()
    }

    private fun sortDepth(sort: SmtSort): Int {
        var maxDepth = 0
        val stack = ArrayDeque<Pair<SmtSort, Int>>()
        stack.addLast(sort to 1)
        while (stack.isNotEmpty()) {
            val (cur, depth) = stack.removeLast()
            if (depth > maxDepth) maxDepth = depth
            when (cur) {
                is SmtSort.Array -> {
                    stack.addLast(cur.index to depth + 1)
                    stack.addLast(cur.element to depth + 1)
                }

                is SmtSort.Uninterpreted -> {
                    for (arg in cur.arguments) stack.addLast(arg to depth + 1)
                }

                else -> Unit
            }
        }
        return maxDepth
    }

    private fun isActiveDatatypeSort(sort: SmtTermSort): Boolean = when (sort) {
        SmtTermSort.Bool, SmtTermSort.Int, SmtTermSort.Real -> true
        is SmtTermSort.Uninterpreted -> sort.arguments.all(::isActiveDatatypeSort)
        is SmtTermSort.Array -> isActiveDatatypeSort(sort.index) && isActiveDatatypeSort(sort.element)
        is SmtTermSort.Datatype -> {
            val smtSort = termSortToSmtSort[sort] ?: return false
            val key = smtSessionSymbol(smtSort.name)
            val activeEpoch = findDatatypeEpoch(key) ?: return false
            sort.name == "$key#$activeEpoch" &&
                datatypes.instance(smtSort) != null &&
                sort.arguments.all(::isActiveDatatypeSort)
        }
    }

    private fun findDatatypeEpoch(key: String): Int? {
        for (i in frames.lastIndex downTo 0) frames[i].datatypeEpochs[key]?.let { return it }
        return null
    }

    private fun findFreeSort(key: String): Pair<String, Int>? {
        for (i in frames.lastIndex downTo 0) frames[i].freeSorts[key]?.let { return it }
        return null
    }

    private fun findSortAlias(key: String): SortAlias? {
        for (i in frames.lastIndex downTo 0) frames[i].sortAliases[key]?.let { return it }
        return null
    }

    private fun findConstant(key: String): DeclaredConstant? {
        for (i in frames.lastIndex downTo 0) frames[i].constants[key]?.let { return it }
        return null
    }

    private fun findFunction(key: String): DeclaredFunction? {
        for (i in frames.lastIndex downTo 0) frames[i].functions[key]?.let { return it }
        return null
    }

    private fun findDefinition(key: String): FunDefinition? {
        for (i in frames.lastIndex downTo 0) frames[i].definitions[key]?.let { return it }
        return null
    }

    private fun isNumeral(text: String): Boolean =
        text.isNotEmpty() && text.all { it in '0'..'9' } && (text.length == 1 || text[0] != '0')

    private fun isDecimal(text: String): Boolean {
        val dot = text.indexOf('.')
        if (dot <= 0 || dot >= text.lastIndex) return false
        return isNumeral(text.substring(0, dot)) && text.substring(dot + 1).all { it in '0'..'9' }
    }

    private fun parseDecimalFraction(text: String): BigFraction {
        val dot = text.indexOf('.')
        val intPart = text.substring(0, dot)
        val fracPart = text.substring(dot + 1)
        val num = parseBigInt(intPart + fracPart)
        var den = BIG_ONE
        val ten = bigIntOf(10L)
        repeat(fracPart.length) { den *= ten }
        return BigFraction.of(num, den)
    }

    private fun bail(): Nothing = throw Bailout()

    private companion object {
        val SUPPORTED_LOGICS = setOf(
            "ALL",
            "QF_UF",
            "QF_DT",
            "QF_UFDT",
            "QF_LRA",
            "QF_LIA",
            "QF_LIRA",
            "QF_IDL",
            "QF_RDL",
            "QF_DTLIA",
            "QF_DTLRA",
            "QF_DTLIRA",
            "QF_DTIDL",
            "QF_DTRDL",
            "QF_UFDTLIA",
            "QF_UFDTLRA",
            "QF_UFDTLIRA",
            "QF_UFDTIDL",
            "QF_UFDTRDL",
            "QF_AX",
            "QF_ADT",
            "QF_AUFDT",
            "QF_ALIA",
            "QF_ALRA",
            "QF_ALIRA",
            "QF_AUFLIA",
            "QF_AUFLRA",
            "QF_AUFLIRA",
            "QF_AUFDTLIA",
            "QF_AUFDTLRA",
            "QF_AUFDTLIRA",
            "QF_UFLIA",
            "QF_UFLRA",
            "QF_UFLIRA",
            "QF_UFIDL",
            "QF_UFRDL",
        )
    }
}
