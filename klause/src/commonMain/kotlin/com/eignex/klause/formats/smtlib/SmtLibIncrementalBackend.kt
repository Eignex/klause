package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.theory.smt.SmtArraySelectEntry
import com.eignex.klause.theory.smt.SmtArrayStoreEntry
import com.eignex.klause.theory.smt.SmtDatatypeConstructor
import com.eignex.klause.theory.smt.SmtDatatypeDeclaration
import com.eignex.klause.theory.smt.SmtDatatypeField
import com.eignex.klause.theory.smt.SmtFunctionSymbol
import com.eignex.klause.theory.smt.SmtIncrementalQueryControls
import com.eignex.klause.theory.smt.SmtProbeLimits
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermCheckResult
import com.eignex.klause.theory.smt.SmtTermModel
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.theory.smt.SmtTermValue
import com.eignex.klause.theory.smt.SmtTuning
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
 * fragments (EUF, exact linear and nonlinear integer/real arithmetic, fixed-width bitvectors,
 * extensional arrays, and algebraic datatypes).
 *
 * Any command or term outside the live ground fragment disables the incremental backend for the
 * enclosing scope so [SmtLibSession] transparently falls back to its snapshot solver.
 */
internal class SmtLibIncrementalBackend(
    private val cancellation: ExecutionControl,
) : AutoCloseable {
    private val termSession = SmtTermSession(cancellation)
    private var activeQueryStop: ExecutionControl = ExecutionControl.Never
    private val bitVectors = SmtIncrementalBitVectors(
        termSession = termSession,
        poll = { pollLowering(activeQueryStop) },
        bail = ::bail,
    )
    private val arithmetic = SmtIncrementalArithmetic(
        termSession = termSession,
        poll = { pollLowering(activeQueryStop) },
        bail = ::bail,
    )
    private var datatypes = SmtDatatypes(cancellation)
    private var nextDatatypeEpoch = 0
    private val termSortToSmtSort = HashMap<SmtTermSort.Datatype, SmtSort.Uninterpreted>()
    private val frames = arrayListOf(Frame())
    private var declaredLogic: String? = null
    private var logicalDepth = 0
    private var disabledAtDepth = Int.MAX_VALUE

    private class Bailout : RuntimeException()

    private class QueryInterrupted : RuntimeException()

    private sealed interface LowerWork {
        class Eval(val expr: SExpr, val expectedSort: SmtTermSort?) : LowerWork
        class Coerce(val expectedSort: SmtTermSort?) : LowerWork
        class CacheNullary(val definition: FunDefinition) : LowerWork
        class CacheApplication(val definition: FunDefinition, val args: List<SmtTerm>) : LowerWork
        class RestoreScope(val saved: HashMap<String, ArrayDeque<SmtTerm>>) : LowerWork
        class EnterLetBody(
            val names: List<String>,
            val body: SExpr,
            val expectedSort: SmtTermSort?,
        ) : LowerWork
        class PopLocals(val names: List<String>) : LowerWork
        class EnterDefBody(
            val definition: FunDefinition,
            val resultSort: SmtTermSort,
            val expectedSort: SmtTermSort?,
        ) : LowerWork
        class FinishTester(val ctorName: String) : LowerWork
        class ResolveMatch(val casesExpr: SExpr, val expectedSort: SmtTermSort?) : LowerWork
        class PushMatchLocals(val scrutinee: SmtTerm, val case: SmtDatatypeCase) : LowerWork
        class FinishMatch(
            val scrutinee: SmtTerm,
            val cases: List<SmtDatatypeCase>,
            val expectedSort: SmtTermSort?,
        ) : LowerWork
        class FinishApply(
            val symbol: SmtFunctionSymbol,
            val arity: Int,
            val expectedSort: SmtTermSort?,
        ) : LowerWork
        class FinishDatatypeOp(
            val head: String,
            val arity: Int,
            val expectedSort: SmtTermSort?,
        ) : LowerWork
        data object FinishNot : LowerWork
        class FinishAnd(val arity: Int) : LowerWork
        class FinishOr(val arity: Int) : LowerWork
        class FinishXor(val arity: Int) : LowerWork
        class FinishImplies(val arity: Int) : LowerWork
        data object FinishIte : LowerWork
        class FinishEq(val arity: Int) : LowerWork
        class FinishDistinct(val arity: Int) : LowerWork
        class FinishAdd(val arity: Int, val expectedSort: SmtTermSort?) : LowerWork
        class FinishNeg(val expectedSort: SmtTermSort?) : LowerWork
        class FinishSub(val arity: Int, val expectedSort: SmtTermSort?) : LowerWork
        class FinishMul(val arity: Int, val expectedSort: SmtTermSort?) : LowerWork
        class FinishDiv(val arity: Int) : LowerWork
        class FinishIntDiv(val arity: Int, val expectedSort: SmtTermSort?) : LowerWork
        class FinishIntMod(val expectedSort: SmtTermSort?) : LowerWork
        class FinishAbs(val expectedSort: SmtTermSort?) : LowerWork
        class FinishToInt(val expectedSort: SmtTermSort?) : LowerWork
        data object FinishIsInt : LowerWork
        class FinishDivisible(val divisorText: String) : LowerWork
        class FinishPower(val operator: String, val expectedSort: SmtTermSort?) : LowerWork
        data object FinishToReal : LowerWork
        class FinishCompare(val head: String, val arity: Int) : LowerWork
        class EvalSelectIndex(val indexExpr: SExpr) : LowerWork
        class FinishSelect(val expectedSort: SmtTermSort?) : LowerWork
        class EvalStoreArgs(val indexExpr: SExpr, val valueExpr: SExpr) : LowerWork
        data object FinishStore : LowerWork
        class FinishBvOp(
            val operator: String,
            val arity: Int,
            val expectedSort: SmtTermSort?,
        ) : LowerWork
        class FinishIndexedBvOp(
            val operator: String,
            val rawIndices: List<String>,
            val arity: Int,
            val expectedSort: SmtTermSort?,
        ) : LowerWork
    }

    private sealed interface RootAssertWork {
        class Visit(val expr: SExpr, val negated: Boolean = false) : RootAssertWork
        class PopLocals(val names: List<String>) : RootAssertWork
    }

    private sealed interface ConvertWork {
        class Visit(val value: SmtTermValue, val sort: SmtSort) : ConvertWork
        class Build(val constructor: String, val arity: Int) : ConvertWork
    }

    private data class SortAlias(val params: List<String>, val body: SExpr)

    private class FunDefinition(
        val params: List<String>,
        val paramSorts: List<SmtSort>,
        val resultSort: SmtSort,
        val body: SExpr,
        var cachedNullary: SmtTerm? = null,
        var cachedApplications: HashMap<List<SmtTerm>, SmtTerm>? = null,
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

    internal fun isActive(): Boolean = logicalDepth < disabledAtDepth

    private fun disableCurrentScope() {
        if (logicalDepth < disabledAtDepth) {
            disabledAtDepth = logicalDepth
            if (disabledAtDepth == 0) releaseRootState()
        }
    }

    // Once disabled at depth 0, no pop can re-enable incremental mode before reset, so release clauses now.
    private fun releaseRootState() {
        termSession.reset()
        bitVectors.reset()
        arithmetic.reset()
    }

    fun onSetLogic(logicName: String) {
        val symbol = smtSessionSymbol(logicName)
        declaredLogic = symbol
        if (!isActive()) return
        if (symbol !in SUPPORTED_LOGICS) {
            disableCurrentScope()
        }
    }

    fun onPush(count: Int) {
        if (count <= 0) return
        if (isActive()) {
            termSession.push(count)
            arithmetic.onPush(count)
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
                    releaseRootState()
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
        arithmetic.onPop(1)
        if (popped.datatypeNames.isNotEmpty()) {
            datatypes.removeDeclared(popped.datatypeNames)
        }
    }

    fun onResetAssertions(globalDeclarations: Boolean) {
        if (globalDeclarations) {
            logicalDepth = 0
            disabledAtDepth = 0
            releaseRootState()
        } else {
            onReset()
        }
    }

    fun onReset() {
        termSession.reset()
        bitVectors.reset()
        arithmetic.reset()
        datatypes = SmtDatatypes(cancellation)
        termSortToSmtSort.clear()
        frames.clear()
        frames.add(Frame())
        declaredLogic = null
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
                    targetFrame.definitions[key] = funDefinition(command)
                }

                "assert" -> {
                    if (assertionName == null && logicalDepth == 0) {
                        assertRootExpr(command.items[1])
                    } else {
                        val lowered = lowerExpr(command.items[1], expectedSort = SmtTermSort.Bool)
                        if (lowered.sort != SmtTermSort.Bool) bail()
                        termSession.assertFormula(lowered, name = assertionName)
                    }
                }

                else -> bail()
            }
        } catch (_: Bailout) {
            disableCurrentScope()
        }
    }

    private fun funDefinition(command: SExpr.SList): FunDefinition {
        val params = (command.items[2] as SExpr.SList).items.map { it as SExpr.SList }
        val names = params.map { smtSessionSymbol((it.items[0] as SExpr.Atom).text) }
        val sorts = params.map { resolveSmtSort(it.items[1], emptyMap()) }
        val result = resolveSmtSort(command.items[3], emptyMap())
        sorts.forEach(::toTermSort)
        toTermSort(result)
        return FunDefinition(names, sorts, result, command.items[4])
    }

    fun checkSat(
        assumptions: List<SExpr>,
        extraDefinitions: List<SExpr.SList>,
        globalDefinitions: Boolean,
        modelCommands: () -> List<SExpr.SList>,
        reproducibleResourceLimit: Long,
        minimizeCore: Boolean,
        controls: SmtIncrementalQueryControls,
    ): IncrementalCheckOutcome? {
        if (!isActive()) return null
        val targetFrame = if (globalDefinitions) frames.first() else frames.last()
        val addedDefKeys = ArrayList<Pair<String, FunDefinition?>>()
        fun rollbackExtraDefinitions() {
            for ((key, previous) in addedDefKeys.asReversed()) {
                if (previous == null) targetFrame.definitions.remove(key) else targetFrame.definitions[key] = previous
            }
        }
        val previousQueryStop = activeQueryStop
        activeQueryStop = controls.cancellation
        val assumptionTerms = try {
            for (def in extraDefinitions) {
                pollLowering(controls.cancellation)
                val head = (def.items.firstOrNull() as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: bail()
                if (head != "define-fun") bail()
                val key = smtSessionSymbol((def.items[1] as SExpr.Atom).text)
                val previous = targetFrame.definitions.put(key, funDefinition(def))
                addedDefKeys.add(key to previous)
            }
            assumptions.map { expr ->
                val term = lowerExpr(expr, expectedSort = SmtTermSort.Bool, queryStop = controls.cancellation)
                if (term.sort != SmtTermSort.Bool) bail()
                term
            }
        } catch (_: Bailout) {
            rollbackExtraDefinitions()
            return null
        } catch (_: QueryInterrupted) {
            rollbackExtraDefinitions()
            return IncrementalCheckOutcome(
                result = SmtSessionResult(
                    "unknown",
                    reasonUnknown = "interrupted",
                    statistics = buildCheckStatistics(),
                ),
                unsatCoreNames = null,
                unsatAssumptionIndices = null,
            )
        } catch (error: CancellationException) {
            rollbackExtraDefinitions()
            throw error
        } finally {
            activeQueryStop = previousQueryStop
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
        val allowNonlinearProbeFallback = reproducibleResourceLimit == 0L &&
            controls.workLimit == 0L &&
            (declaredLogic in NONLINEAR_FALLBACK_LOGICS || termSession.hasNonlinearProducts())
        val effectiveControls = SmtIncrementalQueryControls(
            cancellation = controls.cancellation,
            nodeBudget = controls.nodeBudget,
            maxDecisions = maxDecisions,
            workLimit = workLimit,
        )
        val probe = if (allowNonlinearProbeFallback) NONLINEAR_PROBE_LIMITS else SmtProbeLimits.None
        val verdict = termSession.checkSatWithProbe(
            assumptions = assumptionTerms,
            controls = effectiveControls,
            minimizeCore = minimizeCore,
            probe = probe,
        )
        if (verdict is SmtTermCheckResult.Unknown && allowNonlinearProbeFallback &&
            termSession.lastCheckProbeExhausted
        ) {
            rollbackExtraDefinitions()
            return null
        }
        val stats = buildCheckStatistics()
        return when (verdict) {
            is SmtTermCheckResult.Satisfiable -> {
                val model = lazySessionModel(verdict.model, modelCommands)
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

    private fun buildCheckStatistics(): List<Pair<String, String>> = listOf(
        "solvePipeline" to "smt-incremental",
        "reportedBackend" to "smt-term-session",
        "nodes" to termSession.lastCheckDecisions.toString(),
        "failures" to termSession.lastCheckConflicts.toString(),
        "restarts" to termSession.lastCheckRestarts.toString(),
        "learned" to termSession.lastCheckLearned.toString(),
        "learned-clauses" to termSession.learnedClauseCount.toString(),
    )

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
            if (head == "_") {
                if (expr.items.size != 3) bail()
                val sortName = (expr.items[1] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: bail()
                if (sortName != "BitVec") bail()
                val widthText = (expr.items[2] as? SExpr.Atom)?.text ?: bail()
                return SmtSort.BitVector(bitVectors.parseSortWidth(widthText))
            }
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
            is SmtSort.BitVector -> SmtTermSort.BitVector(sort.width)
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
        is SmtTermSort.BitVector -> SmtSort.BitVector(termSort.width)
        is SmtTermSort.Array -> SmtSort.Array(toSmtSort(termSort.index), toSmtSort(termSort.element))
        is SmtTermSort.Datatype -> termSortToSmtSort[termSort] ?: bail()
        is SmtTermSort.Uninterpreted -> SmtSort.Uninterpreted(
            findFreeSort(termSort.name)?.first ?: termSort.name,
            termSort.arguments.map(::toSmtSort),
        )
    }

    private fun pollLowering(queryStop: ExecutionControl) {
        cancellation.charge(1L)
        if (cancellation()) throw CancellationException("SMT session interrupted")
        if (queryStop !== ExecutionControl.Never) {
            queryStop.charge(1L)
            if (queryStop()) throw QueryInterrupted()
        }
    }

    // Unpacks top-level root Boolean structure (conjunctions, clauses, implications, equivalences,
    // distinctness, and linear/bitvector comparisons) directly into root clauses and theory facts
    // without allocating unnecessary Tseitin gates.
    private fun assertRootExpr(root: SExpr) {
        val locals = HashMap<String, ArrayDeque<SmtTerm>>()
        val work = ArrayDeque<RootAssertWork>()
        work.addLast(RootAssertWork.Visit(root, negated = false))
        while (work.isNotEmpty()) {
            pollLowering(ExecutionControl.Never)
            when (val step = work.removeLast()) {
                is RootAssertWork.PopLocals -> {
                    for (i in step.names.indices.reversed()) {
                        val stack = locals[step.names[i]] ?: continue
                        stack.removeLast()
                        if (stack.isEmpty()) locals.remove(step.names[i])
                    }
                }

                is RootAssertWork.Visit -> {
                    val expr = step.expr
                    val negated = step.negated
                    val list = expr as? SExpr.SList
                    val rawHead = (list?.items?.firstOrNull() as? SExpr.Atom)?.text
                    val unshadowed = rawHead != null &&
                        findDefinition(rawHead) == null &&
                        findFunction(rawHead) == null
                    when {
                        rawHead == "!" && list.items.size >= 2 -> {
                            work.addLast(RootAssertWork.Visit(list.items[1], negated))
                        }

                        rawHead == "let" && list.items.size == 3 -> {
                            val bindings = (list.items[1] as? SExpr.SList)?.items ?: bail()
                            val names = ArrayList<String>(bindings.size)
                            val values = ArrayList<SmtTerm>(bindings.size)
                            for (binding in bindings) {
                                pollLowering(ExecutionControl.Never)
                                val pair = binding as? SExpr.SList ?: bail()
                                if (pair.items.size != 2) bail()
                                names.add(smtSessionSymbol((pair.items[0] as? SExpr.Atom)?.text ?: bail()))
                                values.add(lowerExpr(pair.items[1], initialLocals = locals))
                            }
                            work.addLast(RootAssertWork.PopLocals(names))
                            for (i in names.indices) {
                                locals.getOrPut(names[i]) { ArrayDeque() }.addLast(values[i])
                            }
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
                            val cond = lowerExpr(list.items[1], expectedSort = SmtTermSort.Bool, initialLocals = locals)
                            val thenTerm = lowerExpr(
                                list.items[2],
                                expectedSort = SmtTermSort.Bool,
                                initialLocals = locals,
                            )
                            val elseTerm = lowerExpr(
                                list.items[3],
                                expectedSort = SmtTermSort.Bool,
                                initialLocals = locals,
                            )
                            if (cond.sort != SmtTermSort.Bool || thenTerm.sort != SmtTermSort.Bool ||
                                elseTerm.sort != SmtTermSort.Bool
                            ) {
                                bail()
                            }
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

                        unshadowed && rawHead == "=" && list.items.size == 3 -> {
                            val left = lowerExpr(list.items[1], initialLocals = locals)
                            val right = lowerExpr(list.items[2], initialLocals = locals)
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
                            } else {
                                val (cl, cr) = alignArithmeticPair(left, right)
                                if ((cl.sort == SmtTermSort.Int || cl.sort == SmtTermSort.Real) &&
                                    !termSession.bothHaveCcNodes(cl, cr)
                                ) {
                                    termSession.assertPermanentLinearRelation(
                                        cl,
                                        if (negated) LinearOp.NE else LinearOp.EQ,
                                        cr,
                                    )
                                } else {
                                    val eqTerm = termSession.eq(cl, cr)
                                    termSession.assertFormula(if (negated) termSession.not(eqTerm) else eqTerm)
                                }
                                if (!negated) arithmetic.recordRootEquality(cl, cr)
                            }
                        }

                        unshadowed && (rawHead == "<" || rawHead == "<=" || rawHead == ">" || rawHead == ">=") &&
                            list.items.size == 3 -> {
                            val effectiveOp = if (!negated) {
                                rawHead
                            } else {
                                when (rawHead) {
                                    "<" -> ">="
                                    "<=" -> ">"
                                    ">" -> "<="
                                    else -> "<"
                                }
                            }
                            assertRootLinearComparison(
                                effectiveOp,
                                lowerExpr(list.items[1], initialLocals = locals),
                                lowerExpr(list.items[2], initialLocals = locals),
                            )
                        }

                        else -> {
                            val lowered = lowerExpr(
                                expr,
                                expectedSort = SmtTermSort.Bool,
                                initialLocals = locals,
                            )
                            if (lowered.sort != SmtTermSort.Bool) bail()
                            termSession.assertFormula(if (negated) termSession.not(lowered) else lowered)
                        }
                    }
                }
            }
        }
    }

    private fun assertRootDisjunction(
        root: SExpr,
        rootNegated: Boolean,
        locals: HashMap<String, ArrayDeque<SmtTerm>>,
    ) {
        val disjuncts = ArrayList<SmtTerm>()
        val stack = ArrayDeque<Pair<SExpr, Boolean>>()
        stack.addLast(root to rootNegated)
        while (stack.isNotEmpty()) {
            pollLowering(ExecutionControl.Never)
            val (expr, negated) = stack.removeLast()
            val list = expr as? SExpr.SList
            val rawHead = (list?.items?.firstOrNull() as? SExpr.Atom)?.text
            val unshadowed = rawHead != null &&
                findDefinition(rawHead) == null &&
                findFunction(rawHead) == null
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
                else -> {
                    val lowered = lowerExpr(expr, expectedSort = SmtTermSort.Bool, initialLocals = locals)
                    if (lowered.sort != SmtTermSort.Bool) bail()
                    disjuncts.add(if (negated) termSession.not(lowered) else lowered)
                }
            }
        }
        termSession.assertRootClause(disjuncts)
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

    private fun lowerExpr(
        root: SExpr,
        expectedSort: SmtTermSort? = null,
        queryStop: ExecutionControl = ExecutionControl.Never,
        initialLocals: HashMap<String, ArrayDeque<SmtTerm>>? = null,
    ): SmtTerm {
        var currentLocals = initialLocals ?: HashMap()
        val work = ArrayDeque<LowerWork>()
        val results = ArrayDeque<SmtTerm>()
        work.addLast(LowerWork.Eval(root, expectedSort))

        fun pushLocal(name: String, value: SmtTerm) {
            currentLocals.getOrPut(name) { ArrayDeque() }.addLast(value)
        }

        fun popLocal(name: String) {
            val stack = currentLocals[name] ?: return
            stack.removeLast()
            if (stack.isEmpty()) currentLocals.remove(name)
        }

        fun popArgs(arity: Int): List<SmtTerm> {
            val args = ArrayList<SmtTerm>(arity)
            repeat(arity) { args.add(results.removeLast()) }
            args.reverse()
            return args
        }

        fun dispatchNullaryDef(def: FunDefinition, targetSort: SmtTermSort?) {
            val cached = def.cachedNullary
            if (cached != null) {
                results.addLast(coerceIfNeeded(cached, targetSort))
                return
            }
            val resultTermSort = toTermSort(def.resultSort)
            if (targetSort != null) work.addLast(LowerWork.Coerce(targetSort))
            work.addLast(LowerWork.CacheNullary(def))
            work.addLast(LowerWork.RestoreScope(currentLocals))
            currentLocals = HashMap()
            work.addLast(LowerWork.Eval(def.body, resultTermSort))
        }

        fun dispatchCall(head: String, rawArgs: List<SExpr>, targetSort: SmtTermSort?) {
            findDefinition(head)?.let { def ->
                if (def.params.size != rawArgs.size) bail()
                if (def.params.isEmpty()) {
                    dispatchNullaryDef(def, targetSort)
                    return
                }
                val paramTermSorts = def.paramSorts.map(::toTermSort)
                val resultTermSort = toTermSort(def.resultSort)
                work.addLast(LowerWork.EnterDefBody(def, resultTermSort, targetSort))
                for (i in rawArgs.indices.reversed()) {
                    work.addLast(LowerWork.Eval(rawArgs[i], paramTermSorts[i]))
                }
                return
            }
            findFunction(head)?.let { declFun ->
                val expectedParamSorts = declFun.symbol.parameterSorts
                if (expectedParamSorts.size != rawArgs.size) bail()
                work.addLast(LowerWork.FinishApply(declFun.symbol, rawArgs.size, targetSort))
                for (i in rawArgs.indices.reversed()) {
                    work.addLast(LowerWork.Eval(rawArgs[i], expectedParamSorts[i]))
                }
                return
            }
            if (datatypes.hasOperator(head)) {
                work.addLast(LowerWork.FinishDatatypeOp(head, rawArgs.size, targetSort))
                for (i in rawArgs.indices.reversed()) {
                    work.addLast(LowerWork.Eval(rawArgs[i], null))
                }
                return
            }
            when (head) {
                "not" -> {
                    if (rawArgs.size != 1) bail()
                    work.addLast(LowerWork.FinishNot)
                    work.addLast(LowerWork.Eval(rawArgs[0], SmtTermSort.Bool))
                }

                "and" -> {
                    work.addLast(LowerWork.FinishAnd(rawArgs.size))
                    for (i in rawArgs.indices.reversed()) work.addLast(LowerWork.Eval(rawArgs[i], SmtTermSort.Bool))
                }

                "or" -> {
                    work.addLast(LowerWork.FinishOr(rawArgs.size))
                    for (i in rawArgs.indices.reversed()) work.addLast(LowerWork.Eval(rawArgs[i], SmtTermSort.Bool))
                }

                "xor" -> {
                    if (rawArgs.size < 2) bail()
                    work.addLast(LowerWork.FinishXor(rawArgs.size))
                    for (i in rawArgs.indices.reversed()) work.addLast(LowerWork.Eval(rawArgs[i], SmtTermSort.Bool))
                }

                "=>" -> {
                    if (rawArgs.size < 2) bail()
                    work.addLast(LowerWork.FinishImplies(rawArgs.size))
                    for (i in rawArgs.indices.reversed()) work.addLast(LowerWork.Eval(rawArgs[i], SmtTermSort.Bool))
                }

                "ite" -> {
                    if (rawArgs.size != 3) bail()
                    work.addLast(LowerWork.FinishIte)
                    work.addLast(LowerWork.Eval(rawArgs[2], targetSort))
                    work.addLast(LowerWork.Eval(rawArgs[1], targetSort))
                    work.addLast(LowerWork.Eval(rawArgs[0], SmtTermSort.Bool))
                }

                "=" -> {
                    if (rawArgs.size < 2) bail()
                    work.addLast(LowerWork.FinishEq(rawArgs.size))
                    for (i in rawArgs.indices.reversed()) work.addLast(LowerWork.Eval(rawArgs[i], null))
                }

                "distinct" -> {
                    work.addLast(LowerWork.FinishDistinct(rawArgs.size))
                    for (i in rawArgs.indices.reversed()) work.addLast(LowerWork.Eval(rawArgs[i], null))
                }

                "+" -> {
                    if (rawArgs.isEmpty()) bail()
                    work.addLast(LowerWork.FinishAdd(rawArgs.size, targetSort))
                    for (i in rawArgs.indices.reversed()) work.addLast(LowerWork.Eval(rawArgs[i], targetSort))
                }

                "-" -> {
                    if (rawArgs.isEmpty()) bail()
                    if (rawArgs.size == 1) {
                        work.addLast(LowerWork.FinishNeg(targetSort))
                        work.addLast(LowerWork.Eval(rawArgs[0], targetSort))
                    } else {
                        work.addLast(LowerWork.FinishSub(rawArgs.size, targetSort))
                        for (i in rawArgs.indices.reversed()) work.addLast(LowerWork.Eval(rawArgs[i], targetSort))
                    }
                }

                "*" -> {
                    if (rawArgs.size < 2) bail()
                    work.addLast(LowerWork.FinishMul(rawArgs.size, targetSort))
                    for (i in rawArgs.indices.reversed()) work.addLast(LowerWork.Eval(rawArgs[i], targetSort))
                }

                "/" -> {
                    if (rawArgs.size < 2) bail()
                    work.addLast(LowerWork.FinishDiv(rawArgs.size))
                    for (i in rawArgs.indices.reversed()) work.addLast(LowerWork.Eval(rawArgs[i], SmtTermSort.Real))
                }

                "div" -> {
                    if (rawArgs.size < 2) bail()
                    work.addLast(LowerWork.FinishIntDiv(rawArgs.size, targetSort))
                    for (i in rawArgs.indices.reversed()) work.addLast(LowerWork.Eval(rawArgs[i], SmtTermSort.Int))
                }

                "mod" -> {
                    if (rawArgs.size != 2) bail()
                    work.addLast(LowerWork.FinishIntMod(targetSort))
                    work.addLast(LowerWork.Eval(rawArgs[1], SmtTermSort.Int))
                    work.addLast(LowerWork.Eval(rawArgs[0], SmtTermSort.Int))
                }

                "abs" -> {
                    if (rawArgs.size != 1) bail()
                    work.addLast(LowerWork.FinishAbs(targetSort))
                    work.addLast(LowerWork.Eval(rawArgs[0], null))
                }

                "to_int" -> {
                    if (rawArgs.size != 1) bail()
                    work.addLast(LowerWork.FinishToInt(targetSort))
                    work.addLast(LowerWork.Eval(rawArgs[0], SmtTermSort.Real))
                }

                "is_int" -> {
                    if (rawArgs.size != 1) bail()
                    work.addLast(LowerWork.FinishIsInt)
                    work.addLast(LowerWork.Eval(rawArgs[0], SmtTermSort.Real))
                }

                "^", "**" -> {
                    if (rawArgs.size != 2) bail()
                    work.addLast(LowerWork.FinishPower(head, targetSort))
                    work.addLast(LowerWork.Eval(rawArgs[1], SmtTermSort.Int))
                    work.addLast(LowerWork.Eval(rawArgs[0], null))
                }

                "to_real" -> {
                    if (rawArgs.size != 1) bail()
                    work.addLast(LowerWork.FinishToReal)
                    work.addLast(LowerWork.Eval(rawArgs[0], SmtTermSort.Int))
                }

                "<", "<=", ">", ">=" -> {
                    if (rawArgs.size < 2) bail()
                    work.addLast(LowerWork.FinishCompare(head, rawArgs.size))
                    for (i in rawArgs.indices.reversed()) work.addLast(LowerWork.Eval(rawArgs[i], null))
                }

                "select" -> {
                    if (rawArgs.size != 2) bail()
                    work.addLast(LowerWork.FinishSelect(targetSort))
                    work.addLast(LowerWork.EvalSelectIndex(rawArgs[1]))
                    work.addLast(LowerWork.Eval(rawArgs[0], null))
                }

                "store" -> {
                    if (rawArgs.size != 3) bail()
                    work.addLast(LowerWork.FinishStore)
                    work.addLast(LowerWork.EvalStoreArgs(rawArgs[1], rawArgs[2]))
                    work.addLast(LowerWork.Eval(rawArgs[0], null))
                }

                "concat", in SMT_WORD_OPERATORS, in SMT_WORD_TO_INT_OPERATORS -> {
                    work.addLast(LowerWork.FinishBvOp(head, rawArgs.size, targetSort))
                    for (i in rawArgs.indices.reversed()) work.addLast(LowerWork.Eval(rawArgs[i], null))
                }

                else -> bail()
            }
        }

        while (work.isNotEmpty()) {
            pollLowering(queryStop)
            when (val step = work.removeLast()) {
                is LowerWork.Eval -> {
                    when (val expr = step.expr) {
                        is SExpr.Atom -> {
                            val raw = expr.text
                            val target = step.expectedSort
                            when {
                                raw == "true" -> results.addLast(termSession.boolConst(true))
                                raw == "false" -> results.addLast(termSession.boolConst(false))
                                raw.startsWith("#b") -> results.addLast(bitVectors.parseBinaryLiteral(raw))
                                raw.startsWith("#x") -> results.addLast(bitVectors.parseHexLiteral(raw))
                                isSmtNumeral(raw) -> {
                                    val intVal = parseBigInt(raw)
                                    val term = if (target == SmtTermSort.Real) {
                                        termSession.realConst(BigFraction.of(intVal, BIG_ONE))
                                    } else {
                                        termSession.intConst(intVal)
                                    }
                                    results.addLast(term)
                                }
                                isDecimal(raw) -> results.addLast(termSession.realConst(parseDecimalFraction(raw)))
                                else -> {
                                    val key = smtSessionSymbol(raw)
                                    val local = currentLocals[key]?.lastOrNull()
                                    if (local != null) {
                                        results.addLast(coerceIfNeeded(local, target))
                                    } else {
                                        val def = findDefinition(key)
                                        if (def != null) {
                                            if (def.params.isNotEmpty()) bail()
                                            dispatchNullaryDef(def, target)
                                        } else {
                                            val constant = findConstant(key)
                                            if (constant != null) {
                                                results.addLast(coerceIfNeeded(constant.term, target))
                                            } else if (datatypes.hasOperator(key)) {
                                                val expectedSmt = target?.let(::toSmtSort)
                                                val op = datatypes.resolve(key, emptyList(), expectedSmt)
                                                if (op == null || op.selector != null || op.tester) bail()
                                                val dtSort = toTermSort(op.instance.sort) as SmtTermSort.Datatype
                                                val term = termSession.construct(dtSort, op.constructor, emptyList())
                                                results.addLast(coerceIfNeeded(term, target))
                                            } else {
                                                bail()
                                            }
                                        }
                                    }
                                }
                            }
                        }

                        is SExpr.SList -> {
                            val items = expr.items
                            if (items.isEmpty()) bail()
                            val headExpr = items[0]
                            val target = step.expectedSort
                            if (headExpr is SExpr.SList) {
                                val headTag = (headExpr.items.firstOrNull() as? SExpr.Atom)?.text
                                if (headTag == "_" && headExpr.items.size == 3 &&
                                    (headExpr.items[1] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) == "is"
                                ) {
                                    val ctorName =
                                        (headExpr.items[2] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: bail()
                                    if (items.size != 2) bail()
                                    work.addLast(LowerWork.FinishTester(ctorName))
                                    work.addLast(LowerWork.Eval(items[1], null))
                                } else if (headTag == "_" && headExpr.items.size == 3 &&
                                    (headExpr.items[1] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) == "divisible"
                                ) {
                                    val divisorText = (headExpr.items[2] as? SExpr.Atom)?.text ?: bail()
                                    if (items.size != 2) bail()
                                    work.addLast(LowerWork.FinishDivisible(divisorText))
                                    work.addLast(LowerWork.Eval(items[1], SmtTermSort.Int))
                                } else if (headTag == "_" && headExpr.items.size >= 3) {
                                    val opName =
                                        (headExpr.items[1] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: bail()
                                    if (opName !in SmtIncrementalBitVectors.INDEXED_OPERATORS) bail()
                                    val rawIndices = headExpr.items.drop(2).map { (it as? SExpr.Atom)?.text ?: bail() }
                                    val argExpected = if (opName == "int_to_bv" || opName == "int2bv") {
                                        SmtTermSort.Int
                                    } else {
                                        null
                                    }
                                    val argCount = items.size - 1
                                    work.addLast(LowerWork.FinishIndexedBvOp(opName, rawIndices, argCount, target))
                                    for (i in items.lastIndex downTo 1) {
                                        work.addLast(LowerWork.Eval(items[i], argExpected))
                                    }
                                } else if (headTag == "as" && headExpr.items.size == 3) {
                                    val targetSort = toTermSort(resolveSmtSort(headExpr.items[2], emptyMap()))
                                    val inner = headExpr.items[1]
                                    if (inner is SExpr.SList &&
                                        (inner.items.firstOrNull() as? SExpr.Atom)?.text == "_" &&
                                        inner.items.size == 3 &&
                                        (inner.items[1] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) == "is"
                                    ) {
                                        if (targetSort != SmtTermSort.Bool || items.size != 2) bail()
                                        val ctorName =
                                            (inner.items[2] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: bail()
                                        work.addLast(LowerWork.FinishTester(ctorName))
                                        work.addLast(LowerWork.Eval(items[1], null))
                                    } else if (inner is SExpr.SList &&
                                        (inner.items.firstOrNull() as? SExpr.Atom)?.text == "_" &&
                                        inner.items.size == 3 &&
                                        (inner.items[1] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) == "divisible"
                                    ) {
                                        if (targetSort != SmtTermSort.Bool || items.size != 2) bail()
                                        val divisorText = (inner.items[2] as? SExpr.Atom)?.text ?: bail()
                                        work.addLast(LowerWork.FinishDivisible(divisorText))
                                        work.addLast(LowerWork.Eval(items[1], SmtTermSort.Int))
                                    } else if (inner is SExpr.SList &&
                                        (inner.items.firstOrNull() as? SExpr.Atom)?.text == "_" &&
                                        inner.items.size >= 3
                                    ) {
                                        val opName =
                                            (inner.items[1] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: bail()
                                        if (opName !in SmtIncrementalBitVectors.INDEXED_OPERATORS) bail()
                                        val rawIndices =
                                            inner.items.drop(2).map { (it as? SExpr.Atom)?.text ?: bail() }
                                        val argExpected = if (opName == "int_to_bv" || opName == "int2bv") {
                                            SmtTermSort.Int
                                        } else {
                                            null
                                        }
                                        val argCount = items.size - 1
                                        work.addLast(
                                            LowerWork.FinishIndexedBvOp(opName, rawIndices, argCount, targetSort),
                                        )
                                        for (i in items.lastIndex downTo 1) {
                                            work.addLast(LowerWork.Eval(items[i], argExpected))
                                        }
                                    } else {
                                        val innerName =
                                            (inner as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: bail()
                                        if (innerName == "const") bail()
                                        dispatchCall(innerName, items.subList(1, items.size), targetSort)
                                    }
                                } else {
                                    bail()
                                }
                            } else {
                                val rawHead = (headExpr as? SExpr.Atom)?.text ?: bail()
                                when {
                                    rawHead == "_" && items.size == 3 -> {
                                        val numeral = (items[1] as? SExpr.Atom)?.text?.let(::smtSessionSymbol) ?: bail()
                                        val widthText = (items[2] as? SExpr.Atom)?.text ?: bail()
                                        results.addLast(bitVectors.parseIndexedLiteral(numeral, widthText))
                                    }
                                    rawHead == "!" -> {
                                        if (items.size < 2) bail()
                                        work.addLast(LowerWork.Eval(items[1], target))
                                    }
                                    rawHead == "as" && items.size == 3 -> {
                                        val targetSort = toTermSort(resolveSmtSort(items[2], emptyMap()))
                                        work.addLast(LowerWork.Eval(items[1], targetSort))
                                    }
                                    rawHead == "match" && items.size == 3 -> {
                                        work.addLast(LowerWork.ResolveMatch(items[2], target))
                                        work.addLast(LowerWork.Eval(items[1], null))
                                    }
                                    rawHead == "let" && items.size == 3 -> {
                                        val bindings = (items[1] as? SExpr.SList)?.items ?: bail()
                                        val names = ArrayList<String>(bindings.size)
                                        val rhses = ArrayList<SExpr>(bindings.size)
                                        for (binding in bindings) {
                                            val pair = binding as? SExpr.SList ?: bail()
                                            if (pair.items.size != 2) bail()
                                            val name = smtSessionSymbol((pair.items[0] as? SExpr.Atom)?.text ?: bail())
                                            names.add(name)
                                            rhses.add(pair.items[1])
                                        }
                                        work.addLast(LowerWork.EnterLetBody(names, items[2], target))
                                        for (i in rhses.indices.reversed()) {
                                            work.addLast(LowerWork.Eval(rhses[i], null))
                                        }
                                    }
                                    else -> dispatchCall(
                                        smtSessionSymbol(rawHead),
                                        items.subList(1, items.size),
                                        target,
                                    )
                                }
                            }
                        }
                    }
                }

                is LowerWork.Coerce -> {
                    val value = results.removeLast()
                    results.addLast(coerceIfNeeded(value, step.expectedSort))
                }

                is LowerWork.CacheNullary -> {
                    step.definition.cachedNullary = results.last()
                }

                is LowerWork.CacheApplication -> {
                    val cache = step.definition.cachedApplications
                        ?: HashMap<List<SmtTerm>, SmtTerm>().also { step.definition.cachedApplications = it }
                    cache[step.args] = results.last()
                }

                is LowerWork.RestoreScope -> {
                    currentLocals = step.saved
                }

                is LowerWork.EnterLetBody -> {
                    val values = popArgs(step.names.size)
                    work.addLast(LowerWork.PopLocals(step.names))
                    for (i in step.names.indices) pushLocal(step.names[i], values[i])
                    work.addLast(LowerWork.Eval(step.body, step.expectedSort))
                }

                is LowerWork.PopLocals -> {
                    for (i in step.names.indices.reversed()) popLocal(step.names[i])
                }

                is LowerWork.EnterDefBody -> {
                    val args = popArgs(step.definition.params.size)
                    val cached = step.definition.cachedApplications?.get(args)
                    if (cached != null) {
                        results.addLast(coerceIfNeeded(cached, step.expectedSort))
                    } else {
                        if (step.expectedSort != null) work.addLast(LowerWork.Coerce(step.expectedSort))
                        work.addLast(LowerWork.CacheApplication(step.definition, args))
                        work.addLast(LowerWork.RestoreScope(currentLocals))
                        currentLocals = HashMap(step.definition.params.size)
                        for (i in step.definition.params.indices) {
                            pushLocal(step.definition.params[i], args[i])
                        }
                        work.addLast(LowerWork.Eval(step.definition.body, step.resultSort))
                    }
                }

                is LowerWork.FinishTester -> {
                    val arg = results.removeLast()
                    val argSmtSort = toSmtSort(arg.sort)
                    val op = datatypes.resolve(step.ctorName, listOf(argSmtSort), SmtSort.Bool, tester = true)
                        ?: bail()
                    results.addLast(termSession.isConstructor(arg, op.constructor))
                }

                is LowerWork.ResolveMatch -> {
                    val scrutinee = results.removeLast()
                    val scrutineeSmtSort = toSmtSort(scrutinee.sort)
                    val cases = try {
                        datatypes.cases(scrutineeSmtSort, step.casesExpr)
                    } catch (_: UnsupportedSmtException) {
                        bail()
                    }
                    if (cases.isEmpty()) bail()
                    work.addLast(LowerWork.FinishMatch(scrutinee, cases, step.expectedSort))
                    for (i in cases.indices.reversed()) {
                        val case = cases[i]
                        if (case.variables.isNotEmpty()) work.addLast(LowerWork.PopLocals(case.variables))
                        work.addLast(LowerWork.Eval(case.body, step.expectedSort))
                        if (case.variables.isNotEmpty()) work.addLast(LowerWork.PushMatchLocals(scrutinee, case))
                    }
                }

                is LowerWork.PushMatchLocals -> {
                    val ctor = step.case.constructor
                    if (ctor == null) {
                        for (v in step.case.variables) pushLocal(v, step.scrutinee)
                    } else {
                        for (i in step.case.variables.indices) {
                            pushLocal(step.case.variables[i], termSession.selectField(step.scrutinee, ctor, i))
                        }
                    }
                }

                is LowerWork.FinishMatch -> {
                    val branchTerms = popArgs(step.cases.size)
                    val aligned = if (branchTerms.any { it.sort == SmtTermSort.Real } &&
                        branchTerms.all { it.sort == SmtTermSort.Int || it.sort == SmtTermSort.Real }
                    ) {
                        alignArithmeticList(branchTerms, forceReal = true)
                    } else {
                        branchTerms
                    }
                    var acc = aligned.last()
                    for (i in aligned.lastIndex - 1 downTo 0) {
                        val ctor = step.cases[i].constructor
                        acc = if (ctor == null) {
                            aligned[i]
                        } else {
                            val cond = termSession.isConstructor(step.scrutinee, ctor)
                            if (aligned[i].sort is SmtTermSort.BitVector) {
                                bitVectors.ite(cond, aligned[i], acc)
                            } else {
                                termSession.ite(cond, aligned[i], acc)
                            }
                        }
                    }
                    results.addLast(coerceIfNeeded(acc, step.expectedSort))
                }

                is LowerWork.FinishApply -> {
                    val args = popArgs(step.arity)
                    results.addLast(coerceIfNeeded(termSession.apply(step.symbol, args), step.expectedSort))
                }

                is LowerWork.FinishDatatypeOp -> {
                    val loweredArgs = popArgs(step.arity)
                    val argSmtSorts = loweredArgs.map { toSmtSort(it.sort) }
                    val expectedSmt = step.expectedSort?.let(::toSmtSort)
                    val op = datatypes.resolve(step.head, argSmtSorts, expectedSmt) ?: bail()
                    val coerced = loweredArgs.indices.map { i ->
                        coerceIfNeeded(loweredArgs[i], toTermSort(op.arguments[i]))
                    }
                    val result = if (op.selector != null) {
                        termSession.selectField(coerced.single(), op.constructor, op.selector)
                    } else {
                        val dtSort = toTermSort(op.instance.sort) as SmtTermSort.Datatype
                        termSession.construct(dtSort, op.constructor, coerced)
                    }
                    results.addLast(coerceIfNeeded(result, step.expectedSort))
                }

                LowerWork.FinishNot -> results.addLast(termSession.not(results.removeLast()))

                is LowerWork.FinishAnd -> results.addLast(termSession.and(popArgs(step.arity)))

                is LowerWork.FinishOr -> results.addLast(termSession.or(popArgs(step.arity)))

                is LowerWork.FinishXor -> {
                    val args = popArgs(step.arity)
                    var acc = args[0]
                    for (i in 1 until args.size) acc = termSession.xor(acc, args[i])
                    results.addLast(acc)
                }

                is LowerWork.FinishImplies -> {
                    val args = popArgs(step.arity)
                    var acc = args.last()
                    for (i in args.lastIndex - 1 downTo 0) acc = termSession.implies(args[i], acc)
                    results.addLast(acc)
                }

                LowerWork.FinishIte -> {
                    val e = results.removeLast()
                    val t = results.removeLast()
                    val cond = results.removeLast()
                    val (ct, ce) = alignArithmeticPair(t, e)
                    val term = if (ct.sort is SmtTermSort.BitVector) {
                        bitVectors.ite(cond, ct, ce)
                    } else {
                        termSession.ite(cond, ct, ce)
                    }
                    results.addLast(term)
                }

                is LowerWork.FinishEq -> {
                    val aligned = alignArithmeticList(popArgs(step.arity))
                    val term = if (aligned.size == 2) {
                        termSession.eq(aligned[0], aligned[1])
                    } else {
                        termSession.and(
                            (0 until aligned.lastIndex).map { i -> termSession.eq(aligned[i], aligned[i + 1]) },
                        )
                    }
                    results.addLast(term)
                }

                is LowerWork.FinishDistinct -> {
                    results.addLast(termSession.distinct(alignArithmeticList(popArgs(step.arity))))
                }

                is LowerWork.FinishAdd -> {
                    val aligned = alignArithmeticList(
                        popArgs(step.arity),
                        forceReal = step.expectedSort == SmtTermSort.Real,
                    )
                    results.addLast(termSession.add(aligned))
                }

                is LowerWork.FinishNeg -> {
                    val arg = results.removeLast()
                    val coerced = if (step.expectedSort == SmtTermSort.Real && arg.sort == SmtTermSort.Int) {
                        termSession.toReal(arg)
                    } else {
                        arg
                    }
                    results.addLast(termSession.neg(coerced))
                }

                is LowerWork.FinishSub -> {
                    val aligned = alignArithmeticList(
                        popArgs(step.arity),
                        forceReal = step.expectedSort == SmtTermSort.Real,
                    )
                    val term = if (aligned.size == 2) {
                        termSession.sub(aligned[0], aligned[1])
                    } else {
                        val terms = ArrayList<SmtTerm>(aligned.size)
                        terms.add(aligned[0])
                        for (i in 1 until aligned.size) terms.add(termSession.neg(aligned[i]))
                        termSession.add(terms)
                    }
                    results.addLast(term)
                }

                is LowerWork.FinishMul -> {
                    val args = popArgs(step.arity)
                    results.addLast(coerceIfNeeded(arithmetic.multiply(args, step.expectedSort), step.expectedSort))
                }

                is LowerWork.FinishDiv -> {
                    results.addLast(arithmetic.divideReal(popArgs(step.arity)))
                }

                is LowerWork.FinishIntDiv -> {
                    results.addLast(coerceIfNeeded(arithmetic.intDiv(popArgs(step.arity)), step.expectedSort))
                }

                is LowerWork.FinishIntMod -> {
                    results.addLast(coerceIfNeeded(arithmetic.intMod(popArgs(2)), step.expectedSort))
                }

                is LowerWork.FinishAbs -> {
                    val args = popArgs(1)
                    results.addLast(coerceIfNeeded(arithmetic.abs(args, step.expectedSort), step.expectedSort))
                }

                is LowerWork.FinishToInt -> {
                    results.addLast(coerceIfNeeded(arithmetic.toInt(popArgs(1)), step.expectedSort))
                }

                LowerWork.FinishIsInt -> {
                    results.addLast(arithmetic.isInt(popArgs(1)))
                }

                is LowerWork.FinishDivisible -> {
                    results.addLast(arithmetic.divisible(step.divisorText, popArgs(1)))
                }

                is LowerWork.FinishPower -> {
                    val args = popArgs(2)
                    results.addLast(
                        coerceIfNeeded(arithmetic.power(step.operator, args, step.expectedSort), step.expectedSort),
                    )
                }

                LowerWork.FinishToReal -> {
                    val arg = results.removeLast()
                    results.addLast(if (arg.sort == SmtTermSort.Real) arg else termSession.toReal(arg))
                }

                is LowerWork.FinishCompare -> {
                    val aligned = alignArithmeticList(popArgs(step.arity))
                    val comparisons = (0 until aligned.lastIndex).map { i ->
                        when (step.head) {
                            "<" -> termSession.lt(aligned[i], aligned[i + 1])
                            "<=" -> termSession.le(aligned[i], aligned[i + 1])
                            ">" -> termSession.gt(aligned[i], aligned[i + 1])
                            else -> termSession.ge(aligned[i], aligned[i + 1])
                        }
                    }
                    results.addLast(if (comparisons.size == 1) comparisons[0] else termSession.and(comparisons))
                }

                is LowerWork.EvalSelectIndex -> {
                    val arrSort = results.last().sort as? SmtTermSort.Array ?: bail()
                    work.addLast(LowerWork.Eval(step.indexExpr, arrSort.index))
                }

                is LowerWork.FinishSelect -> {
                    val idx = results.removeLast()
                    val arr = results.removeLast()
                    results.addLast(coerceIfNeeded(termSession.select(arr, idx), step.expectedSort))
                }

                is LowerWork.EvalStoreArgs -> {
                    val arrSort = results.last().sort as? SmtTermSort.Array ?: bail()
                    work.addLast(LowerWork.Eval(step.valueExpr, arrSort.element))
                    work.addLast(LowerWork.Eval(step.indexExpr, arrSort.index))
                }

                LowerWork.FinishStore -> {
                    val value = results.removeLast()
                    val idx = results.removeLast()
                    val arr = results.removeLast()
                    results.addLast(termSession.store(arr, idx, value))
                }

                is LowerWork.FinishBvOp -> {
                    val args = popArgs(step.arity)
                    results.addLast(coerceIfNeeded(bitVectors.applyOperator(step.operator, args), step.expectedSort))
                }

                is LowerWork.FinishIndexedBvOp -> {
                    val args = popArgs(step.arity)
                    results.addLast(
                        coerceIfNeeded(
                            bitVectors.applyIndexedOperator(step.operator, step.rawIndices, args),
                            step.expectedSort,
                        ),
                    )
                }
            }
        }
        return results.removeLast()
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

    private class SessionModelParts(
        val declarations: List<Pair<SmtSourceDeclaration, SmtValue>>,
        val captured: Map<String, SmtValue>,
        val freeSorts: Map<String, Int>,
        val datatypesSnapshot: SmtDatatypes,
    )

    // Defer model materialization until get-model or get-value; render() avoids scope normalization
    // and ignores the solve deadline so get-model remains available after check-sat emits sat.
    private fun lazySessionModel(
        termModel: SmtTermModel,
        modelCommands: () -> List<SExpr.SList>,
    ): SmtSessionModel = object : SmtSessionModel {
        private val parts by lazy { buildSessionModelParts(termModel) }
        private val sourceModel by lazy { SmtSourceModel(parts.declarations) }
        private val fixed by lazy {
            val retained = SmtRetainedValues(
                parts.captured,
                parts.freeSorts,
                parts.datatypesSnapshot,
                cancellation,
            )
            SmtFixedModel(modelCommands(), sourceModel, retained, cancellation)
        }

        override fun render(): String = SExprReader(sourceModel.toSmtLib()).readAll().single().smtText()
        override fun evaluate(term: SExpr): String = fixed.evaluate(term)
        override fun abstractValues(): Map<String, SmtSort> = fixed.abstractValues()
        override fun withRecursiveDefinitions(source: List<SExpr>): SmtSessionModel? =
            fixed.withRecursiveDefinitions(source)
    }

    private fun buildSessionModelParts(termModel: SmtTermModel): SessionModelParts {
        val modelDatatypes = datatypes.snapshot(ExecutionControl.Never)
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
                is SmtSort.Uninterpreted -> {
                    val instance = modelDatatypes.instance(sort)
                    if (instance != null) {
                        minimalDatatypeValue(modelDatatypes, instance, defaultValueFor)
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
                    val entryMap = LinkedHashMap<SmtValue, SmtValue>()
                    for ((k, v) in baseArray.entries) entryMap[k] = v
                    for (sel in selectsByArrayRep[rep].orEmpty()) {
                        val idxVal = valueOfTerm(sel.index, sort.index)
                        val elemVal = valueOfTerm(sel.result, sort.element)
                        entryMap[idxVal] = elemVal
                    }
                    if (store != null) {
                        val idxVal = valueOfTerm(store.index, sort.index)
                        val elemVal = valueOfTerm(store.value, sort.element)
                        entryMap[idxVal] = elemVal
                    }
                    val entries = ArrayList<Pair<SmtValue, SmtValue>>(entryMap.size)
                    for ((k, v) in entryMap) {
                        if (v != baseArray.default) entries.add(k to v)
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
                            is SmtTermValue.BitVector -> results.addLast(SmtValue.BitVector(tv.bits))
                            is SmtTermValue.Uninterpreted ->
                                results.addLast(abstractValue(smtSort, tv.representative))
                            is SmtTermValue.Array ->
                                results.addLast(arrayValueFor(smtSort as SmtSort.Array, tv.representative))
                            is SmtTermValue.Datatype -> {
                                val instance = modelDatatypes.instance(smtSort) ?: bail()
                                val ctorIndex = instance.constructors.indexOfFirst { it.name == tv.constructor }
                                if (ctorIndex < 0) bail()
                                val ctor = instance.constructors[ctorIndex]
                                val renderedCtor = modelDatatypes.constructorName(instance, ctorIndex)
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
                is SmtSort.BitVector -> SmtValue.BitVector(termModel.bitVectorValue(term))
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
            is SmtTermSort.BitVector -> termModel.bitVectorValue(term)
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
            if (!isActiveDatatypeSort(sel.datatypeSort, modelDatatypes) ||
                !isActiveDatatypeSort(sel.result.sort, modelDatatypes)
            ) continue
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
        arithmetic.recordOperationInterpretations(termModel, captured, valueOfTerm)

        return SessionModelParts(declarations, captured, freeSorts, modelDatatypes)
    }

    private fun formatExactReal(value: BigFraction): String {
        val negative = value.num < BIG_ZERO
        val absNum = if (negative) -value.num else value.num
        val body = if (value.den == BIG_ONE) "$absNum.0" else "(/ $absNum.0 ${value.den}.0)"
        return if (negative) "(- $body)" else body
    }

    private fun minimalDatatypeValue(
        modelDatatypes: SmtDatatypes,
        root: SmtDatatypeInstance,
        defaultFor: (SmtSort) -> SmtValue,
    ): SmtValue.Application {
        val resolved = LinkedHashMap<SmtSort.Uninterpreted, SmtValue.Application>()
        val groupNames = modelDatatypes.group(root.sort)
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
                        val dep = modelDatatypes.instance(named) ?: continue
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
                        resolved[sort] = SmtValue.Application(modelDatatypes.constructorName(inst, c), args)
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
            for (child in cur.children()) stack.addLast(child to depth + 1)
        }
        return maxDepth
    }

    private fun isActiveDatatypeSort(sort: SmtTermSort, modelDatatypes: SmtDatatypes): Boolean = when (sort) {
        SmtTermSort.Bool, SmtTermSort.Int, SmtTermSort.Real, is SmtTermSort.BitVector -> true
        is SmtTermSort.Uninterpreted -> sort.arguments.all { isActiveDatatypeSort(it, modelDatatypes) }
        is SmtTermSort.Array -> isActiveDatatypeSort(sort.index, modelDatatypes) &&
            isActiveDatatypeSort(sort.element, modelDatatypes)
        is SmtTermSort.Datatype -> {
            val smtSort = termSortToSmtSort[sort] ?: return false
            val key = smtSessionSymbol(smtSort.name)
            val activeEpoch = findDatatypeEpoch(key) ?: return false
            sort.name == "$key#$activeEpoch" &&
                modelDatatypes.instance(smtSort) != null &&
                sort.arguments.all { isActiveDatatypeSort(it, modelDatatypes) }
        }
    }

    // The innermost frame's entry wins.
    private inline fun <T : Any> innermost(entry: (Frame) -> T?): T? {
        for (i in frames.lastIndex downTo 0) entry(frames[i])?.let { return it }
        return null
    }

    private fun findDatatypeEpoch(key: String): Int? = innermost { it.datatypeEpochs[key] }

    private fun findFreeSort(key: String): Pair<String, Int>? = innermost { it.freeSorts[key] }

    private fun findSortAlias(key: String): SortAlias? = innermost { it.sortAliases[key] }

    private fun findConstant(key: String): DeclaredConstant? = innermost { it.constants[key] }

    private fun findFunction(key: String): DeclaredFunction? = innermost { it.functions[key] }

    private fun findDefinition(key: String): FunDefinition? = innermost { it.definitions[key] }

    private fun isDecimal(text: String): Boolean {
        val dot = text.indexOf('.')
        if (dot <= 0 || dot >= text.lastIndex) return false
        return isSmtNumeral(text.substring(0, dot)) && text.substring(dot + 1).all { it in '0'..'9' }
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
            "QF_BV",
            "QF_ABV",
            "QF_UFBV",
            "QF_AUFBV",
            "QF_BVDT",
            "QF_DTBV",
            "QF_ABVDT",
            "QF_ADTBV",
            "QF_UFBVDT",
            "QF_UFDTBV",
            "QF_AUFBVDT",
            "QF_AUFDTBV",
            "QF_BVLIA",
            "QF_BVLRA",
            "QF_BVLIRA",
            "QF_BVIDL",
            "QF_BVRDL",
            "QF_ABVLIA",
            "QF_ABVLRA",
            "QF_ABVLIRA",
            "QF_UFBVLIA",
            "QF_UFBVLRA",
            "QF_UFBVLIRA",
            "QF_AUFBVLIA",
            "QF_AUFBVLRA",
            "QF_AUFBVLIRA",
            "QF_BVDTLIA",
            "QF_BVDTLRA",
            "QF_BVDTLIRA",
            "QF_DTBVLIA",
            "QF_DTBVLRA",
            "QF_DTBVLIRA",
            "QF_UFBVDTLIA",
            "QF_UFBVDTLRA",
            "QF_UFBVDTLIRA",
            "QF_UFDTBVLIA",
            "QF_UFDTBVLRA",
            "QF_UFDTBVLIRA",
            "QF_AUFBVDTLIA",
            "QF_AUFBVDTLRA",
            "QF_AUFBVDTLIRA",
            "QF_AUFDTBVLIA",
            "QF_AUFDTBVLRA",
            "QF_AUFDTBVLIRA",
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
            "QF_NIA",
            "QF_NIRA",
            "QF_ANIA",
            "QF_ANRA",
            "QF_ANIRA",
            "QF_DTNIA",
            "QF_DTNRA",
            "QF_DTNIRA",
            "QF_ADTNIA",
            "QF_ADTNRA",
            "QF_ADTNIRA",
            "QF_UFNIA",
            "QF_UFNRA",
            "QF_UFNIRA",
            "QF_AUFNIA",
            "QF_AUFNRA",
            "QF_AUFNIRA",
            "QF_UFDTNIA",
            "QF_UFDTNRA",
            "QF_UFDTNIRA",
            "QF_AUFDTNIA",
            "QF_AUFDTNRA",
            "QF_AUFDTNIRA",
            "QF_BVNIA",
            "QF_BVNIRA",
            "QF_ABVNIA",
            "QF_ABVNIRA",
            "QF_UFBVNIA",
            "QF_UFBVNIRA",
            "QF_AUFBVNIA",
            "QF_AUFBVNIRA",
            "QF_BVDTNIA",
            "QF_DTBVNIA",
            "QF_BVDTNIRA",
            "QF_DTBVNIRA",
            "QF_UFBVDTNIA",
            "QF_UFDTBVNIA",
            "QF_UFBVDTNIRA",
            "QF_UFDTBVNIRA",
            "QF_AUFBVDTNIA",
            "QF_AUFDTBVNIA",
            "QF_AUFBVDTNIRA",
            "QF_AUFDTBVNIRA",
        )

        val NONLINEAR_PROBE_LIMITS = SmtProbeLimits(
            maxDecisions = SmtTuning.NONLINEAR_FALLBACK_DECISION_LIMIT,
            workLimit = SmtTuning.NONLINEAR_FALLBACK_WORK_LIMIT,
            maxRefinements = SmtTuning.NONLINEAR_FALLBACK_REFINEMENT_LIMIT,
        )

        val NONLINEAR_FALLBACK_LOGICS = setOf(
            "QF_NIA",
            "QF_NIRA",
            "QF_ANIA",
            "QF_ANRA",
            "QF_ANIRA",
            "QF_DTNIA",
            "QF_DTNRA",
            "QF_DTNIRA",
            "QF_ADTNIA",
            "QF_ADTNRA",
            "QF_ADTNIRA",
            "QF_UFNIA",
            "QF_UFNRA",
            "QF_UFNIRA",
            "QF_AUFNIA",
            "QF_AUFNRA",
            "QF_AUFNIRA",
            "QF_UFDTNIA",
            "QF_UFDTNRA",
            "QF_UFDTNIRA",
            "QF_AUFDTNIA",
            "QF_AUFDTNRA",
            "QF_AUFDTNIRA",
            "QF_BVNIA",
            "QF_BVNIRA",
            "QF_ABVNIA",
            "QF_ABVNIRA",
            "QF_UFBVNIA",
            "QF_UFBVNIRA",
            "QF_AUFBVNIA",
            "QF_AUFBVNIRA",
            "QF_BVDTNIA",
            "QF_DTBVNIA",
            "QF_BVDTNIRA",
            "QF_DTBVNIRA",
            "QF_UFBVDTNIA",
            "QF_UFDTBVNIA",
            "QF_UFBVDTNIRA",
            "QF_UFDTBVNIRA",
            "QF_AUFBVDTNIA",
            "QF_AUFDTBVNIA",
            "QF_AUFBVDTNIRA",
            "QF_AUFDTBVNIRA",
        )
    }
}
