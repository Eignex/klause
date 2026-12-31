package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lowering.ProblemRecorder
import com.eignex.klause.theory.smt.SmtArraySelectEntry
import com.eignex.klause.theory.smt.SmtArrayStoreEntry
import com.eignex.klause.theory.smt.SmtCheckCounts
import com.eignex.klause.theory.smt.SmtDatatypeConstructor
import com.eignex.klause.theory.smt.SmtDatatypeDeclaration
import com.eignex.klause.theory.smt.SmtDatatypeField
import com.eignex.klause.theory.smt.SmtDatatypeLayout
import com.eignex.klause.theory.smt.SmtFunctionSymbol
import com.eignex.klause.theory.smt.SmtIncrementalQueryControls
import com.eignex.klause.theory.smt.SmtModelReal
import com.eignex.klause.theory.smt.SmtModelReals
import com.eignex.klause.theory.smt.SmtObjectiveDescent
import com.eignex.klause.theory.smt.SmtProbeLimits
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermCheckResult
import com.eignex.klause.theory.smt.SmtTermModel
import com.eignex.klause.theory.smt.SmtTermSession
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.theory.smt.SmtTermValue
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.IdentityKey
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TEN
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.coroutines.cancellation.CancellationException

// Commands that neither declare nor constrain anything, so the lowered problem holds nothing of them either.
internal val SMT_CONTROL_COMMANDS =
    setOf("set-info", "set-option", "check-sat", "get-model", "get-objectives", "exit")

internal data class IncrementalCheckOutcome(
    val result: SmtSessionResult,
    val unsatCoreNames: List<String>? = null,
    val unsatAssumptionIndices: List<Int>? = null,
    // Whether the session gave an unproven objective up to the fallback, whose answer replaces this one if it has any.
    val provisional: Boolean = false,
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
    private val handoffLimits: SmtProbeLimits = SmtProbeLimits.None,
    // Takes what the session states, which then only lowers.
    recorder: ProblemRecorder? = null,
    // Whether the recorded script has a function that is undefined somewhere, which only an unselected branch permits.
    private val guardsDomains: Boolean = false,
) : AutoCloseable {
    private val termSession = SmtTermSession(cancellation, recorder, datatypeLayout = ::datatypeLayout)
    private var activeQueryStop: ExecutionControl = ExecutionControl.Never
    private val bitVectors = SmtIncrementalBitVectors(
        termSession = termSession,
        poll = { pollLowering(activeQueryStop) },
        bail = ::bail,
    )
    val realFunctions = SmtRealFunctions(termSession)
    private val arithmetic = SmtIncrementalArithmetic(
        termSession = termSession,
        realFunctions = realFunctions,
        poll = { pollLowering(activeQueryStop) },
        bail = ::bail,
    )
    private var datatypes = SmtDatatypes(cancellation)
    private var nextDatatypeEpoch = 0
    private val termSortToSmtSort = HashMap<SmtTermSort.Datatype, SmtSort.Uninterpreted>()
    private val frames = arrayListOf(Frame())
    private var declaredLogic: String? = null
    private val isPureRealLogic: Boolean
        get() = declaredLogic?.let {
            it.endsWith("LRA") || it.endsWith("RDL") || it.endsWith("NRA")
        } == true
    private var logicalDepth = 0
    private var disabledAtDepth = Int.MAX_VALUE

    // The global declarations a disabled scope left out, which outlive it.
    private val skippedGlobals = ArrayList<SExpr.SList>()

    var lastBailoutReason: String? = null
        private set

    class Bailout(val reason: String? = null) : RuntimeException()

    private class QueryInterrupted : RuntimeException()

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

        fun push(names: List<String>, bindings: List<LocalBinding>) {
            val depth = frameNames.size + 1
            for (i in names.indices) {
                stacks.getOrPut(names[i]) { ArrayDeque() }.addLast(ScopedLocal(depth, bindings[i]))
            }
            frameNames.addLast(names)
        }

        fun pushTerms(names: List<String>, terms: List<SmtTerm>) {
            val depth = frameNames.size + 1
            for (i in names.indices) {
                stacks.getOrPut(names[i]) { ArrayDeque() }.addLast(ScopedLocal(depth, LocalBinding(term = terms[i])))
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

    private sealed interface ConvertWork {
        class Visit(val value: SmtTermValue, val sort: SmtSort) : ConvertWork
        class Build(val source: IdentityKey, val constructor: String, val arity: Int) : ConvertWork
    }

    private data class SortAlias(val params: List<String>, val body: SExpr)

    private class FunDefinition(
        val params: List<String>,
        val paramSorts: List<SmtSort>,
        val resultSort: SmtSort,
        val body: SExpr,
        var cachedNullary: LoweredCall? = null,
        var cachedApplications: HashMap<List<SmtTerm>, LoweredCall>? = null,
    )

    // The body of a definition for one list of arguments. [entry] guards the domains in it, and every further call
    // has to imply it. It is null when the body has none, or was first lowered where it is always evaluated.
    private class LoweredCall(val result: SmtTerm, val entry: SmtTerm?)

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
        var objective: SmtSessionObjective? = null,
    )

    internal fun isActive(): Boolean = logicalDepth < disabledAtDepth

    // The session holding every command so far, or null once one fell outside the live fragment.
    val activeSession: SmtTermSession? get() = termSession.takeIf { isActive() }

    val objective: SmtSessionObjective? get() = frames.firstNotNullOfOrNull { it.objective }

    // The constants and functions that the commands declare, instances of polymorphic symbols among them.
    val declarations: List<SmtSourceDeclaration> get() = frames.flatMap { frame ->
        frame.constants.values.map { it.declaration } + frame.functions.values.map { it.declaration }
    }

    fun constantTerm(name: String): SmtTerm? = findConstant(smtSymbol(name))?.term

    // The results [model] gives the applications of a declared function over numbers, by their arguments.
    fun functionResults(name: String, model: SmtTermModel): Map<List<BigFraction>, BigFraction> {
        val symbol = findFunction(smtSymbol(name))?.symbol ?: return emptyMap()
        return model.functionApplications(symbol).associate { (arguments, result) ->
            arguments.map { model.numberOf(it) } to model.numberOf(result)
        }
    }

    private fun SmtTermModel.numberOf(term: SmtTerm): BigFraction =
        if (term.sort == SmtTermSort.Int) BigFraction.ofInteger(intValue(term)) else realValue(term)

    val hasOpenPowers: Boolean get() = arithmetic.hasOpenPowers

    // Whether a power is open that has no value without the value of its exponent.
    val needsExponents: Boolean get() = arithmetic.needsExponents

    // States the powers whose exponent has a value by [numberOf], and answers whether there was one.
    fun stateFixedPowers(numberOf: (SmtTerm) -> BigFraction?): Boolean = arithmetic.stateFixedPowers(numberOf)

    fun stateUnknownPowers() = arithmetic.stateUnknownPowers()

    fun equality(left: SmtTerm, right: SmtTerm): SmtTerm =
        if (left.sort is SmtTermSort.BitVector) bitVectors.equal(left, right) else termSession.eq(left, right)

    fun choice(condition: SmtTerm, yes: SmtTerm, no: SmtTerm): SmtTerm =
        if (yes.sort is SmtTermSort.BitVector) bitVectors.ite(condition, yes, no)
        else termSession.ite(condition, yes, no)

    // The values of the source symbols and of the divisions by zero at one point of the recorded problem, whose columns
    // are read by their numbers.
    fun recordedValues(
        booleans: BooleanArray,
        integers: Array<BigInt>,
        reals: SmtModelReals,
        control: ExecutionControl,
    ): SmtModelParts = captureModelParts(termSession.recordedModel(booleans, integers, reals), control)

    // The names under which [recordedValues] has the selectors that the script applies to other constructors.
    fun selectorKeys(): Set<String> = termSession.selectedFields.mapTo(LinkedHashSet()) { selected ->
        smtSelectorInterpretationKey(
            selected.selectorName, toSmtSort(selected.datatypeSort), toSmtSort(selected.result.sort),
        )
    }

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
        realFunctions.reset()
    }

    fun onSetLogic(logicName: String) {
        declaredLogic = smtSymbol(logicName)
    }

    fun onPush(count: Int) {
        if (count <= 0) return
        if (isActive()) {
            termSession.push(count)
            bitVectors.onPush(count)
            arithmetic.onPush(count)
            repeat(count) { frames.add(Frame()) }
        }
        logicalDepth += count
    }

    fun onPop(count: Int) {
        if (count <= 0) return
        logicalDepth -= count
        if (logicalDepth < disabledAtDepth) {
            if (disabledAtDepth != Int.MAX_VALUE) {
                val termPop = termSession.scopeDepth - logicalDepth
                if (termPop > 0) termSession.pop(termPop)
                while (frames.size > logicalDepth + 1) popFrame()
                disabledAtDepth = Int.MAX_VALUE
                val skipped = skippedGlobals.toList()
                skippedGlobals.clear()
                for (command in skipped) onCommand(command, global = true, assertionName = null)
            } else {
                termSession.pop(count)
                repeat(count) { popFrame() }
            }
        }
    }

    private fun popFrame() {
        val popped = frames.removeAt(frames.lastIndex)
        bitVectors.onPop(1)
        arithmetic.onPop(1)
        if (popped.datatypeNames.isNotEmpty()) {
            datatypes.removeDeclared(popped.datatypeNames)
        }
    }

    // Keeps the logic. The caller sends the declarations that outlive the assertions again.
    fun onResetAssertions() {
        val logic = declaredLogic
        onReset()
        declaredLogic = logic
    }

    fun onReset() {
        termSession.reset()
        bitVectors.reset()
        arithmetic.reset()
        realFunctions.reset()
        datatypes = SmtDatatypes(cancellation)
        termSortToSmtSort.clear()
        frames.clear()
        frames.add(Frame())
        skippedGlobals.clear()
        declaredLogic = null
        logicalDepth = 0
        disabledAtDepth = Int.MAX_VALUE
    }

    // Takes a command of a normalized script. Answers false when the session cannot hold it.
    fun onSourceCommand(command: SExpr): Boolean {
        val list = command as? SExpr.SList ?: return false
        val head = list.headText?.let(::smtSymbol) ?: return false
        when (head) {
            in SMT_CONTROL_COMMANDS -> Unit
            "set-logic" -> onSetLogic((list.items[1] as SExpr.Atom).text)
            else -> onCommand(list, global = false, assertionName = null)
        }
        return isActive()
    }

    fun onCommand(command: SExpr.SList, global: Boolean, assertionName: String?) {
        if (!isActive()) {
            if (global) skippedGlobals.add(command)
            return
        }
        lastBailoutReason = null
        try {
            val head = (command.items.firstOrNull() as? SExpr.Atom)?.text?.let(::smtSymbol) ?: bail()
            val targetFrame = if (global) frames.first() else frames.last()
            when (head) {
                "declare-datatype", "declare-datatypes" -> {
                    val headers = try {
                        datatypes.headers(command)
                    } catch (error: UnsupportedSmtException) {
                        bail(error.message)
                    }
                    val epoch = nextDatatypeEpoch++
                    val added = ArrayList<String>(headers.size)
                    for ((spelling, arity) in headers) {
                        val key = smtSymbol(spelling)
                        targetFrame.freeSorts[key] = spelling to arity
                        targetFrame.datatypeNames.add(key)
                        targetFrame.datatypeEpochs[key] = epoch
                        added.add(key)
                    }
                    try {
                        datatypes.declare(command) { sortExpr, params ->
                            resolveSmtSort(sortExpr, params)
                        }
                    } catch (error: UnsupportedSmtException) {
                        for (key in added) {
                            targetFrame.freeSorts.remove(key)
                            targetFrame.datatypeNames.remove(key)
                            targetFrame.datatypeEpochs.remove(key)
                        }
                        datatypes.removeDeclared(added)
                        bail(error.message)
                    }
                }

                "declare-sort" -> {
                    val spelling = (command.items[1] as SExpr.Atom).text
                    val key = smtSymbol(spelling)
                    val arity = (command.items[2] as SExpr.Atom).text.toIntOrNull() ?: bail()
                    targetFrame.freeSorts[key] = spelling to arity
                }

                "define-sort" -> {
                    val key = smtSymbol((command.items[1] as SExpr.Atom).text)
                    val params = (command.items[2] as SExpr.SList).items.map {
                        smtSymbol((it as SExpr.Atom).text)
                    }
                    targetFrame.sortAliases[key] = SortAlias(params, command.items[3])
                }

                "declare-const", "declare-fun" -> {
                    val spelling = (command.items[1] as SExpr.Atom).text
                    val key = smtSymbol(spelling)
                    val constant = head == "declare-const"
                    val paramSmtSorts = if (constant) emptyList() else {
                        (command.items[2] as SExpr.SList).items.map { resolveSmtSort(it, emptyMap()) }
                    }
                    val resultSmtSort = resolveSmtSort(command.items[if (constant) 2 else 3], emptyMap())
                    val resultTermSort = toTermSort(resultSmtSort)
                    val paramTermSorts = paramSmtSorts.map(::toTermSort)
                    val decl = SmtSourceDeclaration(spelling, paramSmtSorts, resultSmtSort)
                    if (paramSmtSorts.isEmpty()) {
                        val term = termSession.declareConst(spelling, resultTermSort)
                        targetFrame.constants[key] = DeclaredConstant(decl, term)
                    } else {
                        val sym = termSession.declareFun(spelling, paramTermSorts, resultTermSort)
                        targetFrame.functions[key] = DeclaredFunction(decl, sym)
                    }
                }

                "define-const" -> {
                    val key = smtSymbol((command.items[1] as SExpr.Atom).text)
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
                    val key = smtSymbol((command.items[1] as SExpr.Atom).text)
                    targetFrame.definitions[key] = funDefinition(command)
                }

                "assert" -> {
                    if (assertionName == null && logicalDepth == 0) {
                        assertRootExpr(command.items[1])
                    } else {
                        termSession.assertFormula(lowerFormula(command.items[1]), name = assertionName)
                    }
                }

                "minimize", "maximize" -> {
                    val term = lowerExpr(command.items[1])
                    if (term.sort != SmtTermSort.Int && term.sort != SmtTermSort.Real) bail()
                    val maximize = head == "maximize"
                    val cost = if (maximize) termSession.neg(term) else term
                    targetFrame.objective = SmtSessionObjective(command.items[1], cost, maximize)
                }

                else -> bail()
            }
        } catch (bailout: Bailout) {
            lastBailoutReason = bailout.reason
            if (global) skippedGlobals.add(command)
            disableCurrentScope()
        }
    }

    private fun funDefinition(command: SExpr.SList): FunDefinition {
        val params = (command.items[2] as SExpr.SList).items.map { it as SExpr.SList }
        val names = params.map { smtSymbol((it.items[0] as SExpr.Atom).text) }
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
        assertions: () -> List<SExpr>,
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
                val head = (def.items.firstOrNull() as? SExpr.Atom)?.text?.let(::smtSymbol) ?: bail()
                if (head != "define-fun") bail()
                val key = smtSymbol((def.items[1] as SExpr.Atom).text)
                val previous = targetFrame.definitions.put(key, funDefinition(def))
                addedDefKeys.add(key to previous)
            }
            assumptions.map { lowerFormula(it, queryStop = controls.cancellation) }
        } catch (_: Bailout) {
            rollbackExtraDefinitions()
            return null
        } catch (_: QueryInterrupted) {
            rollbackExtraDefinitions()
            return IncrementalCheckOutcome(
                result = SmtSessionResult(
                    "unknown",
                    reasonUnknown = "interrupted",
                    statistics = buildCheckStatistics(SmtCheckCounts()),
                ),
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
        val handsOver = reproducibleResourceLimit == 0L &&
            controls.workLimit == 0L &&
            (declaredLogic in NONLINEAR_LOGICS || termSession.hasNonlinearProducts())
        val effectiveControls = SmtIncrementalQueryControls(
            cancellation = controls.cancellation,
            nodeBudget = controls.nodeBudget,
            maxDecisions = maxDecisions,
            workLimit = workLimit,
        )
        val probe = if (handsOver) handoffLimits else SmtProbeLimits.None
        val admission = SmtModelAdmission(this, assertions, assumptions, modelCommands, controls.cancellation)
        val descent = objective?.let {
            SmtObjectiveDescent(
                termSession, it.cost, assumptionTerms, effectiveControls, probe, minimizeCore,
                admits = admission::admits,
            )
        }
        val verdict = descent?.run() ?: termSession.checkSatWithProbe(
            assumptions = assumptionTerms,
            controls = effectiveControls,
            minimizeCore = minimizeCore,
            probe = probe,
        )
        if (descent == null && verdict is SmtTermCheckResult.Satisfiable) admission.admits(verdict.model)
        val found = admission.model
        val status = when {
            found != null -> "sat"
            verdict is SmtTermCheckResult.Unsatisfiable -> "unsat"
            else -> "unknown"
        }
        val handedOver = handsOver && termSession.lastCheckProbeExhausted
        if (handedOver) {
            rollbackExtraDefinitions()
            if (found == null) return null
        }
        val unsat = verdict as? SmtTermCheckResult.Unsatisfiable
        return IncrementalCheckOutcome(
            result = resultOf(
                status,
                model = found,
                reasonUnknown = when {
                    status != "unknown" -> null
                    verdict is SmtTermCheckResult.Unknown -> verdict.reason
                    else -> admission.refutation
                },
                descent = descent,
            ),
            unsatCoreNames = unsat?.unsatCore,
            unsatAssumptionIndices = unsat?.unsatAssumptionIndices,
            provisional = handedOver,
        )
    }

    // The answer to a query of the session, whose objective [descent] minimized if it has one.
    fun resultOf(
        status: String,
        model: SmtSessionModel?,
        reasonUnknown: String?,
        descent: SmtObjectiveDescent?,
    ): SmtSessionResult = SmtSessionResult(
        status,
        model = model,
        reasonUnknown = reasonUnknown,
        observations = descent?.let { objective?.observations(status, it) }.orEmpty(),
        statistics = buildCheckStatistics(descent?.counts ?: SmtCheckCounts(termSession)),
        objectiveValue = descent?.let { objective?.unboundedValue(it) },
    )

    private fun buildCheckStatistics(counts: SmtCheckCounts): List<Pair<String, String>> = listOf(
        "solvePipeline" to "smt-incremental",
        "reportedBackend" to "smt-term-session",
        "nodes" to counts.decisions.toString(),
        "failures" to counts.conflicts.toString(),
        "restarts" to counts.restarts.toString(),
        "learned" to counts.learned.toString(),
        "learned-clauses" to termSession.learnedClauseCount.toString(),
    )

    // Leaves what [recordedValues] reads.
    override fun close() {
        bitVectors.reset()
        termSession.close()
    }

    private fun resolveSmtSort(expr: SExpr, subst: Map<String, SmtSort>): SmtSort = when (expr) {
        is SExpr.Atom -> {
            val key = smtSymbol(expr.text)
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
                        val free = findFreeSort(key) ?: bail("unsupported sort '$key'")
                        if (free.second != 0) bail("unsupported sort '$key'")
                        SmtSort.Uninterpreted(free.first, emptyList())
                    }
                }
            }
        }

        is SExpr.SList -> {
            val headAtom = expr.items.firstOrNull() as? SExpr.Atom ?: bail()
            val head = smtSymbol(headAtom.text)
            // A quoted `|_|` names a sort that the script declares.
            if (headAtom.text == "_") {
                if (expr.items.size != 3) bail()
                val sortName = (expr.items[1] as? SExpr.Atom)?.text?.let(::smtSymbol) ?: bail()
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
                    // A recording session asks for the layout of a sort once a term reaches it.
                    val isDescribed = termSession.recordsClauses || dtSort in pendingDatatypes ||
                        termSession.isDatatypeDeclared(dtSort)
                    if (!isDescribed) {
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
                        smtSymbol(sort.name),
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
        val key = smtSymbol(sort.name)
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
        firstDepthForHead[smtSymbol(rootSort.name)] = sortDepth(rootSort)
        queue.addLast(rootSort)

        while (queue.isNotEmpty()) {
            cancellation.charge(1L)
            if (cancellation()) bail()
            val current = queue.removeFirst()
            val instance = datatypes.instance(current) ?: bail()
            for (ctor in instance.constructors) {
                for (field in ctor.fields) {
                    val fieldNamed = field.sort as? SmtSort.Uninterpreted ?: continue
                    val fieldHead = smtSymbol(fieldNamed.name)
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
            declarations.add(SmtDatatypeDeclaration(dtSort, constructorsOf(instance, pending)))
        }
        if (declarations.isNotEmpty()) {
            try {
                termSession.declareDatatypes(declarations)
            } catch (_: IllegalArgumentException) {
                bail()
            }
        }
    }

    private fun constructorsOf(
        instance: SmtDatatypeInstance,
        pending: Set<SmtTermSort.Datatype> = emptySet(),
    ): List<SmtDatatypeConstructor> = instance.constructors.map { ctor ->
        SmtDatatypeConstructor(
            name = ctor.name,
            fields = ctor.fields.map { field -> SmtDatatypeField(field.name, toTermSort(field.sort, pending)) },
        )
    }

    private fun datatypeLayout(sort: SmtTermSort.Datatype): SmtDatatypeLayout {
        val instance = checkNotNull(datatypes.instance(termSortToSmtSort.getValue(sort)))
        return SmtDatatypeLayout(
            sort,
            constructorsOf(instance),
            isRecursive = datatypes.recursive(instance.sort),
            returning = datatypes.returning(instance).mapTo(HashSet()) { toTermSort(it) },
        )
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

    private fun assertRootExpr(root: SExpr) {
        var locals = LocalScope()
        val work = ArrayDeque<RootAssertWork>()
        work.addLast(RootAssertWork.Visit(root, negated = false))
        while (work.isNotEmpty()) {
            pollLowering(ExecutionControl.Never)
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
                            val values = ArrayList<LocalBinding>(bindings.size)
                            val deferBool = termSession.recordsClauses && !guardsDomains
                            val snapshot = if (deferBool) locals.snapshot() else null
                            for (binding in bindings) {
                                pollLowering(ExecutionControl.Never)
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
            pollLowering(ExecutionControl.Never)
            when (current) {
                is SExpr.Atom -> return locals.lookup(smtSymbol(current.text))?.deferredExpr != null
                is SExpr.SList -> {
                    val head = (current.items.firstOrNull() as? SExpr.Atom)?.text ?: return false
                    when {
                        head == "!" && current.items.size >= 2 -> current = current.items[1]
                        findDefinition(head) == null && findFunction(head) == null ->
                            return head in DEFINITE_BOOL_OPERATORS
                        else -> return false
                    }
                }
            }
        }
    }

    private fun isUnshadowedXor(expr: SExpr): Boolean {
        val list = expr as? SExpr.SList ?: return false
        val head = (list.items.firstOrNull() as? SExpr.Atom)?.text ?: return false
        return head == "xor" && list.items.size >= 3 && findDefinition(head) == null && findFunction(head) == null
    }

    private fun collectRootXorOperands(
        roots: List<SExpr>,
        locals: LocalScope,
    ): List<SmtTerm> {
        val operands = ArrayList<SmtTerm>(roots.size)
        val stack = ArrayDeque<SExpr>()
        for (i in roots.lastIndex downTo 0) stack.addLast(roots[i])
        while (stack.isNotEmpty()) {
            pollLowering(ExecutionControl.Never)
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
    ): SmtTerm = Lowering(queryStop, initialLocals ?: LocalScope(), guard).lower(root, expectedSort)

    private fun branchGuard(outer: SmtTerm?, condition: SmtTerm): SmtTerm? =
        if (guardsDomains) smtBranchGuard(termSession, outer, condition) else null

    // Lowers a term without recursion, however deeply it nests. Work is last in, first out, and each piece polls once.
    private inner class Lowering(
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
            pollLowering(queryStop)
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
                        if (target == SmtTermSort.Real || (target == null && isPureRealLogic)) {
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
            findDefinition(name)?.let { return call(it, emptyList(), target) }
            findConstant(name)?.let { return push(it.term, target) }
            if (!datatypes.hasOperator(name)) {
                if (name == "pi" && termSession.recordsClauses) return push(realFunctions.pi(), target)
                bail()
            }
            val op = datatypes.resolve(name, emptyList(), target?.let(::toSmtSort))
            if (op == null || op.selector != null || op.tester) bail()
            push(construct(op, emptyList()), target)
        }

        private fun construct(op: SmtDatatypeOperator, args: List<SmtTerm>): SmtTerm =
            termSession.construct(toTermSort(op.instance.sort) as SmtTermSort.Datatype, op.constructor, args)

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
                    val sort = toTermSort(resolveSmtSort(items[2], emptyMap()))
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
                    val sort = toTermSort(resolveSmtSort(head.items[2], emptyMap()))
                    if (sort == SmtTermSort.Int) coerceLater(target)
                    val inner = head.items[1]
                    if (inner is SExpr.SList && inner.headText == "_") {
                        indexedCall(inner, args, sort, qualified = true)
                    } else {
                        val name = (inner as? SExpr.Atom)?.text?.let(::smtSymbol) ?: bail()
                        if (name == "const" && !termSession.recordsClauses) bail()
                        if (name == "const" && findDefinition(name) == null && findFunction(name) == null) {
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
            val scrutineeSort = toSmtSort(scrutinee.sort)
            val cases = try {
                datatypes.cases(scrutineeSort, casesExpr)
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
                else choice(termSession.isConstructor(scrutinee, constructor), aligned[i], selected)
            }
            return selected
        }

        private fun call(definition: FunDefinition, args: List<SExpr>, target: SmtTermSort?) {
            if (definition.params.size != args.size) bail()
            if (args.isEmpty()) {
                definition.cachedNullary?.let { return reuse(it, target) }
                return enter(definition, toTermSort(definition.resultSort), target) { definition.cachedNullary = it }
            }
            val sorts = definition.paramSorts.map { toTermSort(it) }
            val resultSort = toTermSort(definition.resultSort)
            defer {
                val values = popArgs(args.size)
                val cached = definition.cachedApplications?.get(values)
                if (cached != null) {
                    reuse(cached, target)
                } else {
                    enter(definition, resultSort, target) { result ->
                        val cache = definition.cachedApplications
                            ?: HashMap<List<SmtTerm>, LoweredCall>().also { definition.cachedApplications = it }
                        cache[values] = result
                    }
                    bind(definition.params, values)
                }
            }
            for (i in args.indices.reversed()) schedule(args[i], sorts[i])
        }

        private fun reuse(call: LoweredCall, target: SmtTermSort?) {
            if (call.entry != null) realFunctions.reenter(call.entry, guard)
            push(call.result, target)
        }

        private val activeDefinitions = HashSet<FunDefinition>()

        // Lowers the body of [definition] in an empty scope, and hands its term to [remember] before the coercion.
        private inline fun enter(
            definition: FunDefinition,
            resultSort: SmtTermSort,
            target: SmtTermSort?,
            crossinline remember: (LoweredCall) -> Unit,
        ) {
            if (!activeDefinitions.add(definition)) bail("recursive helper definition")
            defer { activeDefinitions.remove(definition) }
            val entry = guard?.let { caller ->
                termSession.declareConst("", SmtTermSort.Bool).also {
                    termSession.assertRootClause(listOf(termSession.not(caller), it))
                }
            }
            val domainsBefore = realFunctions.domainCount
            if (target != null) defer { push(results.removeLast(), target) }
            defer {
                val needsEntry = realFunctions.domainCount > domainsBefore
                remember(LoweredCall(results.last(), if (needsEntry) entry else null))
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
                        val op = datatypes.resolve(
                            constructor,
                            listOf(toSmtSort(argument.sort)),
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
            findDefinition(head)?.let { return call(it, args, target) }
            val function = findFunction(head)?.symbol
            if (function != null) {
                if (function.parameterSorts.size != args.size) bail()
                defer { push(termSession.apply(function, popArgs(args.size)), target) }
                for (i in args.indices.reversed()) schedule(args[i], function.parameterSorts[i])
            } else if (datatypes.hasOperator(head)) {
                combine(args, null, target) { datatypeOperation(head, it, target) }
            } else {
                builtin(head, args, target)
            }
        }

        private fun datatypeOperation(head: String, args: List<SmtTerm>, target: SmtTermSort?): SmtTerm {
            val sorts = args.map { toSmtSort(it.sort) }
            val op = datatypes.resolve(head, sorts, target?.let(::toSmtSort))
                ?: integerSelector(head, sorts, target) ?: bail()
            val coerced = args.indices.map { coerceIfNeeded(args[it], toTermSort(op.arguments[it])) }
            return if (op.selector != null) termSession.selectField(coerced.single(), op.constructor, op.selector)
            else construct(op, coerced)
        }

        // An integer field may stand where a real is expected.
        private fun integerSelector(head: String, sorts: List<SmtSort>, target: SmtTermSort?): SmtDatatypeOperator? =
            if (target == SmtTermSort.Real) datatypes.resolve(head, sorts, SmtSort.Int) else null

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
                        push(choice(condition, alignedYes, alignedNo))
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
                "=" -> combine(args, null) { terms -> chain(terms) { left, right -> equality(left, right) } }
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
                        realFunctions.apply(function, argument, guard)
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
                pollLowering(queryStop)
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

    // What [found] says about the script, whose context is [modelCommands].
    fun interpret(found: SmtTermModel, modelCommands: () -> List<SExpr.SList>): SmtCapturedModel =
        SmtCapturedModel({ captureModelParts(found) }, modelCommands, cancellation)

    private fun captureModelParts(
        termModel: SmtTermModel,
        control: ExecutionControl = ExecutionControl.Never,
    ): SmtModelParts {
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
                    if (modelDatatypes.instance(sort) != null) {
                        modelDatatypes.defaultValue(sort, defaultValueFor)
                    } else {
                        abstractValue(sort, -1)
                    }
                }

                is SmtSort.Array -> SmtValue.Array(sort, defaultValueFor(sort.element), emptyList())
            }
        }

        val authorities = HashMap<SmtValue.Real, ExactRealValue>()
        fun realValue(term: SmtTerm): SmtValue = when (val number = termModel.realNumber(term)) {
            is SmtModelReal.Rational -> SmtValue.Real(smtRealTerm(number.value.toString()))
            is SmtModelReal.Irrational -> SmtValue.Real(smtSymbolicTerm(number.value, control)).also {
                authorities[it] = number.value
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
            fun constant() = SmtValue.Array(sort, defaultValueFor(sort.element), smtArrayEntries(ArrayList()))
            val result = if (rep in buildingArrayReps) {
                constant()
            } else {
                buildingArrayReps.add(rep)
                try {
                    val store = storeByResultRep[rep]
                    val baseRep = if (store == null) -1 else termModel.representative(store.base)
                    val extendsBase = baseRep >= 0 && baseRep !in buildingArrayReps
                    val baseArray = if (extendsBase) arrayValueFor(sort, baseRep) else constant()
                    val elsewhere = termModel.arrayDefault(rep)
                    val default = if (elsewhere == null) baseArray.default else valueOfTerm(elsewhere, sort.element)
                    if (extendsBase && elsewhere == null) {
                        var updated = baseArray
                        for (sel in selectsByArrayRep[rep].orEmpty()) {
                            val idxVal = valueOfTerm(sel.index, sort.index)
                            val elemVal = valueOfTerm(sel.result, sort.element)
                            if (termSession.recordsClauses || elemVal != default || updated.entries.isNotEmpty()) {
                                updated = smtArrayStore(updated, idxVal, elemVal)
                            }
                        }
                        if (store != null) {
                            val idxVal = valueOfTerm(store.index, sort.index)
                            val elemVal = valueOfTerm(store.value, sort.element)
                            if (termSession.recordsClauses || elemVal != default || updated.entries.isNotEmpty()) {
                                updated = smtArrayStore(updated, idxVal, elemVal)
                            }
                        }
                        updated
                    } else {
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
                            // A recording session lists every element that the script reads.
                            if (termSession.recordsClauses || v != default) entries.add(k to v)
                        }
                        SmtValue.Array(sort, default, smtArrayEntries(entries))
                    }
                } finally {
                    buildingArrayReps.remove(rep)
                }
            }
            arrayRepValues[sort to rep] = result
            return result
        }

        // Datatype values share their fields, so each object is converted once.
        val convertedDatatypes = HashMap<IdentityKey, SmtValue>()
        convertTermValue = { rootValue: SmtTermValue, rootSort: SmtSort ->
            val work = ArrayDeque<ConvertWork>()
            val results = ArrayDeque<SmtValue>()
            work.addLast(ConvertWork.Visit(rootValue, rootSort))
            while (work.isNotEmpty()) {
                control.charge(1)
                if (control()) throw CancellationException("SMT model conversion interrupted")
                when (val item = work.removeLast()) {
                    is ConvertWork.Build -> {
                        val args = ArrayList<SmtValue>(item.arity)
                        repeat(item.arity) { args.add(results.removeLast()) }
                        args.reverse()
                        val value = SmtValue.Application(item.constructor, args)
                        convertedDatatypes[item.source] = value
                        results.addLast(value)
                    }

                    is ConvertWork.Visit -> {
                        val tv = item.value
                        val smtSort = item.sort
                        when (tv) {
                            is SmtTermValue.Bool -> results.addLast(SmtValue.Boolean(tv.value))
                            is SmtTermValue.Int -> results.addLast(SmtValue.Integer(tv.value.toString()))
                            is SmtTermValue.Real -> results.addLast(SmtValue.Real(smtRealTerm(tv.value.toString())))
                            is SmtTermValue.BitVector -> results.addLast(SmtValue.BitVector(tv.bits))
                            is SmtTermValue.Uninterpreted ->
                                results.addLast(abstractValue(smtSort, tv.representative))
                            is SmtTermValue.Array ->
                                results.addLast(arrayValueFor(smtSort as SmtSort.Array, tv.representative))
                            is SmtTermValue.Datatype -> {
                                val source = IdentityKey(tv)
                                val converted = convertedDatatypes[source]
                                if (converted != null) {
                                    results.addLast(converted)
                                    continue
                                }
                                val instance = modelDatatypes.instance(smtSort) ?: bail()
                                val ctorIndex = instance.constructors.indexOfFirst { it.name == tv.constructor }
                                if (ctorIndex < 0) bail()
                                val ctor = instance.constructors[ctorIndex]
                                val renderedCtor = modelDatatypes.constructorName(instance, ctorIndex)
                                work.addLast(ConvertWork.Build(source, renderedCtor, ctor.fields.size))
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

        val recordedDatatypes = SmtRecordedDatatypeValues(
            termModel.datatypeClasses, modelDatatypes,
            SmtRetainedValues(emptyMap(), freeSorts, modelDatatypes, ExecutionControl.Never, authorities),
            termModel::representative, ::toSmtSort, defaultValueFor,
        ) { valueOfTerm(it, toSmtSort(it.sort)) }
        valueOfTerm = { term: SmtTerm, smtSort: SmtSort ->
            when (smtSort) {
                SmtSort.Bool -> SmtValue.Boolean(termModel.boolValue(term))
                SmtSort.Int -> SmtValue.Integer(termModel.intValue(term).toString())
                SmtSort.Real -> realValue(term)
                is SmtSort.Uninterpreted -> {
                    if (term.sort is SmtTermSort.Datatype && termSession.recordsClauses) {
                        recordedDatatypes.of(termModel.representative(term))
                    } else if (term.sort is SmtTermSort.Datatype) {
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
            captured[smtSymbol(c.declaration.name)] = value
        }
        fun termModelKey(term: SmtTerm): Any = when (term.sort) {
            SmtTermSort.Bool -> termModel.boolValue(term)
            SmtTermSort.Int -> termModel.intValue(term)
            SmtTermSort.Real -> termModel.realNumber(term)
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
            captured[smtSymbol(f.declaration.name)] = fnVal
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

        return SmtModelParts(declarations, captured, authorities, freeSorts, modelDatatypes)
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
            val key = smtSymbol(smtSort.name)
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

    private fun bail(reason: String? = null): Nothing = throw Bailout(reason)

    companion object {
        // Decides one snapshot in a session of its own, or answers null when the session declines it.
        fun solveSnapshot(
            commands: List<SExpr>,
            cancellation: ExecutionControl,
            handoffLimits: SmtProbeLimits,
            reproducibleResourceLimit: Long,
            controls: SmtIncrementalQueryControls,
        ): IncrementalCheckOutcome? = SmtLibIncrementalBackend(cancellation, handoffLimits).use { backend ->
            val normalized = normalizeSmtSourceCommands(commands, SmtLibScope(cancellation), cancellation)
                .map { it as SExpr.SList }
            if (!normalized.all(backend::onSourceCommand)) return null
            val asserted = normalized.filter { it.headText == "assert" }
            val context = normalized.filter { it.headText !in setOf("assert", "minimize", "maximize") }
            backend.checkSat(
                assumptions = emptyList(),
                extraDefinitions = emptyList(),
                globalDefinitions = false,
                assertions = { asserted.map { it.items[1] } },
                modelCommands = { context },
                reproducibleResourceLimit = reproducibleResourceLimit,
                minimizeCore = false,
                controls = controls,
            )
        }

        private val STRICT_WORD_ORDERS = setOf("bvult", "bvugt", "bvslt", "bvsgt")

        private val DEFINITE_BOOL_OPERATORS = setOf(
            "and", "or", "not", "=>", "xor", "=", "distinct", "<", "<=", ">", ">=",
        )

        private val NONLINEAR_LOGICS = setOf(
            "QF_NRA",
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

        // The logics whose theories the session decides. It takes any other name too, and judges the terms alone.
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
        ) + NONLINEAR_LOGICS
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
