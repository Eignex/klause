package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.AssumptionSearchResult
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchBranchProposal
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchDecisionBudget
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchRunObserver
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.theory.euf.ArrayTheoryComponent
import com.eignex.klause.theory.euf.CongruenceClosureComponent
import com.eignex.klause.theory.euf.CongruenceModel
import com.eignex.klause.theory.euf.EqualitySharingComponent
import com.eignex.klause.theory.qflra.IncrementalLiraComponent
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times

/**
 * Persistent incremental CDCL(T) SMT term session over ground uninterpreted functions, exact linear
 * integer/real arithmetic, and extensional arrays.
 *
 * Uses one persistent [SearchSession] backed by [CongruenceClosureComponent],
 * [IncrementalLiraComponent], [EqualitySharingComponent], and [ArrayTheoryComponent]. Scope frames
 * (`push`/`pop`), named assertions, and `checkSat(assumptions)` are unified around scope and
 * assertion activation Booleans: popped scopes are permanently falsified at root while Tseitin
 * definitions, theory atoms, pure theory lemmas, and base-level learned clauses survive `pop`.
 *
 * @param cancellation Session-wide cancellation and work-accounting control.
 */
class SmtTermSession(
    private val cancellation: ExecutionControl = ExecutionControl.Never,
) : AutoCloseable {
    private var queryStop: ExecutionControl = ExecutionControl.Never
    private var queryWorkLimit: Long = 0L
    private var queryWorkUsed: Long = 0L
    private var closed = false

    private val combinedControl = ExecutionControl(
        cancellationPredicate = {
            cancellation() ||
                queryStop() ||
                (queryWorkLimit > 0L && queryWorkUsed >= queryWorkLimit)
        },
        accounting = WorkMeter { units ->
            cancellation.charge(units)
            queryStop.charge(units)
            if (queryWorkLimit > 0L) queryWorkUsed += units
        },
    )

    private lateinit var cc: CongruenceClosureComponent
    private lateinit var lira: IncrementalLiraComponent
    private lateinit var sharer: EqualitySharingComponent
    private lateinit var arrays: ArrayTheoryComponent
    private lateinit var boolDomain: BoolDomainComponent
    private lateinit var search: SearchSession

    private var ccTrue = -1
    private var ccFalse = -1
    private var trueLit = -1
    private var allocatedBoolCount = 0
    private var rootUnsat = false

    private val sortIds = LinkedHashMap<SmtTermSort, Int>()
    private val idToSort = ArrayList<SmtTermSort>()
    private var boolSortId = -1
    private var intSortId = -1
    private var realSortId = -1

    private val termSorts = ArrayList<SmtTermSort>()
    private val termBoolLit = IntArrayList()
    private val termCcNode = IntArrayList()
    private val termAffine = ArrayList<AffineForm?>()
    private val intConstCcCache = HashMap<BigInt, Int>()
    private val realConstCcCache = HashMap<BigFraction, Int>()
    private val ccNodeToIntVar = MutableIntIntMap()
    private val ccNodeToRealVar = MutableIntIntMap()
    private val ccNodeToTermId = MutableIntIntMap()
    private lateinit var boolConstTrueTerm: SmtTerm
    private lateinit var boolConstFalseTerm: SmtTerm

    private val functionSymbols = ArrayList<FunctionEntry>()
    private val functionApps = HashMap<Int, ArrayList<Pair<List<SmtTerm>, SmtTerm>>>()
    private val arraySelectEntries = ArrayList<SmtArraySelectEntry>()
    private val arrayStoreEntries = ArrayList<SmtArrayStoreEntry>()

    // Scope stack: index 0 is root (activationLit = -1); depth d >= 1 has a dedicated activation literal.
    private val scopes = ArrayList<ScopeFrame>()

    /** Current assertion scope depth (`0` at root). */
    val scopeDepth: Int get() = scopes.size - 1

    /** Number of learned clauses currently retained in the underlying [SearchSession]. */
    val learnedClauseCount: Int get() = search.learnedClauseCount

    init {
        initEngine()
    }

    private fun initEngine() {
        cc = CongruenceClosureComponent()
        lira = IncrementalLiraComponent()
        sharer = EqualitySharingComponent(cc, lira)
        boolDomain = BoolDomainComponent(cc)

        sortIds.clear()
        idToSort.clear()
        boolSortId = internSortId(SmtTermSort.Bool)
        intSortId = internSortId(SmtTermSort.Int)
        realSortId = internSortId(SmtTermSort.Real)

        ccTrue = cc.addConstant(boolSortId)
        ccFalse = cc.addConstant(boolSortId)
        cc.markDistinctConstant(ccTrue, BOOL_DISTINCT_GROUP)
        cc.markDistinctConstant(ccFalse, BOOL_DISTINCT_GROUP)
        boolDomain.configure(ccTrue, ccFalse)

        arrays = ArrayTheoryComponent(
            cc = cc,
            equalityLiteralProvider = { ctx, a, b -> sharer.equalityLiteral(ctx, a, b) },
            onNewTerm = { ccNode, sortId -> onDynamicTheoryTerm(ccNode, sortId) },
        )

        search = SearchSession(
            components = listOf(cc, lira, sharer, arrays, boolDomain),
            cancellation = combinedControl,
            atoms = SearchAtomRegistry(0),
        )
        check(search.initialize() is ComponentResult.Consistent) { "failed to initialize SMT search session" }

        allocatedBoolCount = 0
        rootUnsat = false
        trueLit = allocateBoolLit()
        addPermanentClause(intArrayOf(trueLit))

        termSorts.clear()
        termBoolLit.clear()
        termCcNode.clear()
        termAffine.clear()
        intConstCcCache.clear()
        realConstCcCache.clear()
        ccNodeToIntVar.clear()
        ccNodeToRealVar.clear()
        ccNodeToTermId.clear()
        functionSymbols.clear()
        functionApps.clear()
        arraySelectEntries.clear()
        arrayStoreEntries.clear()

        boolConstTrueTerm = registerTerm(SmtTermSort.Bool, boolLit = trueLit, ccNode = ccTrue, affine = null)
        boolConstFalseTerm = registerTerm(SmtTermSort.Bool, boolLit = trueLit xor 1, ccNode = ccFalse, affine = null)

        scopes.clear()
        scopes.add(ScopeFrame(activationLit = -1))
    }

    /** Push [levels] new assertion scopes onto the incremental stack. */
    fun push(levels: Int = 1) {
        checkOpen()
        require(levels >= 0) { "push count must be non-negative" }
        repeat(levels) {
            val actLit = allocateBoolLit()
            scopes.add(ScopeFrame(activationLit = actLit))
        }
    }

    /**
     * Pop [levels] assertion scopes from the incremental stack.
     *
     * Permanently falsifies popped scope activation literals at root while retaining all Tseitin
     * definitions, theory atoms, pure theory lemmas, and base-level learned clauses.
     */
    fun pop(levels: Int = 1) {
        checkOpen()
        require(levels in 0..scopeDepth) { "pop $levels exceeds current scope depth $scopeDepth" }
        repeat(levels) {
            val frame = scopes.removeAt(scopes.lastIndex)
            if (frame.activationLit >= 0) {
                addPermanentClause(intArrayOf(frame.activationLit xor 1))
            }
            for (named in frame.namedAssertions) {
                addPermanentClause(intArrayOf(named.activationLit xor 1))
            }
        }
    }

    /** Clear all declarations, terms, scopes, and assertions and start a fresh solver state. */
    fun reset() {
        checkOpen()
        lira.close()
        initEngine()
    }

    /** Declare a fresh uninterpreted constant of [sort]. */
    fun declareConst(name: String, sort: SmtTermSort): SmtTerm {
        checkOpen()
        val sortId = internSortId(sort)
        return when (sort) {
            SmtTermSort.Bool -> {
                val lit = allocateBoolLit()
                registerTerm(sort, boolLit = lit, ccNode = -1, affine = null)
            }

            SmtTermSort.Int -> {
                val v = lira.addIntVariable()
                registerTerm(sort, boolLit = -1, ccNode = -1, affine = AffineForm.singleInt(v))
            }

            SmtTermSort.Real -> {
                val v = lira.addRealVariable()
                registerTerm(sort, boolLit = -1, ccNode = -1, affine = AffineForm.singleReal(v))
            }

            is SmtTermSort.Uninterpreted, is SmtTermSort.Array -> {
                val node = cc.addConstant(sortId)
                registerTerm(sort, boolLit = -1, ccNode = node, affine = null)
            }
        }
    }

    /** Declare a fresh uninterpreted function symbol. */
    fun declareFun(
        name: String,
        parameterSorts: List<SmtTermSort>,
        resultSort: SmtTermSort,
    ): SmtFunctionSymbol {
        checkOpen()
        parameterSorts.forEach(::internSortId)
        val resultSortId = internSortId(resultSort)
        val id = functionSymbols.size
        val ccSymbol = if (parameterSorts.isEmpty()) cc.addConstant(resultSortId) else cc.addFunctionSymbol()
        val symbol = SmtFunctionSymbol(id, name, parameterSorts.toList(), resultSort)
        functionSymbols.add(FunctionEntry(symbol, ccSymbol))
        return symbol
    }

    /** Return a constant `Bool` term for [value]. */
    fun boolConst(value: Boolean): SmtTerm {
        checkOpen()
        return if (value) boolConstTrueTerm else boolConstFalseTerm
    }

    /** Return a constant `Int` term for [value]. */
    fun intConst(value: BigInt): SmtTerm {
        checkOpen()
        return registerTerm(
            SmtTermSort.Int,
            boolLit = -1,
            ccNode = -1,
            affine = AffineForm.constant(BigFraction.of(value, BIG_ONE), isReal = false),
        )
    }

    /** Return a constant `Int` term for [value]. */
    fun intConst(value: Long): SmtTerm = intConst(bigIntOf(value))

    /** Return a constant `Real` term for [value]. */
    fun realConst(value: BigFraction): SmtTerm {
        checkOpen()
        return registerTerm(
            SmtTermSort.Real,
            boolLit = -1,
            ccNode = -1,
            affine = AffineForm.constant(value, isReal = true),
        )
    }

    /** Return a constant `Real` term for [value]. */
    fun realConst(value: Long): SmtTerm = realConst(BigFraction.of(value, 1L))

    /** Apply uninterpreted function [symbol] to [args]. */
    fun apply(symbol: SmtFunctionSymbol, args: List<SmtTerm>): SmtTerm {
        checkOpen()
        require(symbol.id in functionSymbols.indices) { "unknown function symbol ${symbol.name}" }
        val entry = functionSymbols[symbol.id]
        require(args.size == symbol.parameterSorts.size) {
            "symbol ${symbol.name} expects ${symbol.parameterSorts.size} arguments, got ${args.size}"
        }
        for (i in args.indices) {
            require(args[i].sort == symbol.parameterSorts[i]) {
                "argument $i of ${symbol.name} expects ${symbol.parameterSorts[i]}, got ${args[i].sort}"
            }
        }
        val ccArgs = IntArray(args.size) { ensureCcNode(args[it]) }
        val resultSortId = internSortId(symbol.resultSort)
        val ccNode = if (ccArgs.isEmpty()) {
            entry.ccSymbol
        } else {
            cc.addApplication(entry.ccSymbol, ccArgs, resultSortId)
        }
        val term = wrapCcTerm(ccNode, symbol.resultSort)
        functionApps.getOrPut(symbol.id) { ArrayList() }.add(args.toList() to term)
        return term
    }

    /** Boolean negation. */
    fun not(arg: SmtTerm): SmtTerm {
        checkOpen()
        require(arg.sort == SmtTermSort.Bool) { "not expects Bool, got ${arg.sort}" }
        val lit = termBoolLit[arg.id]
        return registerTerm(SmtTermSort.Bool, boolLit = lit xor 1, ccNode = -1, affine = null)
    }

    /** Boolean conjunction. */
    fun and(args: List<SmtTerm>): SmtTerm {
        checkOpen()
        if (args.isEmpty()) return boolConst(true)
        if (args.size == 1) {
            require(args[0].sort == SmtTermSort.Bool) { "and expects Bool" }
            return args[0]
        }
        val lits = IntArray(args.size) { idx ->
            require(args[idx].sort == SmtTermSort.Bool) { "and expects Bool" }
            termBoolLit[args[idx].id]
        }
        val gate = allocateBoolLit()
        for (lit in lits) {
            addPermanentClause(intArrayOf(gate xor 1, lit))
        }
        val reverse = IntArray(lits.size + 1)
        for (i in lits.indices) reverse[i] = lits[i] xor 1
        reverse[lits.size] = gate
        addPermanentClause(reverse)
        return registerTerm(SmtTermSort.Bool, boolLit = gate, ccNode = -1, affine = null)
    }

    /** Boolean disjunction. */
    fun or(args: List<SmtTerm>): SmtTerm {
        checkOpen()
        if (args.isEmpty()) return boolConst(false)
        if (args.size == 1) {
            require(args[0].sort == SmtTermSort.Bool) { "or expects Bool" }
            return args[0]
        }
        val lits = IntArray(args.size) { idx ->
            require(args[idx].sort == SmtTermSort.Bool) { "or expects Bool" }
            termBoolLit[args[idx].id]
        }
        val gate = allocateBoolLit()
        for (lit in lits) {
            addPermanentClause(intArrayOf(gate, lit xor 1))
        }
        val forward = IntArray(lits.size + 1)
        for (i in lits.indices) forward[i] = lits[i]
        forward[lits.size] = gate xor 1
        addPermanentClause(forward)
        return registerTerm(SmtTermSort.Bool, boolLit = gate, ccNode = -1, affine = null)
    }

    /** Boolean exclusive disjunction. */
    fun xor(lhs: SmtTerm, rhs: SmtTerm): SmtTerm {
        checkOpen()
        require(lhs.sort == SmtTermSort.Bool && rhs.sort == SmtTermSort.Bool) { "xor expects Bool" }
        val a = termBoolLit[lhs.id]
        val b = termBoolLit[rhs.id]
        val gate = allocateBoolLit()
        addPermanentClause(intArrayOf(gate xor 1, a, b))
        addPermanentClause(intArrayOf(gate xor 1, a xor 1, b xor 1))
        addPermanentClause(intArrayOf(gate, a xor 1, b))
        addPermanentClause(intArrayOf(gate, a, b xor 1))
        return registerTerm(SmtTermSort.Bool, boolLit = gate, ccNode = -1, affine = null)
    }

    /** Boolean implication `lhs => rhs`. */
    fun implies(lhs: SmtTerm, rhs: SmtTerm): SmtTerm = or(listOf(not(lhs), rhs))

    /** Polymorphic if-then-else over any supported sort. */
    fun ite(condition: SmtTerm, thenBranch: SmtTerm, elseBranch: SmtTerm): SmtTerm {
        checkOpen()
        require(condition.sort == SmtTermSort.Bool) { "ite condition must be Bool" }
        require(thenBranch.sort == elseBranch.sort) {
            "ite branch sorts differ: ${thenBranch.sort} vs ${elseBranch.sort}"
        }
        if (thenBranch.id == elseBranch.id) return thenBranch
        val c = termBoolLit[condition.id]
        if (thenBranch.sort == SmtTermSort.Bool) {
            val t = termBoolLit[thenBranch.id]
            val e = termBoolLit[elseBranch.id]
            val gate = allocateBoolLit()
            addPermanentClause(intArrayOf(c xor 1, t xor 1, gate))
            addPermanentClause(intArrayOf(c xor 1, t, gate xor 1))
            addPermanentClause(intArrayOf(c, e xor 1, gate))
            addPermanentClause(intArrayOf(c, e, gate xor 1))
            return registerTerm(SmtTermSort.Bool, boolLit = gate, ccNode = -1, affine = null)
        }
        val result = declareConst(".ite.${termSorts.size}", thenBranch.sort)
        val eqThen = termBoolLit[eq(result, thenBranch).id]
        val eqElse = termBoolLit[eq(result, elseBranch).id]
        addPermanentClause(intArrayOf(c xor 1, eqThen))
        addPermanentClause(intArrayOf(c, eqElse))
        return result
    }

    /** Polymorphic equality `lhs = rhs`. */
    fun eq(lhs: SmtTerm, rhs: SmtTerm): SmtTerm {
        checkOpen()
        require(lhs.sort == rhs.sort) { "equality sorts differ: ${lhs.sort} vs ${rhs.sort}" }
        if (lhs.id == rhs.id) return boolConst(true)
        return when (lhs.sort) {
            SmtTermSort.Bool -> not(xor(lhs, rhs))

            SmtTermSort.Int, SmtTermSort.Real -> {
                val ccA = termCcNode[lhs.id]
                val ccB = termCcNode[rhs.id]
                if (ccA >= 0 && ccB >= 0) {
                    val lit = sharer.equalityLiteral(search, ccA, ccB)
                        ?: error("failed to allocate shared arithmetic equality literal")
                    syncAllocatedBools(lit)
                    registerTerm(SmtTermSort.Bool, boolLit = lit, ccNode = -1, affine = null)
                } else {
                    val diff = requireNotNull(termAffine[lhs.id]) - requireNotNull(termAffine[rhs.id])
                    if (diff.terms.isEmpty()) {
                        boolConst(diff.constant == BigFraction.ZERO)
                    } else {
                        val lit = lira.equalityLiteral(search, diff.toBoundTerms(), diff.constant.negated())
                            ?: error("failed to allocate linear equality literal")
                        syncAllocatedBools(lit)
                        registerTerm(SmtTermSort.Bool, boolLit = lit, ccNode = -1, affine = null)
                    }
                }
            }

            is SmtTermSort.Uninterpreted, is SmtTermSort.Array -> {
                val ccA = ensureCcNode(lhs)
                val ccB = ensureCcNode(rhs)
                val lit = cc.equalityLiteral(search, ccA, ccB)
                    ?: error("failed to allocate EUF equality literal")
                syncAllocatedBools(lit)
                registerTerm(SmtTermSort.Bool, boolLit = lit, ccNode = -1, affine = null)
            }
        }
    }

    /** Pairwise distinctness over two or more terms of the same sort. */
    fun distinct(args: List<SmtTerm>): SmtTerm {
        checkOpen()
        if (args.size <= 1) return boolConst(true)
        val sort = args[0].sort
        for (arg in args) require(arg.sort == sort) { "distinct sorts differ: $sort vs ${arg.sort}" }
        if (sort == SmtTermSort.Bool && args.size > 2) return boolConst(false)
        if (args.size == 2) return not(eq(args[0], args[1]))
        val pairs = ArrayList<SmtTerm>(args.size * (args.size - 1) / 2)
        for (i in args.indices) {
            for (j in i + 1 until args.size) {
                pairs.add(not(eq(args[i], args[j])))
            }
        }
        return and(pairs)
    }

    /** Exact linear addition over `Int` or `Real` terms. */
    fun add(args: List<SmtTerm>): SmtTerm {
        checkOpen()
        require(args.isNotEmpty()) { "add requires at least one argument" }
        val sort = args[0].sort
        require(sort == SmtTermSort.Int || sort == SmtTermSort.Real) { "add expects Int or Real, got $sort" }
        var acc = requireNotNull(termAffine[args[0].id])
        for (i in 1 until args.size) {
            require(args[i].sort == sort) { "add argument sorts differ" }
            acc += requireNotNull(termAffine[args[i].id])
        }
        return registerTerm(sort, boolLit = -1, ccNode = -1, affine = acc)
    }

    /** Exact linear subtraction `lhs - rhs`. */
    fun sub(lhs: SmtTerm, rhs: SmtTerm): SmtTerm {
        checkOpen()
        require(lhs.sort == rhs.sort && (lhs.sort == SmtTermSort.Int || lhs.sort == SmtTermSort.Real)) {
            "sub expects matching Int or Real terms"
        }
        val diff = requireNotNull(termAffine[lhs.id]) - requireNotNull(termAffine[rhs.id])
        return registerTerm(lhs.sort, boolLit = -1, ccNode = -1, affine = diff)
    }

    /** Exact arithmetic negation `-arg`. */
    fun neg(arg: SmtTerm): SmtTerm {
        checkOpen()
        require(arg.sort == SmtTermSort.Int || arg.sort == SmtTermSort.Real) { "neg expects Int or Real" }
        val negated = requireNotNull(termAffine[arg.id]).scale(BigFraction.MINUS_ONE)
        return registerTerm(arg.sort, boolLit = -1, ccNode = -1, affine = negated)
    }

    /** Exact constant-integer scaling `coefficient * term`. */
    fun mul(coefficient: BigInt, term: SmtTerm): SmtTerm {
        checkOpen()
        require(term.sort == SmtTermSort.Int) { "integer mul expects Int term, got ${term.sort}" }
        val scaled = requireNotNull(termAffine[term.id]).scale(BigFraction.of(coefficient, BIG_ONE))
        return registerTerm(SmtTermSort.Int, boolLit = -1, ccNode = -1, affine = scaled)
    }

    /** Exact constant-rational scaling `coefficient * term`. */
    fun mul(coefficient: BigFraction, term: SmtTerm): SmtTerm {
        checkOpen()
        require(term.sort == SmtTermSort.Real) { "real mul expects Real term, got ${term.sort}" }
        val scaled = requireNotNull(termAffine[term.id]).scale(coefficient)
        return registerTerm(SmtTermSort.Real, boolLit = -1, ccNode = -1, affine = scaled)
    }

    /** Exact integer-to-real conversion `to_real(intTerm)`. */
    fun toReal(intTerm: SmtTerm): SmtTerm {
        checkOpen()
        require(intTerm.sort == SmtTermSort.Int) { "toReal expects Int term, got ${intTerm.sort}" }
        val affine = requireNotNull(termAffine[intTerm.id]).asReal()
        return registerTerm(SmtTermSort.Real, boolLit = -1, ccNode = -1, affine = affine)
    }

    /** Linear inequality `lhs <= rhs`. */
    fun le(lhs: SmtTerm, rhs: SmtTerm): SmtTerm = linearCompare(lhs, rhs, strict = false)

    /** Strict linear inequality `lhs < rhs`. */
    fun lt(lhs: SmtTerm, rhs: SmtTerm): SmtTerm = linearCompare(lhs, rhs, strict = true)

    /** Linear inequality `lhs >= rhs`. */
    fun ge(lhs: SmtTerm, rhs: SmtTerm): SmtTerm = linearCompare(rhs, lhs, strict = false)

    /** Strict linear inequality `lhs > rhs`. */
    fun gt(lhs: SmtTerm, rhs: SmtTerm): SmtTerm = linearCompare(rhs, lhs, strict = true)

    /** Extensional array read `select(array, index)`. */
    fun select(array: SmtTerm, index: SmtTerm): SmtTerm {
        checkOpen()
        val arraySort = array.sort as? SmtTermSort.Array
            ?: error("select expects Array sort, got ${array.sort}")
        require(index.sort == arraySort.index) {
            "select index sort mismatch: expected ${arraySort.index}, got ${index.sort}"
        }
        internSortId(arraySort)
        val arrNode = ensureCcNode(array)
        val idxNode = ensureCcNode(index)
        val ccNode = arrays.addSelect(arrNode, idxNode)
        val term = wrapCcTerm(ccNode, arraySort.element)
        arraySelectEntries.add(SmtArraySelectEntry(result = term, array = array, index = index))
        return term
    }

    /** Extensional array update `store(array, index, value)`. */
    fun store(array: SmtTerm, index: SmtTerm, value: SmtTerm): SmtTerm {
        checkOpen()
        val arraySort = array.sort as? SmtTermSort.Array
            ?: error("store expects Array sort, got ${array.sort}")
        require(index.sort == arraySort.index) {
            "store index sort mismatch: expected ${arraySort.index}, got ${index.sort}"
        }
        require(value.sort == arraySort.element) {
            "store value sort mismatch: expected ${arraySort.element}, got ${value.sort}"
        }
        internSortId(arraySort)
        val arrNode = ensureCcNode(array)
        val idxNode = ensureCcNode(index)
        val valNode = ensureCcNode(value)
        val ccNode = arrays.addStore(arrNode, idxNode, valNode)
        val term = wrapCcTerm(ccNode, arraySort)
        arrayStoreEntries.add(SmtArrayStoreEntry(result = term, base = array, index = index, value = value))
        return term
    }

    /**
     * Assert [formula] in the current scope frame.
     *
     * When [name] is non-null, the assertion is guarded by a dedicated named-assertion activation
     * Boolean so unsatisfiable queries report participating names in
     * [SmtTermCheckResult.Unsatisfiable.unsatCore].
     */
    fun assertFormula(formula: SmtTerm, name: String? = null) {
        checkOpen()
        require(formula.sort == SmtTermSort.Bool) { "assertFormula expects Bool, got ${formula.sort}" }
        val lit = termBoolLit[formula.id]
        val frame = scopes.last()
        val actLit = frame.activationLit
        if (name != null) {
            val nameLit = allocateBoolLit()
            frame.namedAssertions.add(NamedAssertion(name, nameLit))
            if (actLit >= 0) {
                addPermanentClause(intArrayOf(actLit xor 1, nameLit xor 1, lit))
            } else {
                addPermanentClause(intArrayOf(nameLit xor 1, lit))
            }
        } else {
            if (actLit >= 0) {
                addPermanentClause(intArrayOf(actLit xor 1, lit))
            } else {
                addPermanentClause(intArrayOf(lit))
            }
        }
    }

    /**
     * Check satisfiability of all active scopes under temporary Boolean [assumptions].
     *
     * @param assumptions Optional temporary Boolean formulas assumed only for this query.
     * @param queryCancellation Optional per-query cancellation control combined with the session control.
     * @param maxDecisions Optional per-query decision budget (`Long.MAX_VALUE` for unlimited).
     * @param workLimit Optional deterministic per-query work limit (`0L` for unlimited).
     * @param minimizeCore Whether to minimize the extracted assumption core on unsatisfiability.
     * @param nodeBudget Optional shared or per-query [NodeBudget] charging each search decision.
     */
    fun checkSat(
        assumptions: List<SmtTerm> = emptyList(),
        queryCancellation: ExecutionControl = ExecutionControl.Never,
        maxDecisions: Long = Long.MAX_VALUE,
        workLimit: Long = 0L,
        minimizeCore: Boolean = true,
        nodeBudget: NodeBudget? = null,
    ): SmtTermCheckResult {
        checkOpen()
        for (assumption in assumptions) {
            require(assumption.sort == SmtTermSort.Bool) { "assumption expects Bool, got ${assumption.sort}" }
        }
        if (rootUnsat) {
            return SmtTermCheckResult.Unsatisfiable(emptyList(), emptyList())
        }
        queryStop = queryCancellation
        queryWorkLimit = workLimit
        queryWorkUsed = 0L
        try {
            val activeLits = IntArrayList()
            val namedLitToName = HashMap<Int, String>()
            val assumptionLitToIndex = MutableIntIntMap()
            for (frame in scopes) {
                if (frame.activationLit >= 0) activeLits.add(frame.activationLit)
                for (named in frame.namedAssertions) {
                    activeLits.add(named.activationLit)
                    namedLitToName[named.activationLit] = named.name
                }
            }
            for (idx in assumptions.indices) {
                val lit = termBoolLit[assumptions[idx].id]
                if (assumptionLitToIndex.getOrDefault(lit, -1) < 0) {
                    assumptionLitToIndex.put(lit, idx)
                    activeLits.add(lit)
                }
            }

            var capturedModel: SmtTermModel? = null
            val observer = object : SearchRunObserver {
                override fun onModel(model: AssembledSearchModel) {
                    capturedModel = captureModelSnapshot()
                }
            }

            val decisionBudget = nodeBudget?.let { budget ->
                SearchDecisionBudget {
                    val available = !budget.allowance.exhausted()
                    budget.allowance.spend()
                    available
                }
            } ?: SearchDecisionBudget.Unlimited
            val effectiveMaxDecisions = minOf(maxDecisions, nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE)

            val result = search.solveWithAssumptions(
                assumptions = activeLits.toIntArray(),
                numBoolVars = 0,
                params = SearchSolveParams(maxDecisions = effectiveMaxDecisions),
                observer = observer,
                decisionBudget = decisionBudget,
            )
            return when (result) {
                is AssumptionSearchResult.Satisfied -> {
                    val model = capturedModel ?: error("model observer did not capture satisfying leaf")
                    SmtTermCheckResult.Satisfiable(model)
                }

                is AssumptionSearchResult.Unsatisfiable -> {
                    val finalCore = if (minimizeCore) {
                        minimizeAssumptionCore(
                            initialCore = result.unsatCore,
                            scopeActivationLits = scopeActivationSet(scopes),
                            maxDecisions = effectiveMaxDecisions,
                            decisionBudget = decisionBudget,
                        )
                    } else {
                        result.unsatCore
                    }
                    val coreNames = ArrayList<String>()
                    val coreAssumptions = ArrayList<Int>()
                    val seenNames = HashSet<String>()
                    val seenAssumptionIndices = IntHashSet()
                    for (lit in finalCore) {
                        namedLitToName[lit]?.let { label ->
                            if (seenNames.add(label)) coreNames.add(label)
                        }
                        val aIdx = assumptionLitToIndex.getOrDefault(lit, -1)
                        if (aIdx >= 0 && seenAssumptionIndices.add(aIdx)) {
                            coreAssumptions.add(aIdx)
                        }
                    }
                    coreAssumptions.sort()
                    SmtTermCheckResult.Unsatisfiable(coreNames, coreAssumptions)
                }

                AssumptionSearchResult.Indeterminate -> {
                    val reason = when {
                        nodeBudget?.exhausted() == true || search.decisionBudgetExhausted() -> "node limit"
                        cancellation() || queryStop() -> "interrupted"
                        workLimit > 0L && queryWorkUsed >= workLimit -> "resource limit"
                        else -> "incomplete"
                    }
                    SmtTermCheckResult.Unknown(reason)
                }
            }
        } finally {
            queryStop = ExecutionControl.Never
            queryWorkLimit = 0L
            queryWorkUsed = 0L
        }
    }

    override fun close() {
        if (closed) return
        closed = true
        lira.close()
    }

    private fun checkOpen() {
        check(!closed) { "SMT term session is closed" }
    }

    private fun scopeActivationSet(frames: List<ScopeFrame>): IntHashSet {
        val set = IntHashSet()
        for (frame in frames) {
            if (frame.activationLit >= 0) set.add(frame.activationLit)
        }
        return set
    }

    // Deletion-based core minimization over the small CDCL(T) core while keeping active scope guards fixed.
    private fun minimizeAssumptionCore(
        initialCore: IntArray,
        scopeActivationLits: IntHashSet,
        maxDecisions: Long,
        decisionBudget: SearchDecisionBudget,
    ): IntArray {
        val current = ArrayList<Int>(initialCore.size)
        for (lit in initialCore) current.add(lit)
        var userCount = 0
        for (lit in current) if (lit !in scopeActivationLits) userCount++
        if (userCount <= 1) return initialCore

        var index = 0
        while (index < current.size && !combinedControl()) {
            val candidate = current[index]
            if (candidate in scopeActivationLits) {
                index++
                continue
            }
            val probe = IntArray(current.size - 1)
            var write = 0
            for (i in current.indices) {
                if (i != index) probe[write++] = current[i]
            }
            val verdict = search.solveWithAssumptions(
                assumptions = probe,
                numBoolVars = 0,
                params = SearchSolveParams(maxDecisions = maxDecisions),
                decisionBudget = decisionBudget,
            )
            if (verdict is AssumptionSearchResult.Unsatisfiable) {
                val kept = IntHashSet()
                for (lit in verdict.unsatCore) kept.add(lit)
                // Always retain scope guards needed by the returned sub-core.
                current.retainAll { it in kept }
                index = 0
            } else {
                index++
            }
        }
        return IntArray(current.size) { current[it] }
    }

    private fun allocateBoolLit(): Int {
        val variable = search.allocateBoolean() ?: error("failed to allocate dynamic Boolean variable")
        if (variable + 1 > allocatedBoolCount) allocatedBoolCount = variable + 1
        return variable shl 1
    }

    private fun syncAllocatedBools(literal: Int) {
        val variable = literal ushr 1
        if (variable + 1 > allocatedBoolCount) allocatedBoolCount = variable + 1
    }

    private fun addPermanentClause(literals: IntArray) {
        if (rootUnsat) return
        when (search.addLemma(SearchExplanation(literals))) {
            ComponentResult.Consistent -> Unit
            is ComponentResult.Conflict -> rootUnsat = true
            ComponentResult.Indeterminate -> Unit
        }
    }

    private fun internSortId(sort: SmtTermSort): Int {
        sortIds[sort]?.let { return it }
        val id = idToSort.size
        sortIds[sort] = id
        idToSort.add(sort)
        if (sort is SmtTermSort.Array) {
            val idxId = internSortId(sort.index)
            val elemId = internSortId(sort.element)
            arrays.registerArraySort(id, idxId, elemId)
        }
        return id
    }

    private fun registerTerm(
        sort: SmtTermSort,
        boolLit: Int,
        ccNode: Int,
        affine: AffineForm?,
    ): SmtTerm {
        val id = termSorts.size
        termSorts.add(sort)
        termBoolLit.add(boolLit)
        termCcNode.add(ccNode)
        termAffine.add(affine)
        if (ccNode >= 0 && ccNodeToTermId.getOrDefault(ccNode, -1) < 0) {
            ccNodeToTermId.put(ccNode, id)
        }
        return SmtTerm(id, sort)
    }

    private fun ensureCcNode(term: SmtTerm): Int {
        val existing = termCcNode[term.id]
        if (existing >= 0) return existing
        val node = when (term.sort) {
            SmtTermSort.Bool -> {
                val lit = termBoolLit[term.id]
                if (lit == trueLit) {
                    ccTrue
                } else if (lit == (trueLit xor 1)) {
                    ccFalse
                } else {
                    val created = cc.addConstant(boolSortId)
                    linkBoolCcNode(created, lit)
                    created
                }
            }

            SmtTermSort.Int -> {
                val affine = requireNotNull(termAffine[term.id])
                if (affine.terms.isEmpty() && affine.constant.isInteger) {
                    intConstCcCache.getOrPut(affine.constant.num) {
                        val v = lira.addIntVariable(lower = affine.constant.num, upper = affine.constant.num)
                        val created = cc.addConstant(intSortId)
                        ccNodeToIntVar.put(created, v)
                        sharer.shareIntTerm(created, v)
                        created
                    }
                } else {
                    val v = materializeAffineVar(affine, isReal = false)
                    val created = cc.addConstant(intSortId)
                    ccNodeToIntVar.put(created, v)
                    sharer.shareIntTerm(created, v)
                    created
                }
            }

            SmtTermSort.Real -> {
                val affine = requireNotNull(termAffine[term.id])
                if (affine.terms.isEmpty()) {
                    realConstCcCache.getOrPut(affine.constant) {
                        val v = lira.addRealVariable(lower = affine.constant, upper = affine.constant)
                        val created = cc.addConstant(realSortId)
                        ccNodeToRealVar.put(created, v)
                        sharer.shareRealTerm(created, v)
                        created
                    }
                } else {
                    val v = materializeAffineVar(affine, isReal = true)
                    val created = cc.addConstant(realSortId)
                    ccNodeToRealVar.put(created, v)
                    sharer.shareRealTerm(created, v)
                    created
                }
            }

            is SmtTermSort.Uninterpreted, is SmtTermSort.Array -> {
                error("uninterpreted or array term ${term.id} is missing its congruence node")
            }
        }
        termCcNode[term.id] = node
        if (ccNodeToTermId.getOrDefault(node, -1) < 0) ccNodeToTermId.put(node, term.id)
        return node
    }

    private fun wrapCcTerm(ccNode: Int, sort: SmtTermSort): SmtTerm {
        val cachedId = ccNodeToTermId.getOrDefault(ccNode, -1)
        if (cachedId >= 0 && termSorts[cachedId] == sort) return SmtTerm(cachedId, sort)
        return when (sort) {
            SmtTermSort.Bool -> {
                val existingLit = boolDomain.boolLitOf(ccNode)
                val lit = if (existingLit >= 0) {
                    existingLit
                } else {
                    allocateBoolLit().also { linkBoolCcNode(ccNode, it) }
                }
                registerTerm(sort, boolLit = lit, ccNode = ccNode, affine = null)
            }

            SmtTermSort.Int -> {
                val existingVar = sharerIntVarOrAllocate(ccNode)
                registerTerm(sort, boolLit = -1, ccNode = ccNode, affine = AffineForm.singleInt(existingVar))
            }

            SmtTermSort.Real -> {
                val existingVar = sharerRealVarOrAllocate(ccNode)
                registerTerm(sort, boolLit = -1, ccNode = ccNode, affine = AffineForm.singleReal(existingVar))
            }

            is SmtTermSort.Uninterpreted, is SmtTermSort.Array -> {
                registerTerm(sort, boolLit = -1, ccNode = ccNode, affine = null)
            }
        }
    }

    private fun sharerIntVarOrAllocate(ccNode: Int): Int {
        val existing = ccNodeToIntVar.getOrDefault(ccNode, -1)
        if (existing >= 0) return existing
        val v = lira.addIntVariable()
        ccNodeToIntVar.put(ccNode, v)
        sharer.shareIntTerm(ccNode, v)
        return v
    }

    private fun sharerRealVarOrAllocate(ccNode: Int): Int {
        val existing = ccNodeToRealVar.getOrDefault(ccNode, -1)
        if (existing >= 0) return existing
        val v = lira.addRealVariable()
        ccNodeToRealVar.put(ccNode, v)
        sharer.shareRealTerm(ccNode, v)
        return v
    }

    private fun onDynamicTheoryTerm(ccNode: Int, sortId: Int) {
        when (sortId) {
            intSortId -> sharerIntVarOrAllocate(ccNode)
            realSortId -> sharerRealVarOrAllocate(ccNode)
            boolSortId -> {
                if (boolDomain.boolLitOf(ccNode) < 0) {
                    val variable = search.allocateBoolean() ?: return
                    val lit = variable shl 1
                    syncAllocatedBools(lit)
                    linkBoolCcNode(ccNode, lit)
                }
            }
        }
    }

    private fun linkBoolCcNode(ccNode: Int, lit: Int) {
        cc.addEqualityLiteral(lit, ccNode, ccTrue, reified = true)
        cc.addEqualityLiteral(lit xor 1, ccNode, ccFalse, reified = true)
        boolDomain.register(ccNode, lit)
    }

    private fun materializeAffineVar(affine: AffineForm, isReal: Boolean): Int {
        if (affine.constant == BigFraction.ZERO && affine.terms.size == 1) {
            val (key, coeff) = affine.terms.entries.first()
            if (coeff == BigFraction.ONE && key.isReal == isReal) return key.varId
        }
        val fresh = if (isReal) lira.addRealVariable() else lira.addIntVariable()
        val terms = ArrayList<SourceBoundTerm>(affine.terms.size + 1)
        terms.add(
            SourceBoundTerm(
                if (isReal) SearchRealValue(fresh) else SearchIntValue(fresh),
                BigFraction.ONE,
            ),
        )
        for ((key, coeff) in affine.terms) {
            terms.add(
                SourceBoundTerm(
                    if (key.isReal) SearchRealValue(key.varId) else SearchIntValue(key.varId),
                    coeff.negated(),
                ),
            )
        }
        check(lira.addRow(terms, LinearOp.EQ, affine.constant)) { "failed to materialize affine definition row" }
        return fresh
    }

    private fun linearCompare(lhs: SmtTerm, rhs: SmtTerm, strict: Boolean): SmtTerm {
        checkOpen()
        require(lhs.sort == rhs.sort && (lhs.sort == SmtTermSort.Int || lhs.sort == SmtTermSort.Real)) {
            "linear comparison expects matching Int or Real terms"
        }
        val diff = requireNotNull(termAffine[lhs.id]) - requireNotNull(termAffine[rhs.id])
        if (diff.terms.isEmpty()) {
            val holds = if (strict) diff.constant < BigFraction.ZERO else diff.constant <= BigFraction.ZERO
            return boolConst(holds)
        }
        val lit = allocateBoolLit()
        val added = lira.addGuardedRow(
            literal = lit,
            terms = diff.toBoundTerms(),
            op = LinearOp.LE,
            rhs = diff.constant.negated(),
            strict = strict,
            reified = true,
        )
        check(added) { "failed to register guarded linear inequality" }
        return registerTerm(SmtTermSort.Bool, boolLit = lit, ccNode = -1, affine = null)
    }

    private fun captureModelSnapshot(): SmtTermModel {
        // Materialize any lazily introduced array selects/witnesses into SmtTerm handles for model synthesis.
        val allSelects = ArrayList<SmtArraySelectEntry>(arraySelectEntries.size)
        allSelects.addAll(arraySelectEntries)
        val existingSelectTerms = IntHashSet()
        for (entry in arraySelectEntries) existingSelectTerms.add(entry.result.id)
        for ((resNode, arrNode, idxNode) in arrays.selectsSnapshot()) {
            val arrSort = idToSort.getOrNull(cc.sortOf(arrNode)) as? SmtTermSort.Array ?: continue
            val resTerm = wrapCcTerm(resNode, arrSort.element)
            if (existingSelectTerms.add(resTerm.id)) {
                val arrTerm = wrapCcTerm(arrNode, arrSort)
                val idxTerm = wrapCcTerm(idxNode, arrSort.index)
                allSelects.add(SmtArraySelectEntry(result = resTerm, array = arrTerm, index = idxTerm))
            }
        }
        val totalBools = allocatedBoolCount
        val boolVals = BooleanArray(totalBools) { v -> search.boolValue(v) ?: false }
        val intVals = Array<BigInt?>(lira.intVarCount) { v -> lira.currentIntValue(v) ?: BIG_ZERO }
        val realVals = Array<BigFraction?>(lira.realVarCount) { v -> lira.currentRealValue(v) ?: BigFraction.ZERO }
        val ccSnap: CongruenceModel = cc.snapshotModel()
        val affineSnapshot = termAffine.toList()
        val evalAffine: (Int) -> BigFraction? = { termId ->
            affineSnapshot.getOrNull(termId)?.evaluate(intVals, realVals)
        }
        val appsCopy = HashMap<Int, List<Pair<List<SmtTerm>, SmtTerm>>>(functionApps.size * 2)
        for ((symId, list) in functionApps) appsCopy[symId] = list.toList()
        return SmtTermModel(
            boolValues = boolVals,
            termBoolLiteral = termBoolLit.toIntArray(),
            intValues = intVals,
            realValues = realVals,
            termCcNode = termCcNode.toIntArray(),
            termAffineEvaluator = evalAffine,
            congruence = ccSnap,
            functionApps = appsCopy,
            arraySelects = allSelects,
            arrayStores = arrayStoreEntries.toList(),
        )
    }

    private data class VarKey(val varId: Int, val isReal: Boolean)

    private class AffineForm(
        val terms: Map<VarKey, BigFraction>,
        val constant: BigFraction,
        val isReal: Boolean,
    ) {
        operator fun plus(other: AffineForm): AffineForm {
            val merged = LinkedHashMap<VarKey, BigFraction>(terms.size + other.terms.size)
            for ((k, v) in terms) merged[k] = v
            for ((k, v) in other.terms) {
                val sum = (merged[k] ?: BigFraction.ZERO) + v
                if (sum == BigFraction.ZERO) merged.remove(k) else merged[k] = sum
            }
            return AffineForm(merged, constant + other.constant, isReal || other.isReal)
        }

        operator fun minus(other: AffineForm): AffineForm = plus(other.scale(BigFraction.MINUS_ONE))

        fun scale(factor: BigFraction): AffineForm {
            if (factor == BigFraction.ZERO) return constant(BigFraction.ZERO, isReal)
            if (factor == BigFraction.ONE) return this
            val scaled = LinkedHashMap<VarKey, BigFraction>(terms.size)
            for ((k, v) in terms) {
                val prod = v * factor
                if (prod != BigFraction.ZERO) scaled[k] = prod
            }
            return AffineForm(scaled, constant * factor, isReal)
        }

        fun asReal(): AffineForm = AffineForm(terms, constant, isReal = true)

        fun toBoundTerms(): List<SourceBoundTerm> = terms.entries.map { (key, coeff) ->
            SourceBoundTerm(
                if (key.isReal) SearchRealValue(key.varId) else SearchIntValue(key.varId),
                coeff,
            )
        }

        fun evaluate(intValues: Array<BigInt?>, realValues: Array<BigFraction?>): BigFraction {
            var acc = constant
            for ((key, coeff) in terms) {
                val value = if (key.isReal) {
                    realValues.getOrNull(key.varId) ?: BigFraction.ZERO
                } else {
                    BigFraction.of(intValues.getOrNull(key.varId) ?: BIG_ZERO, BIG_ONE)
                }
                acc += coeff * value
            }
            return acc
        }

        companion object {
            fun constant(value: BigFraction, isReal: Boolean): AffineForm = AffineForm(emptyMap(), value, isReal)
            fun singleInt(varId: Int): AffineForm =
                AffineForm(mapOf(VarKey(varId, isReal = false) to BigFraction.ONE), BigFraction.ZERO, isReal = false)

            fun singleReal(varId: Int): AffineForm =
                AffineForm(mapOf(VarKey(varId, isReal = true) to BigFraction.ONE), BigFraction.ZERO, isReal = true)
        }
    }

    private data class FunctionEntry(val symbol: SmtFunctionSymbol, val ccSymbol: Int)
    private data class NamedAssertion(val name: String, val activationLit: Int)
    private class ScopeFrame(
        val activationLit: Int,
        val namedAssertions: ArrayList<NamedAssertion> = ArrayList(),
    )

    // Ensures every Bool-sorted congruence node belongs to either ccTrue or ccFalse before a leaf is accepted.
    private class BoolDomainComponent(
        private val cc: CongruenceClosureComponent,
    ) : SearchComponent,
        SearchBrancher,
        SearchBranchProposal {
        override val branchKind: SearchBranchKind get() = SearchBranchKind.Finite

        private var ccTrue = -1
        private var ccFalse = -1
        private val nodes = IntArrayList()
        private val lits = IntArrayList()
        private val nodeToLit = MutableIntIntMap()
        private var pendingSplit: List<SearchDecision>? = null

        fun configure(trueNode: Int, falseNode: Int) {
            ccTrue = trueNode
            ccFalse = falseNode
        }

        fun register(ccNode: Int, boolLit: Int) {
            if (nodeToLit.getOrDefault(ccNode, -1) >= 0) return
            nodeToLit.put(ccNode, boolLit)
            nodes.add(ccNode)
            lits.add(boolLit)
        }

        fun boolLitOf(ccNode: Int): Int = nodeToLit.getOrDefault(ccNode, -1)

        override fun retract(decisionLevel: Int) {
            pendingSplit = null
        }

        override fun nextBranch(context: SearchContext): List<SearchDecision>? {
            val split = pendingSplit ?: return null
            pendingSplit = null
            val lit = (split[0] as? SearchDecision.Bool)?.literal ?: return null
            if (context.boolValue(lit ushr 1) != null) return null
            return split
        }

        override fun check(context: SearchContext): ComponentCheck {
            for (i in 0 until nodes.size) {
                val node = nodes[i]
                if (cc.areEqual(node, ccTrue) || cc.areEqual(node, ccFalse)) continue
                val lit = lits[i]
                if (context.boolValue(lit ushr 1) == null) {
                    pendingSplit = listOf(SearchDecision.Bool(lit), SearchDecision.Bool(lit xor 1))
                    context.requestPropagation()
                    return ComponentCheck.Feasible
                }
            }
            return ComponentCheck.Feasible
        }
    }

    private companion object {
        const val BOOL_DISTINCT_GROUP = 0
    }
}
