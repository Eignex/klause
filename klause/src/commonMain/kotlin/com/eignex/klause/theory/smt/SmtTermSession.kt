package com.eignex.klause.theory.smt

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.AssumptionSearchResult
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.EmaSearchRestart
import com.eignex.klause.solver.search.HeuristicBooleanBranching
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchBranchProposal
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchDecisionBudget
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchLearnedConflict
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchRunObserver
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.theory.euf.ArrayTheoryComponent
import com.eignex.klause.theory.euf.CongruenceClosureComponent
import com.eignex.klause.theory.euf.CongruenceModel
import com.eignex.klause.theory.euf.DatatypeConstructorSpec
import com.eignex.klause.theory.euf.DatatypeModelSnapshot
import com.eignex.klause.theory.euf.DatatypeTheoryComponent
import com.eignex.klause.theory.euf.EqualitySharingComponent
import com.eignex.klause.theory.qflra.IncrementalLiraComponent
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.unboundStopControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.coroutines.cancellation.CancellationException

/**
 * Persistent incremental CDCL(T) SMT term session over ground uninterpreted functions, exact linear
 * integer/real arithmetic, extensional arrays, and algebraic datatypes.
 *
 * Uses one persistent [SearchSession] backed by [CongruenceClosureComponent],
 * [IncrementalLiraComponent], [EqualitySharingComponent], [ArrayTheoryComponent], and
 * [DatatypeTheoryComponent]. Scope frames (`push`/`pop`), named assertions, and
 * `checkSat(assumptions)` are unified around scope and assertion activation Booleans: popped scopes
 * are permanently falsified at root while Tseitin definitions, theory atoms, pure theory lemmas,
 * and base-level learned clauses survive `pop`.
 *
 * @param cancellation Session-wide cancellation and work-accounting control.
 */
class SmtTermSession(
    private val cancellation: ExecutionControl = ExecutionControl.Never,
) : AutoCloseable {
    private var queryStop: ExecutionControl = ExecutionControl.Never
    private var hasQueryStop: Boolean = false
    private var hasDistinctQueryStop: Boolean = false
    private var hasQueryAccounting: Boolean = false
    private val hasParentAccounting: Boolean = cancellation.accounting != null
    private var queryWorkLimit: Long = 0L
    private var queryWorkUsed: Long = 0L
    private var closed = false

    private val workMeter = WorkMeter { units ->
        if (hasParentAccounting) cancellation.charge(units)
        if (hasQueryAccounting) queryStop.charge(units)
        if (queryWorkLimit > 0L) queryWorkUsed += units
    }

    private val combinedControl = object : ExecutionControl() {
        override val accounting: WorkMeter?
            get() = if (hasParentAccounting || hasQueryAccounting || queryWorkLimit > 0L) workMeter else null

        override val workScheduled: Boolean
            get() = cancellation.workScheduled || (hasQueryStop && queryStop.workScheduled)

        override val stopPolling: StopPolling?
            get() {
                if (queryWorkLimit > 0L) return null
                if (hasQueryStop) {
                    val queryPolling = queryStop.stopPolling ?: return null
                    return if (cancellation === Never || cancellation.stopPolling != null) queryPolling else null
                }
                return cancellation.stopPolling
            }

        override fun isCancelled(): Boolean =
            (queryWorkLimit > 0L && queryWorkUsed >= queryWorkLimit) ||
                cancellation() ||
                (hasDistinctQueryStop && queryStop())
    }

    private lateinit var cc: CongruenceClosureComponent
    private lateinit var lira: IncrementalLiraComponent
    private lateinit var sharer: EqualitySharingComponent
    private lateinit var bvDomain: BitVectorDomainComponent
    private lateinit var arrays: ArrayTheoryComponent
    private lateinit var datatypes: DatatypeTheoryComponent
    private lateinit var boolDomain: BoolDomainComponent
    private lateinit var nonlinear: IncrementalNonlinearComponent
    private lateinit var lazyBv: IncrementalBitVectorOpComponent
    private lateinit var atoms: SearchAtomRegistry
    private lateinit var branching: HeuristicBooleanBranching
    private lateinit var search: SearchSession

    private var ccTrue = -1
    private var ccFalse = -1
    private var trueLit = -1
    private var allocatedBoolCount = 0
    private var emittedPermanentClauses = 0L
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
    private val termBits = ArrayList<IntArray?>()
    private val intConstCcCache = HashMap<BigInt, Int>()
    private val realConstCcCache = HashMap<BigFraction, Int>()
    private val bvConstCcCache = HashMap<String, Int>()
    private val ccNodeToIntVar = MutableIntIntMap()
    private val ccNodeToRealVar = MutableIntIntMap()
    private val ccNodeToTermId = MutableIntIntMap()
    private lateinit var boolConstTrueTerm: SmtTerm
    private lateinit var boolConstFalseTerm: SmtTerm

    private val functionSymbols = ArrayList<FunctionEntry>()
    private val functionApps = HashMap<Int, ArrayList<Pair<List<SmtTerm>, SmtTerm>>>()
    private val arraySelectEntries = ArrayList<SmtArraySelectEntry>()
    private val arrayStoreEntries = ArrayList<SmtArrayStoreEntry>()
    private val datatypeDeclarations = LinkedHashMap<Int, SmtDatatypeDeclaration>()
    private val datatypeSelectorEntries = ArrayList<SmtDatatypeSelectorEntry>()

    // Scope stack: index 0 is root (activationLit = -1); depth d >= 1 has a dedicated activation literal.
    private val scopes = ArrayList<ScopeFrame>()

    // Dynamic Bool and BitVector CC nodes whose Boolean literal allocation was interrupted by cancellation.
    private val pendingBoolCcNodes = IntArrayList()
    private val pendingBvCcNodes = IntArrayList()

    // Permanent clauses deferred because SearchSession.addLemma returned Indeterminate.
    private val pendingPermanentClauses = ArrayList<IntArray>()

    /** Current assertion scope depth (`0` at root). */
    val scopeDepth: Int get() = scopes.size - 1

    /** Number of learned clauses currently retained in the underlying [SearchSession]. */
    val learnedClauseCount: Int get() = search.learnedClauseCount

    internal val permanentClauseCount: Long get() = emittedPermanentClauses + lazyBv.blastedClauseCount

    internal var lastCheckDecisions: Long = 0L
        private set
    internal var lastCheckConflicts: Long = 0L
        private set
    internal var lastCheckRestarts: Long = 0L
        private set
    internal var lastCheckLearned: Long = 0L
        private set
    internal var lastCheckProbeExhausted: Boolean = false
        private set

    internal fun hasNonlinearProducts(): Boolean = nonlinear.hasProducts

    internal fun bothHaveCcNodes(lhs: SmtTerm, rhs: SmtTerm): Boolean =
        termCcNode[lhs.id] >= 0 && termCcNode[rhs.id] >= 0

    init {
        initEngine()
    }

    private fun initEngine() {
        cc = CongruenceClosureComponent()
        lira = IncrementalLiraComponent()
        sharer = EqualitySharingComponent(cc, lira)
        bvDomain = BitVectorDomainComponent(cc, ::syncAllocatedBools)
        boolDomain = BoolDomainComponent(cc)
        nonlinear = IncrementalNonlinearComponent(lira, ::syncAllocatedBools)
        lazyBv = IncrementalBitVectorOpComponent(::syncAllocatedBools)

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
            equalityLiteralProvider = { ctx, a, b -> equalityLiteralForCc(ctx, a, b) },
            onNewTerm = { ccNode, sortId -> onDynamicTheoryTerm(ccNode, sortId) },
        )
        datatypes = DatatypeTheoryComponent(
            cc = cc,
            equalityLiteralProvider = { ctx, a, b -> equalityLiteralForCc(ctx, a, b) },
            onNewTerm = { ccNode, sortId -> onDynamicTheoryTerm(ccNode, sortId) },
            isFiniteNonDatatypeSort = ::isFiniteSortId,
        ).also { it.attachArrays(arrays) }

        atoms = SearchAtomRegistry(0)
        branching = HeuristicBooleanBranching(atoms = atoms, prioritizeSourceBools = false)
        search = SearchComponentSet(
            listOf(cc, lira, sharer, bvDomain, arrays, datatypes, boolDomain, nonlinear, lazyBv),
        ).session(cancellation = combinedControl, atoms = atoms)
        when (search.initialize()) {
            ComponentResult.Consistent -> Unit
            ComponentResult.Indeterminate -> {
                if (combinedControl()) throw CancellationException("SMT session interrupted")
                error("failed to initialize SMT search session")
            }
            is ComponentResult.Conflict -> error("failed to initialize SMT search session")
        }

        allocatedBoolCount = 0
        emittedPermanentClauses = 0L
        pendingBoolCcNodes.clear()
        pendingBvCcNodes.clear()
        pendingPermanentClauses.clear()
        rootUnsat = false
        lastCheckDecisions = 0L
        lastCheckConflicts = 0L
        lastCheckRestarts = 0L
        lastCheckLearned = 0L
        trueLit = allocateBoolLit()
        bvDomain.configure(trueLit)
        lazyBv.configure(trueLit)
        addPermanentClause(intArrayOf(trueLit))

        termSorts.clear()
        termBoolLit.clear()
        termCcNode.clear()
        termAffine.clear()
        termBits.clear()
        intConstCcCache.clear()
        realConstCcCache.clear()
        bvConstCcCache.clear()
        ccNodeToIntVar.clear()
        ccNodeToRealVar.clear()
        ccNodeToTermId.clear()
        functionSymbols.clear()
        functionApps.clear()
        arraySelectEntries.clear()
        arrayStoreEntries.clear()
        datatypeDeclarations.clear()
        datatypeSelectorEntries.clear()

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
                linearTerm(sort, AffineForm.singleInt(v))
            }

            SmtTermSort.Real -> {
                val v = lira.addRealVariable()
                linearTerm(sort, AffineForm.singleReal(v))
            }

            is SmtTermSort.BitVector -> {
                val bits = IntArray(sort.width) { allocateBoolLit() }
                registerTerm(sort, boolLit = -1, ccNode = -1, affine = null, bits = bits)
            }

            is SmtTermSort.Uninterpreted, is SmtTermSort.Array -> {
                val node = cc.addConstant(sortId)
                registerTerm(sort, boolLit = -1, ccNode = node, affine = null)
            }

            is SmtTermSort.Datatype -> {
                require(datatypes.isDatatypeSort(sortId)) { "undeclared datatype sort $sort" }
                val node = cc.addConstant(sortId)
                datatypes.registerTerm(node, sortId, userTerm = true)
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
        return linearTerm(SmtTermSort.Int, AffineForm.constant(BigFraction.of(value, BIG_ONE), isReal = false))
    }

    /** Return a constant `Int` term for [value]. */
    fun intConst(value: Long): SmtTerm = intConst(bigIntOf(value))

    /** Return a constant `Real` term for [value]. */
    fun realConst(value: BigFraction): SmtTerm {
        checkOpen()
        return linearTerm(SmtTermSort.Real, AffineForm.constant(value, isReal = true))
    }

    /** Return a constant `Real` term for [value]. */
    fun realConst(value: Long): SmtTerm = realConst(BigFraction.of(value, 1L))

    /** Return a constant `BitVector` term from an MSB-first binary string [bits] of `'0'`/`'1'`. */
    fun bvConst(bits: String): SmtTerm {
        checkOpen()
        require(bits.isNotEmpty() && bits.all { it == '0' || it == '1' }) {
            "bitvector constant must be a non-empty binary string"
        }
        val falseLit = trueLit xor 1
        val lits = IntArray(bits.length) { i ->
            if (bits[bits.length - 1 - i] == '1') trueLit else falseLit
        }
        return registerTerm(SmtTermSort.BitVector(bits.length), boolLit = -1, ccNode = -1, affine = null, bits = lits)
    }

    /** Assemble a `BitVector` term from least-significant-bit-first `Bool` [bits]. */
    fun bvFromBits(bits: List<SmtTerm>): SmtTerm {
        checkOpen()
        require(bits.isNotEmpty()) { "bitvector width must be positive" }
        val lits = IntArray(bits.size) { i ->
            require(bits[i].sort == SmtTermSort.Bool) { "bit $i expects Bool, got ${bits[i].sort}" }
            termBoolLit[bits[i].id]
        }
        return registerTerm(SmtTermSort.BitVector(bits.size), boolLit = -1, ccNode = -1, affine = null, bits = lits)
    }

    /** Extract the least-significant-bit-first `Bool` terms of a `BitVector`-sorted [term]. */
    fun bvBits(term: SmtTerm): List<SmtTerm> {
        checkOpen()
        require(term.sort is SmtTermSort.BitVector) { "expected BitVector term, got ${term.sort}" }
        val bits = requireNotNull(termBits[term.id])
        return List(bits.size) { boolTerm(bits[it]) }
    }

    internal val trueLiteral: Int get() = trueLit
    internal val falseLiteral: Int get() = trueLit xor 1
    internal fun isRootUnsat(): Boolean = rootUnsat

    internal fun resolveRootLiteral(literal: Int): Int {
        if (literal == trueLit || literal == (trueLit xor 1) || search.decisionLevel != 0) return literal
        val assigned = search.boolValue(literal ushr 1) ?: return literal
        val truth = if ((literal and 1) == 0) assigned else !assigned
        return if (truth) trueLit else (trueLit xor 1)
    }

    internal fun boolLiteralOf(term: SmtTerm): Int {
        checkOpen()
        require(term.sort == SmtTermSort.Bool) { "expected Bool term, got ${term.sort}" }
        return termBoolLit[term.id]
    }

    internal fun boolTermOf(literal: Int): SmtTerm {
        checkOpen()
        return when (literal) {
            trueLit -> boolConstTrueTerm
            trueLit xor 1 -> boolConstFalseTerm
            else -> boolTerm(literal)
        }
    }

    internal fun bvLiterals(term: SmtTerm): IntArray {
        checkOpen()
        require(term.sort is SmtTermSort.BitVector) { "expected BitVector term, got ${term.sort}" }
        return requireNotNull(termBits[term.id])
    }

    internal fun bvFromLiterals(bits: IntArray): SmtTerm {
        checkOpen()
        require(bits.isNotEmpty()) { "bitvector width must be positive" }
        return registerTerm(
            SmtTermSort.BitVector(bits.size),
            boolLit = -1,
            ccNode = -1,
            affine = null,
            bits = bits.copyOf(),
        )
    }

    internal fun registerLazyBvOp(
        kind: LazyBvOpKind,
        lhs: IntArray,
        rhs: IntArray = IncrementalBitVectorOpComponent.EMPTY_INT_ARRAY,
        condLit: Int = -1,
    ): IntArray {
        checkOpen()
        when {
            kind.unary -> require(lhs.isNotEmpty() && rhs.isEmpty() && condLit < 0) {
                "unary lazy bitvector op expects non-empty lhs, empty rhs, and no condition"
            }
            kind.ternary -> require(lhs.size == rhs.size && lhs.isNotEmpty() && condLit >= 0) {
                "ternary lazy bitvector op expects matching non-empty widths and condition literal"
            }
            else -> require(lhs.size == rhs.size && lhs.isNotEmpty() && condLit < 0) {
                "binary lazy bitvector op expects matching non-empty widths"
            }
        }
        return lazyBv.registerOp(kind, lhs, rhs, condLit, ::allocateBoolLit)
    }

    internal fun gateAndLit(a: Int, b: Int): Int {
        val g = allocateBoolLit()
        addPermanentClause(intArrayOf(g xor 1, a))
        addPermanentClause(intArrayOf(g xor 1, b))
        addPermanentClause(intArrayOf(g, a xor 1, b xor 1))
        return g
    }

    internal fun gateOrLit(a: Int, b: Int): Int {
        val g = allocateBoolLit()
        addPermanentClause(intArrayOf(g, a xor 1))
        addPermanentClause(intArrayOf(g, b xor 1))
        addPermanentClause(intArrayOf(g xor 1, a, b))
        return g
    }

    internal fun gateXorLit(a: Int, b: Int): Int {
        val g = allocateBoolLit()
        addPermanentClause(intArrayOf(g xor 1, a, b))
        addPermanentClause(intArrayOf(g xor 1, a xor 1, b xor 1))
        addPermanentClause(intArrayOf(g, a xor 1, b))
        addPermanentClause(intArrayOf(g, a, b xor 1))
        return g
    }

    internal fun gateIteLit(c: Int, y: Int, n: Int): Int {
        val g = allocateBoolLit()
        addPermanentClause(intArrayOf(c xor 1, y xor 1, g))
        addPermanentClause(intArrayOf(c xor 1, y, g xor 1))
        addPermanentClause(intArrayOf(c, n xor 1, g))
        addPermanentClause(intArrayOf(c, n, g xor 1))
        return g
    }

    internal fun assertPermanent(formula: SmtTerm) {
        checkOpen()
        require(formula.sort == SmtTermSort.Bool) { "assertPermanent expects Bool, got ${formula.sort}" }
        addPermanentClause(intArrayOf(termBoolLit[formula.id]))
    }

    internal fun assertRootClause(disjuncts: List<SmtTerm>) {
        checkOpen()
        require(scopeDepth == 0) { "assertRootClause requires root scope" }
        if (rootUnsat) return
        val falseLit = trueLit xor 1
        val lits = IntArrayList(disjuncts.size)
        val seen = IntHashSet(disjuncts.size)
        for (term in disjuncts) {
            require(term.sort == SmtTermSort.Bool) { "assertRootClause expects Bool, got ${term.sort}" }
            val lit = resolveRootLiteral(termBoolLit[term.id])
            if (lit == trueLit || seen.contains(lit xor 1)) return
            if (lit != falseLit && seen.add(lit)) lits.add(lit)
        }
        if (lits.size == 0) {
            rootUnsat = true
            return
        }
        addPermanentClause(lits.toIntArray())
    }

    internal fun assertRootDistinct(args: List<SmtTerm>) {
        checkOpen()
        require(scopeDepth == 0) { "assertRootDistinct requires root scope" }
        if (args.size <= 1 || rootUnsat) return
        val sort = args[0].sort
        for (arg in args) require(arg.sort == sort) { "distinct sorts differ: $sort vs ${arg.sort}" }
        if (sort == SmtTermSort.Bool && args.size > 2) {
            rootUnsat = true
            return
        }
        if (sort is SmtTermSort.BitVector && sort.width < Int.SIZE_BITS - 1 && args.size > (1 shl sort.width)) {
            rootUnsat = true
            return
        }
        val seen = IntHashSet(args.size)
        for (arg in args) {
            if (!seen.add(arg.id)) {
                rootUnsat = true
                return
            }
        }
        val falseLit = trueLit xor 1
        if (args.size == 2) {
            val neqLit = resolveRootLiteral(termBoolLit[eq(args[0], args[1]).id] xor 1)
            if (neqLit == falseLit) {
                rootUnsat = true
            } else if (neqLit != trueLit) {
                addPermanentClause(intArrayOf(neqLit))
            }
            return
        }
        if (sort is SmtTermSort.Uninterpreted || sort is SmtTermSort.Datatype || sort is SmtTermSort.Array) {
            val group = cc.allocateDistinctGroup()
            val reps = IntHashSet(args.size)
            for (arg in args) {
                combinedControl.charge(1L)
                if (combinedControl()) throw CancellationException("SMT session interrupted")
                val node = ensureCcNode(arg)
                if (!reps.add(cc.representative(node))) {
                    rootUnsat = true
                    return
                }
                cc.markDistinctConstant(node, group)
            }
            return
        }
        for (i in args.indices) {
            for (j in i + 1 until args.size) {
                if (rootUnsat) return
                combinedControl.charge(1L)
                if (combinedControl()) throw CancellationException("SMT session interrupted")
                val neqLit = resolveRootLiteral(termBoolLit[eq(args[i], args[j]).id] xor 1)
                if (neqLit == falseLit) {
                    rootUnsat = true
                    return
                }
                if (neqLit != trueLit) addPermanentClause(intArrayOf(neqLit))
            }
        }
    }

    internal fun declareBoundedIntConst(lower: BigInt? = null, upper: BigInt? = null): SmtTerm {
        checkOpen()
        val v = lira.addIntVariable(lower = lower, upper = upper)
        return linearTerm(SmtTermSort.Int, AffineForm.singleInt(v))
    }

    internal fun assertPermanentLinearRelation(
        lhs: SmtTerm,
        op: LinearOp,
        rhs: SmtTerm,
        strict: Boolean = false,
    ) {
        checkOpen()
        require(lhs.sort == rhs.sort && (lhs.sort == SmtTermSort.Int || lhs.sort == SmtTermSort.Real)) {
            "linear relation expects matching Int or Real terms"
        }
        if (rootUnsat) return
        val diff = requireNotNull(termAffine[lhs.id]) - requireNotNull(termAffine[rhs.id])
        if (diff.terms.isEmpty()) {
            val holds = when (op) {
                LinearOp.EQ -> diff.constant == BigFraction.ZERO
                LinearOp.NE -> diff.constant != BigFraction.ZERO
                LinearOp.LE -> if (strict) diff.constant < BigFraction.ZERO else diff.constant <= BigFraction.ZERO
                LinearOp.GE -> if (strict) diff.constant > BigFraction.ZERO else diff.constant >= BigFraction.ZERO
            }
            if (!holds) rootUnsat = true
            return
        }
        check(lira.addRow(diff.toBoundTerms(), op, diff.constant.negated(), strict = strict)) {
            "failed to register unconditional linear relation"
        }
    }

    internal fun constantRationalOrNull(term: SmtTerm): BigFraction? {
        checkOpen()
        val affine = termAffine.getOrNull(term.id) ?: return null
        return if (affine.terms.isEmpty()) affine.constant else null
    }

    internal fun mulNonlinear(lhs: SmtTerm, rhs: SmtTerm): SmtTerm {
        checkOpen()
        require(lhs.sort == rhs.sort && (lhs.sort == SmtTermSort.Int || lhs.sort == SmtTermSort.Real)) {
            "mulNonlinear expects matching Int or Real terms"
        }
        val isReal = lhs.sort == SmtTermSort.Real
        val affA = requireNotNull(termAffine[lhs.id])
        val affB = requireNotNull(termAffine[rhs.id])
        if (affA.terms.isEmpty()) return linearTerm(lhs.sort, affB.scale(affA.constant))
        if (affB.terms.isEmpty()) return linearTerm(lhs.sort, affA.scale(affB.constant))
        val canExpand = affA.terms.size.toLong() * affB.terms.size.toLong() <=
            SmtTuning.MAX_AFFINE_PRODUCT_EXPANSION_TERMS.toLong() &&
            (!isReal || (affA.terms.keys.all { it.isReal } && affB.terms.keys.all { it.isReal }))
        if (canExpand) {
            val merged = LinkedHashMap<VarKey, BigFraction>()
            fun addTerm(key: VarKey, coeff: BigFraction) {
                if (coeff == BigFraction.ZERO) return
                val sum = (merged[key] ?: BigFraction.ZERO) + coeff
                if (sum == BigFraction.ZERO) merged.remove(key) else merged[key] = sum
            }
            for ((ka, ca) in affA.terms) {
                for ((kb, cb) in affB.terms) {
                    val prodVar = nonlinear.registerProduct(ka.varId, kb.varId, isReal)
                    addTerm(VarKey(prodVar, isReal), ca * cb)
                }
            }
            if (affA.constant != BigFraction.ZERO) {
                for ((kb, cb) in affB.terms) addTerm(kb, affA.constant * cb)
            }
            if (affB.constant != BigFraction.ZERO) {
                for ((ka, ca) in affA.terms) addTerm(ka, affB.constant * ca)
            }
            return linearTerm(lhs.sort, AffineForm(merged, affA.constant * affB.constant, isReal))
        }
        val varA = materializeAffineVar(affA, isReal)
        val varB = materializeAffineVar(affB, isReal)
        val prodVar = nonlinear.registerProduct(varA, varB, isReal)
        return linearTerm(
            lhs.sort,
            if (isReal) AffineForm.singleReal(prodVar) else AffineForm.singleInt(prodVar),
        )
    }

    // Emits root-level bitwise equality directly without an auxiliary conjunction gate so
    // constant bit assignments take effect immediately on the level-0 trail for later bit-blasting.
    internal fun assertRootBitVectorEqual(lhs: SmtTerm, rhs: SmtTerm) {
        checkOpen()
        require(lhs.sort is SmtTermSort.BitVector && lhs.sort == rhs.sort) {
            "assertRootBitVectorEqual expects matching BitVector sorts"
        }
        require(scopeDepth == 0) { "assertRootBitVectorEqual requires root scope" }
        if (lhs.id == rhs.id || rootUnsat) return
        val ccA = termCcNode[lhs.id]
        val ccB = termCcNode[rhs.id]
        if (ccA >= 0 && ccB >= 0) {
            assertFormula(eq(lhs, rhs))
        }
        val bitsA = requireNotNull(termBits[lhs.id])
        val bitsB = requireNotNull(termBits[rhs.id])
        val falseLit = trueLit xor 1
        for (i in bitsA.indices) {
            if (rootUnsat) return
            val a = resolveRootLiteral(bitsA[i])
            val b = resolveRootLiteral(bitsB[i])
            if (a == b) continue
            if (a == (b xor 1)) {
                rootUnsat = true
                return
            }
            when {
                a == trueLit -> addPermanentClause(intArrayOf(b))
                a == falseLit -> addPermanentClause(intArrayOf(b xor 1))
                b == trueLit -> addPermanentClause(intArrayOf(a))
                b == falseLit -> addPermanentClause(intArrayOf(a xor 1))
                ccA < 0 || ccB < 0 -> {
                    addPermanentClause(intArrayOf(a xor 1, b))
                    addPermanentClause(intArrayOf(a, b xor 1))
                }
            }
        }
    }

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
        return boolTerm(lit xor 1)
    }

    /** Boolean conjunction. */
    fun and(args: List<SmtTerm>): SmtTerm = junction(args, "and", flip = 1)

    /** Boolean disjunction. */
    fun or(args: List<SmtTerm>): SmtTerm = junction(args, "or", flip = 0)

    // A conjunction is the dual of a disjunction: `flip` 1 negates every literal, the gate included.
    private fun junction(args: List<SmtTerm>, name: String, flip: Int): SmtTerm {
        checkOpen()
        if (args.isEmpty()) return boolConst(flip == 1)
        if (args.size == 1) {
            require(args[0].sort == SmtTermSort.Bool) { "$name expects Bool" }
            return args[0]
        }
        // In the flipped space (`lit = raw xor flip`), `trueLit` is always the dominating literal
        // (`true` for `or`, `false` for `and`) and `trueLit xor 1` is always the identity literal.
        val domLit = trueLit
        val idLit = trueLit xor 1
        val filtered = IntArrayList(args.size)
        val seen = IntHashSet(args.size)
        for (idx in args.indices) {
            require(args[idx].sort == SmtTermSort.Bool) { "$name expects Bool" }
            val lit = termBoolLit[args[idx].id] xor flip
            if (lit == domLit || seen.contains(lit xor 1)) return boolConst(flip == 0)
            if (lit != idLit && seen.add(lit)) filtered.add(lit)
        }
        if (filtered.size == 0) return boolConst(flip == 1)
        if (filtered.size == 1) return boolTermOf(filtered[0] xor flip)
        val lits = filtered.toIntArray()
        val gate = allocateBoolLit()
        for (lit in lits) {
            addPermanentClause(intArrayOf(gate xor flip, lit xor 1))
        }
        addPermanentClause(lits + (gate xor flip xor 1))
        return boolTerm(gate)
    }

    /** Boolean exclusive disjunction. */
    fun xor(lhs: SmtTerm, rhs: SmtTerm): SmtTerm {
        checkOpen()
        require(lhs.sort == SmtTermSort.Bool && rhs.sort == SmtTermSort.Bool) { "xor expects Bool" }
        val a = termBoolLit[lhs.id]
        val b = termBoolLit[rhs.id]
        val falseLit = trueLit xor 1
        when {
            a == b -> return boolConst(false)
            a == (b xor 1) -> return boolConst(true)
            a == falseLit -> return rhs
            a == trueLit -> return boolTermOf(b xor 1)
            b == falseLit -> return lhs
            b == trueLit -> return boolTermOf(a xor 1)
        }
        val gate = allocateBoolLit()
        addPermanentClause(intArrayOf(gate xor 1, a, b))
        addPermanentClause(intArrayOf(gate xor 1, a xor 1, b xor 1))
        addPermanentClause(intArrayOf(gate, a xor 1, b))
        addPermanentClause(intArrayOf(gate, a, b xor 1))
        return boolTerm(gate)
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
        if (c == trueLit) return thenBranch
        if (c == (trueLit xor 1)) return elseBranch
        if (thenBranch.sort == SmtTermSort.Bool) {
            val t = termBoolLit[thenBranch.id]
            val e = termBoolLit[elseBranch.id]
            val falseLit = trueLit xor 1
            when {
                t == e -> return thenBranch
                t == trueLit && e == falseLit -> return condition
                t == falseLit && e == trueLit -> return boolTermOf(c xor 1)
                t == trueLit -> return boolTermOf(gateOrLit(c, e))
                t == falseLit -> return boolTermOf(gateAndLit(c xor 1, e))
                e == trueLit -> return boolTermOf(gateOrLit(c xor 1, t))
                e == falseLit -> return boolTermOf(gateAndLit(c, t))
            }
            val gate = allocateBoolLit()
            addPermanentClause(intArrayOf(c xor 1, t xor 1, gate))
            addPermanentClause(intArrayOf(c xor 1, t, gate xor 1))
            addPermanentClause(intArrayOf(c, e xor 1, gate))
            addPermanentClause(intArrayOf(c, e, gate xor 1))
            return boolTerm(gate)
        }
        if (thenBranch.sort is SmtTermSort.BitVector) {
            val resolvedC = resolveRootLiteral(c)
            if (resolvedC == trueLit) return thenBranch
            if (resolvedC == (trueLit xor 1)) return elseBranch
            val tBits = requireNotNull(termBits[thenBranch.id])
            val eBits = requireNotNull(termBits[elseBranch.id])
            val falseLit = trueLit xor 1
            val resolvedT = IntArray(tBits.size) { resolveRootLiteral(tBits[it]) }
            val resolvedE = IntArray(eBits.size) { resolveRootLiteral(eBits[it]) }
            var diffBits = 0
            for (i in resolvedT.indices) {
                val t = resolvedT[i]
                val e = resolvedE[i]
                if (t != e && !(t == trueLit && e == falseLit) && !(t == falseLit && e == trueLit)) {
                    diffBits++
                }
            }
            if (diffBits > 0 && permanentClauseCount + diffBits.toLong() * ITE_GATE_CLAUSES >
                SmtTuning.EAGER_BV_CLAUSE_BUDGET
            ) {
                val outBits = registerLazyBvOp(LazyBvOpKind.ITE, resolvedT, resolvedE, condLit = resolvedC)
                return registerTerm(thenBranch.sort, boolLit = -1, ccNode = -1, affine = null, bits = outBits)
            }
            val outBits = IntArray(resolvedT.size) { i ->
                val t = resolvedT[i]
                val e = resolvedE[i]
                when {
                    t == e -> t
                    t == trueLit && e == falseLit -> resolvedC
                    t == falseLit && e == trueLit -> resolvedC xor 1
                    t == trueLit -> gateOrLit(resolvedC, e)
                    t == falseLit -> gateAndLit(resolvedC xor 1, e)
                    e == trueLit -> gateOrLit(resolvedC xor 1, t)
                    e == falseLit -> gateAndLit(resolvedC, t)
                    else -> gateIteLit(resolvedC, t, e)
                }
            }
            return registerTerm(thenBranch.sort, boolLit = -1, ccNode = -1, affine = null, bits = outBits)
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
        val lit = when (lhs.sort) {
            SmtTermSort.Bool -> return not(xor(lhs, rhs))

            SmtTermSort.Int, SmtTermSort.Real -> {
                val ccA = termCcNode[lhs.id]
                val ccB = termCcNode[rhs.id]
                if (ccA >= 0 && ccB >= 0) {
                    sharer.equalityLiteral(search, ccA, ccB)
                        ?: error("failed to allocate shared arithmetic equality literal")
                } else {
                    val diff = requireNotNull(termAffine[lhs.id]) - requireNotNull(termAffine[rhs.id])
                    if (diff.terms.isEmpty()) return boolConst(diff.constant == BigFraction.ZERO)
                    lira.equalityLiteral(search, diff.toBoundTerms(), diff.constant.negated())
                        ?: error("failed to allocate linear equality literal")
                }
            }

            is SmtTermSort.BitVector -> {
                val ccA = termCcNode[lhs.id]
                val ccB = termCcNode[rhs.id]
                if (ccA >= 0 && ccB >= 0) {
                    bvDomain.equalityLiteral(search, ccA, ccB) ?: run {
                        if (combinedControl()) throw CancellationException("SMT session interrupted")
                        error("failed to allocate shared bitvector equality literal")
                    }
                } else {
                    return bvBitsEqualTerm(requireNotNull(termBits[lhs.id]), requireNotNull(termBits[rhs.id]))
                }
            }

            is SmtTermSort.Uninterpreted, is SmtTermSort.Array, is SmtTermSort.Datatype -> {
                val ccA = ensureCcNode(lhs)
                val ccB = ensureCcNode(rhs)
                cc.equalityLiteral(search, ccA, ccB) ?: error("failed to allocate EUF equality literal")
            }
        }
        syncAllocatedBools(lit)
        return boolTerm(lit)
    }

    /** Pairwise distinctness over two or more terms of the same sort. */
    fun distinct(args: List<SmtTerm>): SmtTerm {
        checkOpen()
        if (args.size <= 1) return boolConst(true)
        val sort = args[0].sort
        for (arg in args) require(arg.sort == sort) { "distinct sorts differ: $sort vs ${arg.sort}" }
        if (sort == SmtTermSort.Bool && args.size > 2) return boolConst(false)
        if (sort is SmtTermSort.BitVector && sort.width < Int.SIZE_BITS - 1 && args.size > (1 shl sort.width)) {
            return boolConst(false)
        }
        if (args.size == 2) return not(eq(args[0], args[1]))
        val seen = IntHashSet(args.size)
        for (arg in args) {
            if (!seen.add(arg.id)) return boolConst(false)
        }
        val pairs = ArrayList<SmtTerm>()
        val falseLit = trueLit xor 1
        for (i in args.indices) {
            for (j in i + 1 until args.size) {
                combinedControl.charge(1L)
                if (combinedControl()) throw CancellationException("SMT session interrupted")
                val neq = not(eq(args[i], args[j]))
                val lit = termBoolLit[neq.id]
                if (lit == falseLit) return boolConst(false)
                if (lit != trueLit) pairs.add(neq)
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
        if (args.size == 1) return args[0]
        val merged = LinkedHashMap<VarKey, BigFraction>()
        var constant = BigFraction.ZERO
        var isReal = sort == SmtTermSort.Real
        for (i in args.indices) {
            val arg = args[i]
            require(arg.sort == sort) { "add argument sorts differ" }
            val affine = requireNotNull(termAffine[arg.id])
            constant += affine.constant
            if (affine.isReal) isReal = true
            for ((k, v) in affine.terms) {
                combinedControl.charge(1L)
                if (combinedControl()) throw CancellationException("SMT session interrupted")
                val existing = merged[k]
                if (existing == null) {
                    merged[k] = v
                } else {
                    val sum = existing + v
                    if (sum == BigFraction.ZERO) merged.remove(k) else merged[k] = sum
                }
            }
        }
        return linearTerm(sort, AffineForm(merged, constant, isReal))
    }

    /** Exact linear subtraction `lhs - rhs`. */
    fun sub(lhs: SmtTerm, rhs: SmtTerm): SmtTerm {
        checkOpen()
        require(lhs.sort == rhs.sort && (lhs.sort == SmtTermSort.Int || lhs.sort == SmtTermSort.Real)) {
            "sub expects matching Int or Real terms"
        }
        val diff = requireNotNull(termAffine[lhs.id]) - requireNotNull(termAffine[rhs.id])
        return linearTerm(lhs.sort, diff)
    }

    /** Exact arithmetic negation `-arg`. */
    fun neg(arg: SmtTerm): SmtTerm {
        checkOpen()
        require(arg.sort == SmtTermSort.Int || arg.sort == SmtTermSort.Real) { "neg expects Int or Real" }
        val negated = requireNotNull(termAffine[arg.id]).scale(BigFraction.MINUS_ONE)
        return linearTerm(arg.sort, negated)
    }

    /** Exact constant-integer scaling `coefficient * term`. */
    fun mul(coefficient: BigInt, term: SmtTerm): SmtTerm {
        checkOpen()
        require(term.sort == SmtTermSort.Int) { "integer mul expects Int term, got ${term.sort}" }
        val scaled = requireNotNull(termAffine[term.id]).scale(BigFraction.of(coefficient, BIG_ONE))
        return linearTerm(SmtTermSort.Int, scaled)
    }

    /** Exact constant-rational scaling `coefficient * term`. */
    fun mul(coefficient: BigFraction, term: SmtTerm): SmtTerm {
        checkOpen()
        require(term.sort == SmtTermSort.Real) { "real mul expects Real term, got ${term.sort}" }
        val scaled = requireNotNull(termAffine[term.id]).scale(coefficient)
        return linearTerm(SmtTermSort.Real, scaled)
    }

    /** Exact integer-to-real conversion `to_real(intTerm)`. */
    fun toReal(intTerm: SmtTerm): SmtTerm {
        checkOpen()
        require(intTerm.sort == SmtTermSort.Int) { "toReal expects Int term, got ${intTerm.sort}" }
        val affine = requireNotNull(termAffine[intTerm.id]).asReal()
        return linearTerm(SmtTermSort.Real, affine)
    }

    /** Linear inequality `lhs <= rhs`. */
    fun le(lhs: SmtTerm, rhs: SmtTerm): SmtTerm = linearCompare(lhs, rhs, strict = false)

    /** Strict linear inequality `lhs < rhs`. */
    fun lt(lhs: SmtTerm, rhs: SmtTerm): SmtTerm = linearCompare(lhs, rhs, strict = true)

    /** Linear inequality `lhs >= rhs`. */
    fun ge(lhs: SmtTerm, rhs: SmtTerm): SmtTerm = linearCompare(rhs, lhs, strict = false)

    /** Strict linear inequality `lhs > rhs`. */
    fun gt(lhs: SmtTerm, rhs: SmtTerm): SmtTerm = linearCompare(rhs, lhs, strict = true)

    private fun arraySortOf(operation: String, array: SmtTerm, index: SmtTerm): SmtTermSort.Array {
        val arraySort = array.sort as? SmtTermSort.Array
            ?: error("$operation expects Array sort, got ${array.sort}")
        require(index.sort == arraySort.index) {
            "$operation index sort mismatch: expected ${arraySort.index}, got ${index.sort}"
        }
        return arraySort
    }

    /** Extensional array read `select(array, index)`. */
    fun select(array: SmtTerm, index: SmtTerm): SmtTerm {
        checkOpen()
        val arraySort = arraySortOf("select", array, index)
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
        val arraySort = arraySortOf("store", array, index)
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

    /** True when [sort] has been registered via [declareDatatypes]. */
    fun isDatatypeDeclared(sort: SmtTermSort.Datatype): Boolean {
        checkOpen()
        val sortId = sortIds[sort] ?: return false
        return datatypes.isDatatypeSort(sortId)
    }

    /**
     * Declare a mutually recursive group of well-founded ground algebraic datatypes.
     *
     * Every datatype sort in [declarations] becomes usable with [declareConst], [construct],
     * [selectField], [isConstructor], [eq], [distinct], [ite], [declareFun], and [SmtTermSort.Array].
     */
    fun declareDatatypes(declarations: List<SmtDatatypeDeclaration>) {
        checkOpen()
        require(declarations.isNotEmpty()) { "datatype group must not be empty" }
        val groupIds = ArrayList<Int>(declarations.size)
        for (decl in declarations) {
            val sortId = internSortId(decl.sort)
            require(!datatypes.isDatatypeSort(sortId)) { "datatype sort ${decl.sort} is already declared" }
            groupIds.add(sortId)
        }
        val groupSpecs = ArrayList<Pair<Int, List<DatatypeConstructorSpec>>>(declarations.size)
        for (i in declarations.indices) {
            val decl = declarations[i]
            val sortId = groupIds[i]
            val ctorSpecs = decl.constructors.map { ctor ->
                DatatypeConstructorSpec(
                    name = ctor.name,
                    fieldSorts = IntArray(ctor.fields.size) { f -> internSortId(ctor.fields[f].sort) },
                    selectorNames = ctor.fields.map { it.name },
                )
            }
            groupSpecs.add(sortId to ctorSpecs)
        }
        datatypes.registerDatatypeGroup(groupSpecs)
        for (i in declarations.indices) {
            datatypeDeclarations[groupIds[i]] = declarations[i]
        }
    }

    // The sort id of a declared datatype with one of its constructors.
    private fun constructorOf(sort: SmtTermSort.Datatype, constructorIndex: Int): Pair<Int, SmtDatatypeConstructor> {
        val sortId = sortIds[sort] ?: error("undeclared datatype sort $sort")
        val decl = datatypeDeclarations[sortId] ?: error("undeclared datatype sort $sort")
        require(constructorIndex in decl.constructors.indices) {
            "constructor index $constructorIndex out of bounds for $sort"
        }
        return sortId to decl.constructors[constructorIndex]
    }

    /** Apply constructor [constructorIndex] of declared datatype [sort] to [args]. */
    fun construct(
        sort: SmtTermSort.Datatype,
        constructorIndex: Int,
        args: List<SmtTerm> = emptyList(),
    ): SmtTerm {
        checkOpen()
        val (sortId, ctor) = constructorOf(sort, constructorIndex)
        require(args.size == ctor.fields.size) {
            "constructor '${ctor.name}' expects ${ctor.fields.size} arguments, got ${args.size}"
        }
        for (i in args.indices) {
            require(args[i].sort == ctor.fields[i].sort) {
                "argument $i of '${ctor.name}' expects ${ctor.fields[i].sort}, got ${args[i].sort}"
            }
        }
        val ccArgs = IntArray(args.size) { ensureCcNode(args[it]) }
        val ccNode = datatypes.addConstructor(sortId, constructorIndex, ccArgs)
        return wrapCcTerm(ccNode, sort)
    }

    /** Apply selector [fieldIndex] of constructor [constructorIndex] to datatype term [arg]. */
    fun selectField(arg: SmtTerm, constructorIndex: Int, fieldIndex: Int): SmtTerm {
        checkOpen()
        val dtSort = arg.sort as? SmtTermSort.Datatype
            ?: error("selectField expects Datatype sort, got ${arg.sort}")
        val (sortId, ctor) = constructorOf(dtSort, constructorIndex)
        require(fieldIndex in ctor.fields.indices) {
            "field index $fieldIndex out of bounds for constructor '${ctor.name}'"
        }
        val field = ctor.fields[fieldIndex]
        val argNode = ensureCcNode(arg)
        val ccNode = datatypes.addSelector(sortId, constructorIndex, fieldIndex, argNode, userTerm = true)
        val resultTerm = wrapCcTerm(ccNode, field.sort)
        datatypeSelectorEntries.add(
            SmtDatatypeSelectorEntry(
                result = resultTerm,
                datatypeSort = dtSort,
                constructorIndex = constructorIndex,
                fieldIndex = fieldIndex,
                selectorName = field.name,
                argument = arg,
            ),
        )
        return resultTerm
    }

    /** Return the `Bool` tester term `(_ is C)(arg)` for [constructorIndex] of [arg]'s datatype sort. */
    fun isConstructor(arg: SmtTerm, constructorIndex: Int): SmtTerm {
        checkOpen()
        val dtSort = arg.sort as? SmtTermSort.Datatype
            ?: error("isConstructor expects Datatype sort, got ${arg.sort}")
        val (sortId) = constructorOf(dtSort, constructorIndex)
        val argNode = ensureCcNode(arg)
        val directCtor = datatypes.constructorIndexOf(argNode, sortId)
        if (directCtor >= 0) return boolConst(directCtor == constructorIndex)
        val nullary = datatypes.nullaryNodeOf(sortId, constructorIndex)
        val lit = datatypes.getOrRegisterTesterLiteral(sortId, constructorIndex, argNode) {
            if (nullary >= 0) {
                cc.equalityLiteral(search, argNode, nullary) ?: run {
                    if (combinedControl()) throw CancellationException("SMT session interrupted")
                    error("failed to allocate nullary tester equality literal")
                }
            } else {
                allocateBoolLit()
            }
        }
        syncAllocatedBools(lit)
        return boolTerm(lit)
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
    ): SmtTermCheckResult = checkSatWithProbe(
        assumptions = assumptions,
        controls = SmtIncrementalQueryControls(
            cancellation = queryCancellation,
            nodeBudget = nodeBudget,
            maxDecisions = maxDecisions,
            workLimit = workLimit,
        ),
        minimizeCore = minimizeCore,
        probe = SmtProbeLimits.None,
    )

    internal fun checkSatWithProbe(
        assumptions: List<SmtTerm> = emptyList(),
        controls: SmtIncrementalQueryControls = SmtIncrementalQueryControls(),
        minimizeCore: Boolean = true,
        probe: SmtProbeLimits = SmtProbeLimits.None,
    ): SmtTermCheckResult {
        checkOpen()
        for (assumption in assumptions) {
            require(assumption.sort == SmtTermSort.Bool) { "assumption expects Bool, got ${assumption.sort}" }
        }
        lastCheckDecisions = 0L
        lastCheckConflicts = 0L
        lastCheckRestarts = 0L
        lastCheckLearned = 0L
        lastCheckProbeExhausted = false
        if (rootUnsat) {
            return SmtTermCheckResult.Unsatisfiable(emptyList(), emptyList())
        }
        val queryCancellation = controls.cancellation
        val maxDecisions = controls.maxDecisions
        val workLimit = controls.workLimit
        val nodeBudget = controls.nodeBudget
        queryStop = queryCancellation
        hasQueryStop = queryCancellation !== ExecutionControl.Never
        hasDistinctQueryStop = hasQueryStop &&
            queryCancellation.unboundStopControl() !== cancellation.unboundStopControl()
        hasQueryAccounting = queryCancellation.accounting != null
        queryWorkLimit = when {
            workLimit > 0L && probe.workLimit > 0L -> minOf(workLimit, probe.workLimit)
            workLimit > 0L -> workLimit
            else -> probe.workLimit
        }
        queryWorkUsed = 0L
        nonlinear.beginQuery(probe.maxRefinements)
        try {
            if (!flushPendingPermanentClauses()) {
                return unknownWithProbeStatus(controls, probe)
            }
            when (bvDomain.flushPendingClauses(search)) {
                ComponentResult.Consistent -> Unit
                is ComponentResult.Conflict -> {
                    rootUnsat = true
                    return SmtTermCheckResult.Unsatisfiable(emptyList(), emptyList())
                }
                ComponentResult.Indeterminate -> return unknownWithProbeStatus(controls, probe)
            }
            when (nonlinear.flushPendingClauses(search)) {
                ComponentResult.Consistent -> Unit
                is ComponentResult.Conflict -> {
                    rootUnsat = true
                    return SmtTermCheckResult.Unsatisfiable(emptyList(), emptyList())
                }
                ComponentResult.Indeterminate -> return unknownWithProbeStatus(controls, probe)
            }
            when (lazyBv.flushPendingClauses(search)) {
                ComponentResult.Consistent -> Unit
                is ComponentResult.Conflict -> {
                    rootUnsat = true
                    return SmtTermCheckResult.Unsatisfiable(emptyList(), emptyList())
                }
                ComponentResult.Indeterminate -> return unknownWithProbeStatus(controls, probe)
            }
            if (rootUnsat) {
                return SmtTermCheckResult.Unsatisfiable(emptyList(), emptyList())
            }
            if (!flushPendingBoolCcNodes() || !flushPendingBvCcNodes()) {
                return unknownWithProbeStatus(controls, probe)
            }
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
                override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                    lastCheckDecisions++
                }

                override fun onConflict(decision: SearchDecision?) {
                    lastCheckConflicts++
                    branching.onConflict(decision)
                }

                override fun onLearnedConflict(conflict: SearchLearnedConflict) {
                    lastCheckLearned++
                    branching.onLearnedConflict(conflict)
                }

                override fun onRestart(decisions: Long) {
                    lastCheckRestarts++
                    branching.onRestart(decisions)
                }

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
            val callerMaxDecisions = minOf(maxDecisions, nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE)
            val effectiveMaxDecisions = minOf(callerMaxDecisions, probe.maxDecisions)

            val result = search.solveWithAssumptions(
                assumptions = activeLits.toIntArray(),
                numBoolVars = 0,
                params = SearchSolveParams(maxDecisions = effectiveMaxDecisions, restart = EmaSearchRestart()),
                booleanBranching = branching,
                observer = observer,
                decisionBudget = decisionBudget,
            )
            return when (result) {
                is AssumptionSearchResult.Satisfied -> {
                    if (pendingBoolCcNodes.size > 0 || pendingBvCcNodes.size > 0 ||
                        bvDomain.hasPendingClauses() || nonlinear.hasPendingClauses() ||
                        lazyBv.hasPendingClauses()
                    ) {
                        unknownWithProbeStatus(controls, probe)
                    } else {
                        val model = capturedModel ?: error("model observer did not capture satisfying leaf")
                        SmtTermCheckResult.Satisfiable(model)
                    }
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

                AssumptionSearchResult.Indeterminate -> unknownWithProbeStatus(controls, probe)
            }
        } finally {
            nonlinear.endQuery()
            queryStop = ExecutionControl.Never
            hasQueryStop = false
            hasDistinctQueryStop = false
            hasQueryAccounting = false
            queryWorkLimit = 0L
            queryWorkUsed = 0L
        }
    }

    private fun unknownWithProbeStatus(
        controls: SmtIncrementalQueryControls,
        probe: SmtProbeLimits,
    ): SmtTermCheckResult.Unknown {
        val callerStopped = cancellation() ||
            queryStop() ||
            controls.nodeBudget?.exhausted() == true ||
            (controls.workLimit > 0L && queryWorkUsed >= controls.workLimit) ||
            (controls.maxDecisions < Long.MAX_VALUE && lastCheckDecisions >= controls.maxDecisions)
        lastCheckProbeExhausted = !callerStopped && (
            nonlinear.stalled ||
                (probe.workLimit > 0L && queryWorkUsed >= probe.workLimit) ||
                (probe.maxDecisions < Long.MAX_VALUE &&
                    (search.decisionBudgetExhausted() || lastCheckDecisions >= probe.maxDecisions))
            )
        return SmtTermCheckResult.Unknown(indeterminateReason(controls.nodeBudget, controls.workLimit))
    }

    private fun indeterminateReason(nodeBudget: NodeBudget?, workLimit: Long): String = when {
        nodeBudget?.exhausted() == true || search.decisionBudgetExhausted() -> "node limit"
        cancellation() || queryStop() -> "interrupted"
        workLimit > 0L && queryWorkUsed >= workLimit -> "resource limit"
        else -> "incomplete"
    }

    private fun flushPendingBoolCcNodes(): Boolean {
        var i = 0
        while (i < pendingBoolCcNodes.size) {
            val ccNode = pendingBoolCcNodes[i]
            if (boolDomain.boolLitOf(ccNode) < 0) {
                val variable = search.allocateBoolean()
                if (variable == null) {
                    val remaining = pendingBoolCcNodes.size - i
                    for (j in 0 until remaining) {
                        pendingBoolCcNodes[j] = pendingBoolCcNodes[i + j]
                    }
                    pendingBoolCcNodes.truncateTo(remaining)
                    return false
                }
                val lit = variable shl 1
                syncAllocatedBools(lit)
                linkBoolCcNode(ccNode, lit)
            }
            i++
        }
        pendingBoolCcNodes.clear()
        return true
    }

    private fun flushPendingBvCcNodes(): Boolean {
        var i = 0
        while (i < pendingBvCcNodes.size) {
            val ccNode = pendingBvCcNodes[i]
            if (bvDomain.bitsOf(ccNode) == null) {
                val sortId = cc.sortOf(ccNode)
                val bvSort = idToSort.getOrNull(sortId) as? SmtTermSort.BitVector
                if (bvSort != null) {
                    val bits = tryAllocateBvBits(bvSort.width)
                    if (bits == null) {
                        val remaining = pendingBvCcNodes.size - i
                        for (j in 0 until remaining) {
                            pendingBvCcNodes[j] = pendingBvCcNodes[i + j]
                        }
                        pendingBvCcNodes.truncateTo(remaining)
                        return false
                    }
                    bvDomain.register(ccNode, sortId, bits)
                }
            }
            i++
        }
        pendingBvCcNodes.clear()
        return true
    }

    private fun tryAllocateBvBits(width: Int): IntArray? {
        val bits = IntArray(width)
        for (k in 0 until width) {
            val variable = search.allocateBoolean() ?: return null
            val lit = variable shl 1
            syncAllocatedBools(lit)
            bits[k] = lit
        }
        return bits
    }

    private fun equalityLiteralForCc(ctx: SearchContext, a: Int, b: Int): Int? {
        if (a == b) return trueLit
        val sortA = idToSort.getOrNull(cc.sortOf(a))
        if (sortA is SmtTermSort.BitVector) {
            return bvDomain.equalityLiteral(ctx, a, b)
        }
        return sharer.equalityLiteral(ctx, a, b)
    }

    private fun bvBitsEqualTerm(bitsA: IntArray, bitsB: IntArray): SmtTerm {
        val falseLit = trueLit xor 1
        val resolvedA = IntArray(bitsA.size) { resolveRootLiteral(bitsA[it]) }
        val resolvedB = IntArray(bitsB.size) { resolveRootLiteral(bitsB[it]) }
        var nonTrivial = 0
        var diffCount = 0
        for (i in resolvedA.indices) {
            val a = resolvedA[i]
            val b = resolvedB[i]
            if (a == b) continue
            if (a == (b xor 1)) return boolConst(false)
            diffCount++
            if (a != trueLit && a != falseLit && b != trueLit && b != falseLit) nonTrivial++
        }
        val estimatedClauses = nonTrivial.toLong() * XOR_GATE_CLAUSES +
            if (diffCount > 1) diffCount.toLong() + 1L else 0L
        if (estimatedClauses > 0L && permanentClauseCount + estimatedClauses > SmtTuning.EAGER_BV_CLAUSE_BUDGET) {
            return boolTerm(registerLazyBvOp(LazyBvOpKind.COMP, resolvedA, resolvedB)[0])
        }
        val eqLits = IntArrayList(resolvedA.size)
        for (i in resolvedA.indices) {
            val a = resolvedA[i]
            val b = resolvedB[i]
            if (a == b) continue
            val bitEq = when {
                a == trueLit -> b
                a == falseLit -> b xor 1
                b == trueLit -> a
                b == falseLit -> a xor 1
                else -> gateXorLit(a, b) xor 1
            }
            eqLits.add(bitEq)
        }
        if (eqLits.size == 0) return boolConst(true)
        if (eqLits.size == 1) return boolTerm(eqLits[0])
        val gate = allocateBoolLit()
        val conj = IntArray(eqLits.size + 1)
        for (i in 0 until eqLits.size) {
            val d = eqLits[i]
            addPermanentClause(intArrayOf(gate xor 1, d))
            conj[i] = d xor 1
        }
        conj[eqLits.size] = gate
        addPermanentClause(conj)
        return boolTerm(gate)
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
                params = SearchSolveParams(maxDecisions = maxDecisions, restart = EmaSearchRestart()),
                booleanBranching = branching,
                observer = branching,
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
        val variable = search.allocateBoolean() ?: run {
            if (combinedControl()) throw CancellationException("SMT session interrupted")
            error("failed to allocate dynamic Boolean variable")
        }
        if (variable + 1 > allocatedBoolCount) allocatedBoolCount = variable + 1
        return variable shl 1
    }

    private fun syncAllocatedBools(literal: Int) {
        val variable = literal ushr 1
        if (variable + 1 > allocatedBoolCount) allocatedBoolCount = variable + 1
    }

    private fun flushPendingPermanentClauses(): Boolean {
        if (pendingPermanentClauses.isEmpty()) return true
        var i = 0
        while (i < pendingPermanentClauses.size) {
            if (rootUnsat) {
                pendingPermanentClauses.clear()
                return true
            }
            when (search.addLemma(SearchExplanation(pendingPermanentClauses[i]))) {
                ComponentResult.Consistent -> i++
                is ComponentResult.Conflict -> {
                    rootUnsat = true
                    pendingPermanentClauses.clear()
                    return true
                }
                ComponentResult.Indeterminate -> {
                    if (i > 0) {
                        val remaining = pendingPermanentClauses.size - i
                        for (j in 0 until remaining) {
                            pendingPermanentClauses[j] = pendingPermanentClauses[i + j]
                        }
                        while (pendingPermanentClauses.size > remaining) {
                            pendingPermanentClauses.removeAt(pendingPermanentClauses.lastIndex)
                        }
                    }
                    return false
                }
            }
        }
        pendingPermanentClauses.clear()
        return true
    }

    private fun addPermanentClause(literals: IntArray) {
        if (rootUnsat) return
        emittedPermanentClauses++
        if (pendingPermanentClauses.isNotEmpty()) {
            pendingPermanentClauses.add(literals.copyOf())
            return
        }
        when (search.addLemma(SearchExplanation(literals))) {
            ComponentResult.Consistent -> Unit
            is ComponentResult.Conflict -> rootUnsat = true
            ComponentResult.Indeterminate -> pendingPermanentClauses.add(literals.copyOf())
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
        bits: IntArray? = null,
    ): SmtTerm {
        val id = termSorts.size
        termSorts.add(sort)
        termBoolLit.add(boolLit)
        termCcNode.add(ccNode)
        termAffine.add(affine)
        termBits.add(bits)
        if (ccNode >= 0 && ccNodeToTermId.getOrDefault(ccNode, -1) < 0) {
            ccNodeToTermId.put(ccNode, id)
        }
        return SmtTerm(id, sort)
    }

    private fun boolTerm(literal: Int): SmtTerm =
        registerTerm(SmtTermSort.Bool, boolLit = literal, ccNode = -1, affine = null)

    private fun linearTerm(sort: SmtTermSort, affine: AffineForm): SmtTerm =
        registerTerm(sort, boolLit = -1, ccNode = -1, affine = affine)

    private fun shareIntVariable(variable: Int): Int = cc.addConstant(intSortId).also {
        ccNodeToIntVar.put(it, variable)
        sharer.shareIntTerm(it, variable)
    }

    private fun shareRealVariable(variable: Int): Int = cc.addConstant(realSortId).also {
        ccNodeToRealVar.put(it, variable)
        sharer.shareRealTerm(it, variable)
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
                        shareIntVariable(lira.addIntVariable(lower = affine.constant.num, upper = affine.constant.num))
                    }
                } else {
                    shareIntVariable(materializeAffineVar(affine, isReal = false))
                }
            }

            SmtTermSort.Real -> {
                val affine = requireNotNull(termAffine[term.id])
                if (affine.terms.isEmpty()) {
                    realConstCcCache.getOrPut(affine.constant) {
                        shareRealVariable(lira.addRealVariable(lower = affine.constant, upper = affine.constant))
                    }
                } else {
                    shareRealVariable(materializeAffineVar(affine, isReal = true))
                }
            }

            is SmtTermSort.BitVector -> {
                val bits = requireNotNull(termBits[term.id])
                val sortId = internSortId(term.sort)
                val constKey = constantBitStringOrNull(bits)
                if (constKey != null) {
                    bvConstCcCache.getOrPut(constKey) {
                        val created = cc.addConstant(sortId)
                        cc.markDistinctConstant(created, BV_DISTINCT_GROUP)
                        bvDomain.register(created, sortId, bits)
                        created
                    }
                } else {
                    val created = cc.addConstant(sortId)
                    bvDomain.register(created, sortId, bits)
                    created
                }
            }

            is SmtTermSort.Uninterpreted, is SmtTermSort.Array, is SmtTermSort.Datatype -> {
                error("uninterpreted, array, or datatype term ${term.id} is missing its congruence node")
            }
        }
        termCcNode[term.id] = node
        if (ccNodeToTermId.getOrDefault(node, -1) < 0) ccNodeToTermId.put(node, term.id)
        return node
    }

    private fun wrapCcTerm(ccNode: Int, sort: SmtTermSort, registerDatatypeTerm: Boolean = true): SmtTerm {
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

            is SmtTermSort.BitVector -> {
                val sortId = internSortId(sort)
                val bits = bvDomain.bitsOf(ccNode)
                    ?: IntArray(sort.width) { allocateBoolLit() }.also { bvDomain.register(ccNode, sortId, it) }
                registerTerm(sort, boolLit = -1, ccNode = ccNode, affine = null, bits = bits)
            }

            is SmtTermSort.Uninterpreted, is SmtTermSort.Array -> {
                registerTerm(sort, boolLit = -1, ccNode = ccNode, affine = null)
            }

            is SmtTermSort.Datatype -> {
                val sortId = internSortId(sort)
                if (registerDatatypeTerm) datatypes.registerTerm(ccNode, sortId, userTerm = true)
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
                    val variable = search.allocateBoolean()
                    if (variable == null) {
                        pendingBoolCcNodes.add(ccNode)
                        return
                    }
                    val lit = variable shl 1
                    syncAllocatedBools(lit)
                    linkBoolCcNode(ccNode, lit)
                }
            }

            else -> {
                val sort = idToSort.getOrNull(sortId)
                when {
                    sort is SmtTermSort.BitVector -> {
                        if (bvDomain.bitsOf(ccNode) == null) {
                            val bits = tryAllocateBvBits(sort.width)
                            if (bits == null) {
                                pendingBvCcNodes.add(ccNode)
                                return
                            }
                            bvDomain.register(ccNode, sortId, bits)
                        }
                    }

                    datatypes.isDatatypeSort(sortId) -> {
                        datatypes.registerTerm(ccNode, sortId, userTerm = false)
                    }
                }
            }
        }
    }

    private fun isFiniteSortId(sortId: Int): Boolean = when (val sort = idToSort.getOrNull(sortId)) {
        SmtTermSort.Bool, is SmtTermSort.BitVector -> true
        is SmtTermSort.Array -> isFiniteTermSort(sort.index) && isFiniteTermSort(sort.element)
        is SmtTermSort.Datatype -> datatypes.isFiniteSort(sortId)
        else -> false
    }

    private fun isFiniteTermSort(sort: SmtTermSort): Boolean = when (sort) {
        SmtTermSort.Bool, is SmtTermSort.BitVector -> true
        is SmtTermSort.Array -> isFiniteTermSort(sort.index) && isFiniteTermSort(sort.element)
        is SmtTermSort.Datatype -> sortIds[sort]?.let { datatypes.isFiniteSort(it) } ?: false
        else -> false
    }

    private fun constantBitStringOrNull(bits: IntArray): String? {
        val falseLit = trueLit xor 1
        val chars = CharArray(bits.size)
        for (i in bits.indices) {
            val lit = bits[i]
            chars[bits.size - 1 - i] = when (lit) {
                trueLit -> '1'
                falseLit -> '0'
                else -> return null
            }
        }
        return chars.concatToString()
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
        return boolTerm(lit)
    }

    private fun captureModelSnapshot(): SmtTermModel {
        // Materialize any lazily introduced array selects and datatype selectors into SmtTerm handles.
        val allSelects = ArrayList<SmtArraySelectEntry>(arraySelectEntries.size)
        allSelects.addAll(arraySelectEntries)
        val existingSelectTerms = IntHashSet()
        for (entry in arraySelectEntries) existingSelectTerms.add(entry.result.id)
        for ((resNode, arrNode, idxNode) in arrays.selectsSnapshot()) {
            val arrSort = idToSort.getOrNull(cc.sortOf(arrNode)) as? SmtTermSort.Array ?: continue
            val resTerm = wrapCcTerm(resNode, arrSort.element, registerDatatypeTerm = false)
            if (existingSelectTerms.add(resTerm.id)) {
                val arrTerm = wrapCcTerm(arrNode, arrSort, registerDatatypeTerm = false)
                val idxTerm = wrapCcTerm(idxNode, arrSort.index, registerDatatypeTerm = false)
                allSelects.add(SmtArraySelectEntry(result = resTerm, array = arrTerm, index = idxTerm))
            }
        }
        val dtSnap: DatatypeModelSnapshot = datatypes.snapshotModel()
        val allSelectors = ArrayList<SmtDatatypeSelectorEntry>(datatypeSelectorEntries.size)
        allSelectors.addAll(datatypeSelectorEntries)
        val existingSelectorTerms = IntHashSet()
        for (entry in datatypeSelectorEntries) existingSelectorTerms.add(entry.result.id)
        for (rec in dtSnap.selectorApplications) {
            val decl = datatypeDeclarations[rec.sortId] ?: continue
            val ctor = decl.constructors[rec.ctorIndex]
            val field = ctor.fields[rec.fieldIndex]
            val resTerm = wrapCcTerm(rec.term, field.sort, registerDatatypeTerm = false)
            if (existingSelectorTerms.add(resTerm.id)) {
                val argTerm = wrapCcTerm(rec.arg, decl.sort, registerDatatypeTerm = false)
                allSelectors.add(
                    SmtDatatypeSelectorEntry(
                        result = resTerm,
                        datatypeSort = decl.sort,
                        constructorIndex = rec.ctorIndex,
                        fieldIndex = rec.fieldIndex,
                        selectorName = field.name,
                        argument = argTerm,
                    ),
                )
            }
        }
        val totalBools = allocatedBoolCount
        val boolVals = BooleanArray(totalBools) { v -> search.boolValue(v) ?: false }
        val intVals = Array<BigInt?>(lira.intVarCount) { v -> lira.currentIntValue(v) ?: BIG_ZERO }
        val realVals = Array<BigFraction?>(lira.realVarCount) { v -> lira.currentRealValue(v) ?: BigFraction.ZERO }
        val ccSnap: CongruenceModel = cc.snapshotModel()
        val rawDatatypeRepValues = synthesizeDatatypeValues(ccSnap, dtSnap, boolVals, intVals, realVals)
        val affineSnapshot = termAffine.toList()
        val evalAffine: (Int) -> BigFraction? = { termId ->
            affineSnapshot.getOrNull(termId)?.evaluate(intVals, realVals)
        }
        val arrayCanonicalReps = synthesizeArrayCanonicalReps(
            ccSnap = ccSnap,
            boolVals = boolVals,
            evalAffine = evalAffine,
            allSelects = allSelects,
            datatypeRepValues = rawDatatypeRepValues,
        )
        val datatypeRepValues = canonicalizeDatatypeArrayFields(rawDatatypeRepValues, arrayCanonicalReps)
        val appsCopy = HashMap<Int, List<Pair<List<SmtTerm>, SmtTerm>>>(functionApps.size * 2)
        for ((symId, list) in functionApps) appsCopy[symId] = list.toList()
        return SmtTermModel(
            boolValues = boolVals,
            termBoolLiteral = termBoolLit.toIntArray(),
            termCcNode = termCcNode.toIntArray(),
            termAffineEvaluator = evalAffine,
            congruence = ccSnap,
            functionApps = appsCopy,
            arraySelects = allSelects,
            arrayStores = arrayStoreEntries.toList(),
            datatypeSelectors = allSelectors,
            datatypeRepValues = datatypeRepValues,
            termBitLiterals = Array(termBits.size) { termBits[it] },
            arrayCanonicalReps = arrayCanonicalReps,
        )
    }

    private fun synthesizeArrayCanonicalReps(
        ccSnap: CongruenceModel,
        boolVals: BooleanArray,
        evalAffine: (Int) -> BigFraction?,
        allSelects: List<SmtArraySelectEntry>,
        datatypeRepValues: Map<Int, SmtTermValue.Datatype>,
    ): IntArray {
        val repsBySortId = MutableIntObjectMap<IntArrayList>()
        val seenReps = IntHashSet()
        val sortIdsList = IntArrayList()
        for (node in 0 until ccSnap.termCount) {
            val sortId = ccSnap.sortOf(node)
            if (idToSort.getOrNull(sortId) !is SmtTermSort.Array) continue
            val rep = ccSnap.representative(node)
            if (!seenReps.add(rep)) continue
            var list = repsBySortId[sortId]
            if (list == null) {
                list = IntArrayList(4)
                repsBySortId.put(sortId, list)
                sortIdsList.add(sortId)
            }
            list.add(rep)
        }
        if (sortIdsList.size == 0) return IntArray(0)

        val selectsByRep = MutableIntObjectMap<ArrayList<SmtArraySelectEntry>>()
        for (sel in allSelects) {
            val ccNode = termCcNode[sel.array.id]
            if (ccNode !in 0 until ccSnap.termCount) continue
            val rep = ccSnap.representative(ccNode)
            val list = selectsByRep[rep] ?: ArrayList<SmtArraySelectEntry>(2).also { selectsByRep.put(rep, it) }
            list.add(sel)
        }
        val storeByResultRep = MutableIntObjectMap<SmtArrayStoreEntry>()
        for (st in arrayStoreEntries) {
            val resNode = termCcNode[st.result.id]
            val baseNode = termCcNode[st.base.id]
            if (resNode !in 0 until ccSnap.termCount || baseNode !in 0 until ccSnap.termCount) continue
            val rep = ccSnap.representative(resNode)
            val baseRep = ccSnap.representative(baseNode)
            if (rep != baseRep && storeByResultRep[rep] == null) {
                storeByResultRep.put(rep, st)
            }
        }

        val orderedSortIds = ArrayList<Int>(sortIdsList.size).apply {
            for (i in 0 until sortIdsList.size) add(sortIdsList[i])
            sortWith(compareBy({ arraySortDepth(idToSort[it]) }, { it }))
        }

        val concreteByRep = HashMap<Int, CanonicalArrayValue>(seenReps.size * 2)
        val canonicalReps = IntArray(ccSnap.termCount) { it }
        val baseDatatypeValues = computeBaseDatatypeValues()

        fun defaultElementKey(sort: SmtTermSort): Any = when (sort) {
            SmtTermSort.Bool -> false
            SmtTermSort.Int -> BIG_ZERO
            SmtTermSort.Real -> BigFraction.ZERO
            is SmtTermSort.BitVector -> "0".repeat(sort.width)
            is SmtTermSort.Uninterpreted -> -1
            is SmtTermSort.Array -> CanonicalArrayValue(sort, emptyMap())
            is SmtTermSort.Datatype -> sortIds[sort]?.let { baseDatatypeValues[it] } ?: Unit
        }

        fun termValueKey(term: SmtTerm): Any = when (val sort = term.sort) {
            SmtTermSort.Bool -> {
                val lit = termBoolLit[term.id]
                val variable = lit ushr 1
                val assigned = if (variable in boolVals.indices) boolVals[variable] else false
                if ((lit and 1) == 0) assigned else !assigned
            }

            SmtTermSort.Int -> evalAffine(term.id)?.num ?: BIG_ZERO
            SmtTermSort.Real -> evalAffine(term.id) ?: BigFraction.ZERO
            is SmtTermSort.BitVector -> evalBitString(requireNotNull(termBits[term.id]), boolVals)
            is SmtTermSort.Uninterpreted -> {
                val node = termCcNode[term.id]
                if (node in 0 until ccSnap.termCount) ccSnap.representative(node) else -1
            }

            is SmtTermSort.Datatype -> {
                val node = termCcNode[term.id]
                val rep = if (node in 0 until ccSnap.termCount) ccSnap.representative(node) else -1
                datatypeRepValues[rep] ?: rep
            }

            is SmtTermSort.Array -> {
                val node = termCcNode[term.id]
                val rep = if (node in 0 until ccSnap.termCount) ccSnap.representative(node) else -1
                concreteByRep[rep] ?: CanonicalArrayValue(sort, emptyMap())
            }
        }

        val building = IntHashSet()
        fun buildArrayValue(sort: SmtTermSort.Array, rep: Int): CanonicalArrayValue {
            concreteByRep[rep]?.let { return it }
            if (!building.add(rep)) return CanonicalArrayValue(sort, emptyMap())
            val result = try {
                val defaultElem = defaultElementKey(sort.element)
                val store = storeByResultRep[rep]
                val entryMap = LinkedHashMap<Any, Any>()
                if (store != null) {
                    val baseRep = ccSnap.representative(termCcNode[store.base.id])
                    if (baseRep !in building) {
                        for ((k, v) in buildArrayValue(sort, baseRep).entries) entryMap[k] = v
                    }
                }
                selectsByRep[rep]?.forEach { sel ->
                    val idxKey = termValueKey(sel.index)
                    val elemKey = termValueKey(sel.result)
                    if (elemKey == defaultElem) entryMap.remove(idxKey) else entryMap[idxKey] = elemKey
                }
                if (store != null) {
                    val idxKey = termValueKey(store.index)
                    val elemKey = termValueKey(store.value)
                    if (elemKey == defaultElem) entryMap.remove(idxKey) else entryMap[idxKey] = elemKey
                }
                CanonicalArrayValue(sort, entryMap)
            } finally {
                building.remove(rep)
            }
            concreteByRep[rep] = result
            return result
        }

        for (sortId in orderedSortIds) {
            val sort = idToSort[sortId] as SmtTermSort.Array
            val reps = repsBySortId[sortId] ?: continue
            val sortedReps = reps.toIntArray().also { it.sort() }
            val canonicalByValue = HashMap<CanonicalArrayValue, Int>(sortedReps.size * 2)
            for (rep in sortedReps) {
                val value = buildArrayValue(sort, rep)
                val canonical = canonicalByValue.getOrPut(value) { rep }
                canonicalReps[rep] = canonical
            }
        }
        return canonicalReps
    }

    private fun arraySortDepth(sort: SmtTermSort): Int = when (sort) {
        is SmtTermSort.Array -> 1 + maxOf(arraySortDepth(sort.index), arraySortDepth(sort.element))
        else -> 0
    }

    private fun computeBaseDatatypeValues(): Map<Int, SmtTermValue.Datatype> {
        if (datatypeDeclarations.isEmpty()) return emptyMap()
        val baseValues = HashMap<Int, SmtTermValue.Datatype>(datatypeDeclarations.size * 2)
        fun defaultField(sort: SmtTermSort): SmtTermValue? = when (sort) {
            SmtTermSort.Bool -> SmtTermValue.Bool(false)
            SmtTermSort.Int -> SmtTermValue.Int(BIG_ZERO)
            SmtTermSort.Real -> SmtTermValue.Real(BigFraction.ZERO)
            is SmtTermSort.BitVector -> SmtTermValue.BitVector("0".repeat(sort.width))
            is SmtTermSort.Uninterpreted -> SmtTermValue.Uninterpreted(sort, -1)
            is SmtTermSort.Array -> SmtTermValue.Array(sort, -1)
            is SmtTermSort.Datatype -> sortIds[sort]?.let { baseValues[it] }
        }
        var progress = true
        while (progress) {
            progress = false
            for ((sortId, decl) in datatypeDeclarations) {
                if (sortId in baseValues) continue
                for (ctor in decl.constructors) {
                    val args = ArrayList<SmtTermValue>(ctor.fields.size)
                    var ok = true
                    for (field in ctor.fields) {
                        val v = defaultField(field.sort)
                        if (v == null) {
                            ok = false
                            break
                        }
                        args.add(v)
                    }
                    if (ok) {
                        baseValues[sortId] = SmtTermValue.Datatype(decl.sort, ctor.name, args)
                        progress = true
                        break
                    }
                }
            }
        }
        return baseValues
    }

    private fun canonicalizeDatatypeArrayFields(
        datatypeRepValues: Map<Int, SmtTermValue.Datatype>,
        arrayCanonicalReps: IntArray,
    ): Map<Int, SmtTermValue.Datatype> {
        if (datatypeRepValues.isEmpty() || arrayCanonicalReps.isEmpty()) return datatypeRepValues
        fun rewriteValue(value: SmtTermValue): SmtTermValue = when (value) {
            is SmtTermValue.Array -> {
                val rep = value.representative
                val canonical = if (rep in arrayCanonicalReps.indices) arrayCanonicalReps[rep] else rep
                if (canonical == rep) value else SmtTermValue.Array(value.sort, canonical)
            }

            is SmtTermValue.Datatype -> {
                var changed = false
                val rewritten = ArrayList<SmtTermValue>(value.arguments.size)
                for (arg in value.arguments) {
                    val next = rewriteValue(arg)
                    if (next !== arg) changed = true
                    rewritten.add(next)
                }
                if (changed) SmtTermValue.Datatype(value.sort, value.constructor, rewritten) else value
            }

            else -> value
        }
        val out = HashMap<Int, SmtTermValue.Datatype>(datatypeRepValues.size * 2)
        for ((rep, dtVal) in datatypeRepValues) {
            out[rep] = rewriteValue(dtVal) as SmtTermValue.Datatype
        }
        return out
    }

    private fun synthesizeDatatypeValues(
        ccSnap: CongruenceModel,
        dtSnap: DatatypeModelSnapshot,
        boolVals: BooleanArray,
        intVals: Array<BigInt?>,
        realVals: Array<BigFraction?>,
    ): Map<Int, SmtTermValue.Datatype> {
        if (datatypeDeclarations.isEmpty()) return emptyMap()

        // Map E-class representatives to scalar values for dynamic/unwrapped constructor fields.
        val repToBoolVal = MutableIntIntMap()
        repToBoolVal.put(ccSnap.representative(ccTrue), 1)
        repToBoolVal.put(ccSnap.representative(ccFalse), 0)
        val repToIntVal = MutableIntObjectMap<BigInt>()
        val repToRealVal = MutableIntObjectMap<BigFraction>()
        val repToBvVal = MutableIntObjectMap<String>()
        var maxInt = BIG_ZERO
        for (v in intVals) {
            if (v != null && v > maxInt) maxInt = v
        }
        var maxReal = BigFraction.ZERO
        for (v in realVals) {
            if (v != null && v > maxReal) maxReal = v
        }
        val dtRepSort = MutableIntIntMap()
        val dtReps = IntArrayList()
        for (node in 0 until ccSnap.termCount) {
            val rep = ccSnap.representative(node)
            val sortId = ccSnap.sortOf(node)
            when (sortId) {
                boolSortId -> {
                    if (repToBoolVal.getOrDefault(rep, -1) < 0) {
                        val lit = boolDomain.boolLitOf(node)
                        if (lit >= 0) {
                            val assigned = search.boolValue(lit ushr 1) ?: false
                            val truth = if ((lit and 1) == 0) assigned else !assigned
                            repToBoolVal.put(rep, if (truth) 1 else 0)
                        }
                    }
                }

                intSortId -> {
                    val v = ccNodeToIntVar.getOrDefault(node, -1)
                    if (v >= 0 && repToIntVal[rep] == null) {
                        repToIntVal.put(rep, intVals.getOrNull(v) ?: BIG_ZERO)
                    }
                }

                realSortId -> {
                    val v = ccNodeToRealVar.getOrDefault(node, -1)
                    if (v >= 0 && repToRealVal[rep] == null) {
                        repToRealVal.put(rep, realVals.getOrNull(v) ?: BigFraction.ZERO)
                    }
                }

                else -> {
                    val nodeSort = idToSort.getOrNull(sortId)
                    if (nodeSort is SmtTermSort.BitVector) {
                        if (repToBvVal[rep] == null) {
                            bvDomain.bitsOf(node)?.let { bits ->
                                repToBvVal.put(rep, evalBitString(bits, boolVals))
                            }
                        }
                    } else if (sortId in datatypeDeclarations && dtRepSort.getOrDefault(rep, -1) < 0) {
                        dtRepSort.put(rep, sortId)
                        dtReps.add(rep)
                    }
                }
            }
        }
        if (dtReps.isEmpty()) return emptyMap()

        // Compute minimal well-founded base values and their tree depths for every declared datatype sort.
        val baseValues = HashMap<Int, SmtTermValue.Datatype>(datatypeDeclarations.size * 2)
        val baseDepths = MutableIntIntMap()
        fun defaultFieldValue(sort: SmtTermSort): SmtTermValue? = when (sort) {
            SmtTermSort.Bool -> SmtTermValue.Bool(false)
            SmtTermSort.Int -> SmtTermValue.Int(BIG_ZERO)
            SmtTermSort.Real -> SmtTermValue.Real(BigFraction.ZERO)
            is SmtTermSort.BitVector -> SmtTermValue.BitVector("0".repeat(sort.width))
            is SmtTermSort.Uninterpreted -> SmtTermValue.Uninterpreted(sort, -1)
            is SmtTermSort.Array -> SmtTermValue.Array(sort, -1)
            is SmtTermSort.Datatype -> sortIds[sort]?.let { baseValues[it] }
        }
        fun defaultFieldDepth(sort: SmtTermSort): Int = when (sort) {
            is SmtTermSort.Datatype -> sortIds[sort]?.let { baseDepths.getOrDefault(it, 0) } ?: 0
            else -> -1
        }
        var maxBaseDepth = 0
        var baseProgress = true
        while (baseProgress) {
            baseProgress = false
            for ((sortId, decl) in datatypeDeclarations) {
                if (sortId in baseValues) continue
                for (ctor in decl.constructors) {
                    val args = ArrayList<SmtTermValue>(ctor.fields.size)
                    var ok = true
                    var depth = 0
                    for (field in ctor.fields) {
                        val v = defaultFieldValue(field.sort)
                        if (v == null) {
                            ok = false
                            break
                        }
                        args.add(v)
                        val fd = defaultFieldDepth(field.sort)
                        if (fd + 1 > depth) depth = fd + 1
                    }
                    if (ok) {
                        baseValues[sortId] = SmtTermValue.Datatype(decl.sort, ctor.name, args)
                        baseDepths.put(sortId, depth)
                        if (depth > maxBaseDepth) maxBaseDepth = depth
                        baseProgress = true
                        break
                    }
                }
            }
        }

        // Topological bottom-up order and longest path height over the acyclic constructor DAG.
        val state = MutableIntIntMap()
        val postOrder = IntArrayList(dtReps.size)
        val dfsNode = IntArrayList()
        val dfsIdx = IntArrayList()
        for (i in 0 until dtReps.size) {
            val start = dtReps[i]
            if (state.getOrDefault(start, 0) != 0) continue
            state.put(start, 1)
            dfsNode.add(start)
            dfsIdx.add(0)
            while (dfsNode.size > 0) {
                val top = dfsNode.size - 1
                val cur = dfsNode[top]
                val app = dtSnap.constructorForRep(cur)
                val fIdx = dfsIdx[top]
                if (app == null || fIdx >= app.args.size) {
                    dfsNode.truncateTo(top)
                    dfsIdx.truncateTo(top)
                    state.put(cur, 2)
                    postOrder.add(cur)
                    continue
                }
                dfsIdx[top] = fIdx + 1
                val arg = app.args[fIdx]
                if (ccSnap.sortOf(arg) !in datatypeDeclarations) continue
                val childRep = ccSnap.representative(arg)
                if (state.getOrDefault(childRep, 0) == 0) {
                    state.put(childRep, 1)
                    dfsNode.add(childRep)
                    dfsIdx.add(0)
                }
            }
        }

        val heights = MutableIntIntMap()
        val hasFreeDescendant = MutableIntIntMap()
        var maxConcreteDepth = maxBaseDepth
        var maxFreeHeight = 0
        for (i in 0 until postOrder.size) {
            val rep = postOrder[i]
            val app = dtSnap.constructorForRep(rep)
            var h = 0
            var hasFree = app == null
            if (app != null) {
                for (arg in app.args) {
                    if (ccSnap.sortOf(arg) in datatypeDeclarations) {
                        val childRep = ccSnap.representative(arg)
                        val ch = heights.getOrDefault(childRep, 0) + 1
                        if (ch > h) h = ch
                        if (hasFreeDescendant.getOrDefault(childRep, 0) == 1) hasFree = true
                    }
                }
            }
            heights.put(rep, h)
            hasFreeDescendant.put(rep, if (hasFree) 1 else 0)
            if (hasFree) {
                if (h > maxFreeHeight) maxFreeHeight = h
            } else {
                val depth = h + maxBaseDepth
                if (depth > maxConcreteDepth) maxConcreteDepth = depth
            }
        }

        // Assign distinct values to constructor-free infinite E-classes using disjoint depth bands,
        // extending each recursive sort's previous witness so shared spines stay linear in size.
        val repValues = HashMap<Int, SmtTermValue.Datatype>(dtReps.size * 2)
        val cycleCache = HashMap<Int, List<RecursiveCycleStep>?>()
        val lastWitness = HashMap<Int, Pair<SmtTermValue.Datatype, Int>>()
        var freshIndex = 0
        var nextMinDepth = maxConcreteDepth + 1
        for (i in 0 until postOrder.size) {
            val rep = postOrder[i]
            if (dtSnap.constructorForRep(rep) != null) continue
            val sortId = dtRepSort.getOrDefault(rep, -1)
            val decl = datatypeDeclarations[sortId] ?: continue
            val k = freshIndex++
            val base = baseValues.getValue(sortId)
            val value = if (datatypes.isRecursiveSort(sortId)) {
                val cycle = cycleCache.getOrPut(sortId) { findRecursiveCycle(sortId) }
                if (cycle != null) {
                    val previous = lastWitness[sortId]
                    var cur = previous?.first ?: base
                    var curDepth = previous?.second ?: baseDepths.getOrDefault(sortId, 0)
                    while (curDepth < nextMinDepth) {
                        for (step in cycle.asReversed()) {
                            val stepDecl = datatypeDeclarations.getValue(step.sortId)
                            val ctor = stepDecl.constructors[step.ctorIndex]
                            var nextDepth = curDepth + 1
                            val args = List(ctor.fields.size) { f ->
                                if (f == step.fieldIndex) {
                                    cur
                                } else {
                                    val fd = defaultFieldDepth(ctor.fields[f].sort)
                                    if (fd + 1 > nextDepth) nextDepth = fd + 1
                                    defaultFieldValue(ctor.fields[f].sort)!!
                                }
                            }
                            cur = SmtTermValue.Datatype(stepDecl.sort, ctor.name, args)
                            curDepth = nextDepth
                        }
                    }
                    lastWitness[sortId] = cur to curDepth
                    nextMinDepth = curDepth + maxFreeHeight + 1
                    cur
                } else {
                    buildFreshNonRecursiveDatatypeValue(decl, base, k, maxInt, maxReal, ::defaultFieldValue)
                }
            } else {
                buildFreshNonRecursiveDatatypeValue(decl, base, k, maxInt, maxReal, ::defaultFieldValue)
            }
            repValues[rep] = value
        }

        // Reconstruct constructor-backed E-classes bottom-up in topological order.
        for (i in 0 until postOrder.size) {
            val rep = postOrder[i]
            val app = dtSnap.constructorForRep(rep) ?: continue
            val decl = datatypeDeclarations[app.sortId] ?: continue
            val ctor = decl.constructors[app.ctorIndex]
            val args = List(ctor.fields.size) { f ->
                val arg = app.args[f]
                val argRep = ccSnap.representative(arg)
                when (val fieldSort = ctor.fields[f].sort) {
                    SmtTermSort.Bool -> SmtTermValue.Bool(repToBoolVal.getOrDefault(argRep, 0) == 1)
                    SmtTermSort.Int -> SmtTermValue.Int(repToIntVal[argRep] ?: BIG_ZERO)
                    SmtTermSort.Real -> SmtTermValue.Real(repToRealVal[argRep] ?: BigFraction.ZERO)
                    is SmtTermSort.BitVector ->
                        SmtTermValue.BitVector(repToBvVal[argRep] ?: "0".repeat(fieldSort.width))
                    is SmtTermSort.Uninterpreted -> SmtTermValue.Uninterpreted(fieldSort, argRep)
                    is SmtTermSort.Array -> SmtTermValue.Array(fieldSort, argRep)
                    is SmtTermSort.Datatype -> repValues[argRep]
                        ?: baseValues.getValue(sortIds.getValue(fieldSort))
                }
            }
            repValues[rep] = SmtTermValue.Datatype(decl.sort, ctor.name, args)
        }
        return repValues
    }

    private fun findRecursiveCycle(startSortId: Int): List<RecursiveCycleStep>? {
        val visited = IntHashSet()
        val parent = HashMap<Int, Pair<Int, RecursiveCycleStep>>()
        val queue = ArrayDeque<Int>()
        queue.addLast(startSortId)
        while (queue.isNotEmpty()) {
            val cur = queue.removeFirst()
            val decl = datatypeDeclarations[cur] ?: continue
            for (c in decl.constructors.indices) {
                val ctor = decl.constructors[c]
                for (f in ctor.fields.indices) {
                    val targetSort = ctor.fields[f].sort as? SmtTermSort.Datatype ?: continue
                    val targetId = sortIds[targetSort] ?: continue
                    val step = RecursiveCycleStep(cur, c, f)
                    if (targetId == startSortId) {
                        val path = ArrayList<RecursiveCycleStep>()
                        path.add(step)
                        var node = cur
                        while (node != startSortId) {
                            val (prev, prevStep) = parent.getValue(node)
                            path.add(prevStep)
                            node = prev
                        }
                        path.reverse()
                        return path
                    }
                    if (visited.add(targetId)) {
                        parent[targetId] = cur to step
                        queue.addLast(targetId)
                    }
                }
            }
        }
        return null
    }

    private fun buildFreshNonRecursiveDatatypeValue(
        decl: SmtDatatypeDeclaration,
        fallback: SmtTermValue.Datatype,
        freshIndex: Int,
        maxInt: BigInt,
        maxReal: BigFraction,
        defaultFieldValue: (SmtTermSort) -> SmtTermValue?,
    ): SmtTermValue.Datatype {
        val offset = bigIntOf(freshIndex.toLong() + 1L)
        for (ctor in decl.constructors) {
            val infField = ctor.fields.indexOfFirst { field ->
                field.sort == SmtTermSort.Int ||
                    field.sort == SmtTermSort.Real ||
                    field.sort is SmtTermSort.Uninterpreted ||
                    field.sort is SmtTermSort.Array
            }
            if (infField < 0) continue
            val args = List(ctor.fields.size) { f ->
                val fieldSort = ctor.fields[f].sort
                if (f != infField) {
                    defaultFieldValue(fieldSort) ?: return fallback
                } else {
                    when (fieldSort) {
                        SmtTermSort.Int -> SmtTermValue.Int(maxInt + offset)
                        SmtTermSort.Real -> SmtTermValue.Real(maxReal + BigFraction.of(offset, BIG_ONE))
                        is SmtTermSort.Uninterpreted -> SmtTermValue.Uninterpreted(fieldSort, -(freshIndex + 2))
                        is SmtTermSort.Array -> SmtTermValue.Array(fieldSort, -(freshIndex + 2))
                        else -> defaultFieldValue(fieldSort) ?: return fallback
                    }
                }
            }
            return SmtTermValue.Datatype(decl.sort, ctor.name, args)
        }
        return fallback
    }

    private data class CanonicalArrayValue(
        val sort: SmtTermSort.Array,
        val entries: Map<Any, Any>,
    )

    private data class RecursiveCycleStep(val sortId: Int, val ctorIndex: Int, val fieldIndex: Int)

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

    private fun evalBitString(bits: IntArray, boolVals: BooleanArray): String {
        val chars = CharArray(bits.size)
        for (i in bits.indices) {
            val lit = bits[i]
            val v = lit ushr 1
            val assigned = if (v < boolVals.size) boolVals[v] else false
            val truth = if ((lit and 1) == 0) assigned else !assigned
            chars[bits.size - 1 - i] = if (truth) '1' else '0'
        }
        return chars.concatToString()
    }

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
        private var pendingSplit: List<SearchDecision.Bool>? = null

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
            return split.takeIf { context.boolValue(it[0].literal ushr 1) == null }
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
        const val BV_DISTINCT_GROUP = 1
        const val ITE_GATE_CLAUSES = 4L
        const val XOR_GATE_CLAUSES = 4L
    }
}
