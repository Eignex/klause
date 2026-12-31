package com.eignex.klause.theory.smt

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.holds
import com.eignex.klause.lowering.BitVectorCircuit
import com.eignex.klause.lowering.GateClauses
import com.eignex.klause.lowering.IntBitSlice
import com.eignex.klause.lowering.LiteralGates
import com.eignex.klause.lowering.ProblemRecorder
import com.eignex.klause.lowering.SliceTree
import com.eignex.klause.lowering.allBits
import com.eignex.klause.lowering.asIntArrayOrNull
import com.eignex.klause.lowering.forEachBit
import com.eignex.klause.lowering.intBitSliceOf
import com.eignex.klause.lowering.toIntArray
import com.eignex.klause.lp.BranchCell
import com.eignex.klause.propagation.PseudoBooleanComponent
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.AssumptionQuery
import com.eignex.klause.solver.search.AssumptionSearchResult
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.HeuristicBooleanBranching
import com.eignex.klause.solver.search.LiteralSplitComponent
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchDecisionBudget
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchLearnedConflict
import com.eignex.klause.solver.search.SearchLearnedDbParams
import com.eignex.klause.solver.search.SearchRealValue
import com.eignex.klause.solver.search.SearchRestartPolicy
import com.eignex.klause.solver.search.SearchRunObserver
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.search.SearchValueKey
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.rawBoolValue
import com.eignex.klause.solver.search.rawLiteralTruth
import com.eignex.klause.theory.euf.ArrayTheoryComponent
import com.eignex.klause.theory.euf.CongruenceClosureComponent
import com.eignex.klause.theory.euf.CongruenceModel
import com.eignex.klause.theory.euf.DatatypeConstructorSpec
import com.eignex.klause.theory.euf.DatatypeModelSnapshot
import com.eignex.klause.theory.euf.DatatypeTheoryComponent
import com.eignex.klause.theory.euf.EqualitySharingComponent
import com.eignex.klause.theory.qflra.IncrementalLiraComponent
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.pollStop
import com.eignex.klause.util.unboundStopControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.toSortedIntArray
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLong
import kotlin.coroutines.cancellation.CancellationException
import kotlin.random.Random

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
 * @param recorder Takes the Booleans, columns, clauses, rows and products of the session in place of its search. Such a
 *   session only lowers terms over Booleans, words, numbers, free sorts, arrays, datatypes and uninterpreted functions.
 *   It states every word operation in full, leaves the congruence of its functions and all that arrays and datatypes
 *   hold to its caller, and answers no query.
 * @param eagerWordClauses The clauses that may state words at once. Past them an operation or equality is stated when
 *   the search needs it.
 * @param datatypeLayout Lays out the datatype sorts that the terms of a recording session reach.
 * @param learnedClauseLimit Retained non-permanent learned-clause cap applied at restart boundaries.
 * @param lowConflictClauseGrowth Clause-count growth within one run that triggers a low-conflict restart.
 */
class SmtTermSession internal constructor(
    private val cancellation: ExecutionControl,
    private val recorder: ProblemRecorder?,
    private val eagerWordClauses: Long = SmtTuning.EAGER_BV_CLAUSE_BUDGET,
    datatypeLayout: ((SmtTermSort.Datatype) -> SmtDatatypeLayout)? = null,
    private val learnedClauseLimit: Int = SmtTuning.LEARNED_CLAUSE_LIMIT,
    private val lowConflictClauseGrowth: Int = SmtTuning.LOW_CONFLICT_RESTART_CLAUSE_GROWTH,
) : AutoCloseable {
    /** Open a session with the standard search configuration. */
    constructor(cancellation: ExecutionControl = ExecutionControl.Never) : this(cancellation, recorder = null)

    private var queryStop: ExecutionControl = ExecutionControl.Never
    private var hasOpenQuery: Boolean = false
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
    private lateinit var indicators: IndicatorComparisons
    private lateinit var sharer: EqualitySharingComponent
    private lateinit var bvDomain: BitVectorDomainComponent
    private lateinit var arrays: ArrayTheoryComponent
    private lateinit var datatypes: DatatypeTheoryComponent
    private lateinit var boolDomain: BoolDomainComponent
    private lateinit var nonlinear: IncrementalNonlinearComponent
    private lateinit var lazyBv: IncrementalBitVectorOpComponent
    private lateinit var atoms: SearchAtomRegistry
    private lateinit var relevant: SmtBranching
    private val arithmeticVariables = IntHashSet()
    private lateinit var focusedBranching: HeuristicBooleanBranching
    private lateinit var comparisonBranching: HeuristicBooleanBranching
    private lateinit var search: SearchSession

    internal val gateClauses = GateClauses(::allocateBoolLit, ::addPermanentClause)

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
    private val termBits = ArrayList<IntBitSlice?>()
    private val bvIntChannels = HashMap<IntArrayKey, BvIntChannel>()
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

    // Of a recording session: the result of each application by its symbol and the values of its arguments, the terms
    // of each free sort that own an identity column, the words that an equality compared, and the gates by operands and
    // operator.
    private val recordedResults = HashMap<Pair<Int, List<Any>>, SmtTerm>()
    private val identities = LinkedHashMap<SmtTermSort, ArrayList<SmtTerm>>()
    private val comparedWords = ArrayList<ComparedWords>()
    private val recordedGates = HashMap<List<Int>, Int>()

    // The arrays and the datatypes of a recording session.
    internal val recordedArrays = SmtRecordedArrays()
    internal val recordedDatatypes = SmtRecordedDatatypes(datatypeLayout) {
        combinedControl.charge(1L)
        throwIfInterrupted()
    }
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
    private val pendingPermanentClauses = PendingLemmaQueue()

    /** Current assertion scope depth (`0` at root). */
    val scopeDepth: Int get() = scopes.size - 1

    /** Number of learned clauses currently retained in the underlying [SearchSession]. */
    val learnedClauseCount: Int get() = search.learnedClauseCount

    internal val permanentClauseCount: Long
        get() = emittedPermanentClauses + lazyBv.blastedClauseCount + bvDomain.statedClauseCount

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

    // Work is measured only under a work limit.
    internal var lastCheckWork: Long = 0L
        private set
    internal var lastCheckRefinements: Int = 0
        private set

    // The refinements of the open check, or of the last one.
    internal val checkRefinements: Int get() = if (hasOpenQuery) nonlinear.queryRefinements else lastCheckRefinements

    // How far the cost of the last check falls among the points that keep the choices of its model.
    internal var lastCheckOptimum: BranchCell.Optimum? = null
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
        val pseudoBoolean = PseudoBooleanComponent()
        indicators = IndicatorComparisons(pseudoBoolean, ::allocateBoolLit, ::addPermanentClause)
        sharer = EqualitySharingComponent(cc, lira)
        boolDomain = BoolDomainComponent(cc)
        nonlinear = IncrementalNonlinearComponent(lira, sharer, ::syncAllocatedBools)
        lazyBv = IncrementalBitVectorOpComponent(::syncAllocatedBools) { variable ->
            !arithmeticVariables.isEmpty() && variable in arithmeticVariables && lira.comparisonValue(variable shl 1)
        }
        bvDomain = BitVectorDomainComponent(
            cc = cc,
            onBoolAllocated = ::syncAllocatedBools,
            remainingEagerClauses = { eagerWordClauses - permanentClauseCount },
        ) { literal -> completedTruth(literal) }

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
        relevant = SmtBranching()
        arithmeticVariables.clear()
        focusedBranching = HeuristicBooleanBranching(relevant, 0, Random(0), ByteArray(0), atoms)
        comparisonBranching = HeuristicBooleanBranching(atoms = atoms, prioritizeSourceBools = false)
        search = SearchComponentSet(
            listOf(cc, pseudoBoolean, lira, sharer, lazyBv, bvDomain, arrays, datatypes, boolDomain, nonlinear),
        ).session(
            cancellation = combinedControl,
            learnedDb = SearchLearnedDbParams(maxClauses = learnedClauseLimit),
            atoms = atoms,
        )
        val watches = search.indexBooleanWatches(cc, pseudoBoolean, lira, datatypes)
        cc.watchedBooleans = watches.forRecipient(cc)
        pseudoBoolean.watchedBooleans = watches.forRecipient(pseudoBoolean)
        lira.watchedBooleans = watches.forRecipient(lira)
        datatypes.watchedBooleans = watches.forRecipient(datatypes)
        when (search.initialize()) {
            ComponentResult.Consistent -> Unit
            ComponentResult.Indeterminate -> failed("failed to initialize SMT search session")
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
        bvIntChannels.clear()
        intConstCcCache.clear()
        realConstCcCache.clear()
        bvConstCcCache.clear()
        ccNodeToIntVar.clear()
        ccNodeToRealVar.clear()
        ccNodeToTermId.clear()
        functionSymbols.clear()
        functionApps.clear()
        recordedResults.clear()
        identities.clear()
        comparedWords.clear()
        recordedArrays.clear()
        recordedDatatypes.clear()
        arraySelectEntries.clear()
        arrayStoreEntries.clear()
        datatypeDeclarations.clear()
        datatypeSelectorEntries.clear()

        boolConstTrueTerm = registerTerm(SmtTermSort.Bool, boolLit = trueLit, ccNode = ccTrue)
        boolConstFalseTerm = registerTerm(SmtTermSort.Bool, boolLit = trueLit xor 1, ccNode = ccFalse)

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
                registerTerm(sort, boolLit = lit)
            }

            SmtTermSort.Int -> {
                linearTerm(sort, AffineForm.singleInt(addIntColumn()))
            }

            SmtTermSort.Real -> {
                linearTerm(sort, AffineForm.singleReal(addRealColumn()))
            }

            is SmtTermSort.BitVector -> {
                // Grows with the bits it holds, so that a stop ends a very wide word before its storage exists.
                val bits = IntArrayList()
                repeat(sort.width) { bits.add(allocateBoolLit()) }
                registerTerm(sort, bits = bits.toIntArray())
            }

            is SmtTermSort.Uninterpreted, is SmtTermSort.Array -> {
                if (recorder != null && sort is SmtTermSort.Array) {
                    recordedArrays.add(registerTerm(sort), SmtArrayNode.Free)
                } else if (recorder != null) {
                    // The caller raises the bound once it knows how many values the sort needs.
                    val identity = AffineForm.singleInt(addIntColumn(BIG_ZERO, BIG_ZERO))
                    linearTerm(sort, identity).also { identities.getOrPut(sort) { ArrayList() }.add(it) }
                } else {
                    registerTerm(sort, ccNode = cc.addConstant(sortId))
                }
            }

            is SmtTermSort.Datatype -> {
                if (recorder != null) return recordedDatatype(sort)
                require(datatypes.isDatatypeSort(sortId)) { "undeclared datatype sort $sort" }
                val node = cc.addConstant(sortId)
                datatypes.registerTerm(node, sortId, userTerm = true)
                registerTerm(sort, ccNode = node)
            }
        }
    }

    private fun recordedDatatype(sort: SmtTermSort.Datatype): SmtTerm {
        val layout = recordedDatatypes.layoutOf(sort)
        if (!layout.isEnumeration) return recordedDatatypes.add(registerTerm(sort), layout, constructor = -1).term
        if (layout.constantCount == 1) return enumerated(sort, 0)
        val last = bigIntOf(layout.constantCount - 1L)
        return linearTerm(sort, AffineForm.singleInt(addIntColumn(BIG_ZERO, last)))
    }

    // The value of an enumeration that a constructor stands for.
    private fun enumerated(sort: SmtTermSort.Datatype, constructor: Int): SmtTerm =
        linearTerm(sort, AffineForm.constant(BigFraction.of(constructor.toLong(), 1L), isReal = false))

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
        return linearTerm(SmtTermSort.Int, AffineForm.constant(BigFraction.ofInteger(value), isReal = false))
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
        return registerTerm(SmtTermSort.BitVector(bits.length), bits = lits)
    }

    /** Extract the least-significant-bit-first `Bool` terms of a `BitVector`-sorted [term]. */
    fun bvBits(term: SmtTerm): List<SmtTerm> {
        checkOpen()
        require(term.sort is SmtTermSort.BitVector) { "expected BitVector term, got ${term.sort}" }
        val slice = requireNotNull(termBits[term.id])
        val result = ArrayList<SmtTerm>(slice.size)
        slice.forEachBit { result.add(boolTerm(it)) }
        return result
    }

    internal val trueLiteral: Int get() = trueLit
    internal val falseLiteral: Int get() = trueLit xor 1
    internal fun isRootUnsat(): Boolean = rootUnsat

    // Whether the statements go to a recorder, which has no search to blast a deferred word operation later.
    internal val recordsClauses: Boolean get() = recorder != null

    internal fun resolveRootLiteral(literal: Int): Int =
        if (recorder != null) recorder.resolve(literal, trueLit) else search.rootLiteral(literal, trueLit)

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

    internal fun bvBitSlice(term: SmtTerm): IntBitSlice {
        checkOpen()
        require(term.sort is SmtTermSort.BitVector) { "expected BitVector term, got ${term.sort}" }
        return requireNotNull(termBits[term.id])
    }

    internal fun bvLiterals(term: SmtTerm): IntArray {
        checkOpen()
        require(term.sort is SmtTermSort.BitVector) { "expected BitVector term, got ${term.sort}" }
        val slice = requireNotNull(termBits[term.id])
        slice.asIntArrayOrNull()?.let { return it }
        val flat = slice.toIntArray {
            combinedControl.charge(1L)
            throwIfInterrupted()
        }
        termBits[term.id] = intBitSliceOf(flat)
        return flat
    }

    internal fun bvFromLiterals(bits: IntArray): SmtTerm {
        checkOpen()
        require(bits.isNotEmpty()) { "bitvector width must be positive" }
        return registerTerm(SmtTermSort.BitVector(bits.size), bits = bits.copyOf())
    }

    // Concatenates MSB-first [parts] using shared slices without copying intermediate prefixes.
    internal fun bvConcat(parts: List<SmtTerm>): SmtTerm {
        checkOpen()
        require(parts.isNotEmpty()) { "bitvector concat expects at least one operand" }
        if (parts.size == 1) {
            require(parts[0].sort is SmtTermSort.BitVector) { "expected BitVector term, got ${parts[0].sort}" }
            return parts[0]
        }
        val slices = ArrayList<IntBitSlice>(parts.size)
        for (part in parts) {
            slices.add(bvBitSlice(part))
        }
        val joined = SliceTree.concatAll(slices) {
            combinedControl.charge(1L)
            throwIfInterrupted()
        }
        return registerTerm(SmtTermSort.BitVector(joined.size), bitSlice = joined)
    }

    // Extracts `[low..high]` inclusive from [word] as a shared slice without copying bits.
    internal fun bvExtract(word: SmtTerm, high: Int, low: Int): SmtTerm {
        checkOpen()
        val slice = bvBitSlice(word)
        if (low == 0 && high == slice.size - 1) return word
        val sub = slice.extract(high, low) {
            combinedControl.charge(1L)
            throwIfInterrupted()
        }
        return registerTerm(SmtTermSort.BitVector(sub.size), bitSlice = sub)
    }

    // Canonical structural key for an arithmetic term's exact affine form.
    internal fun linearKey(term: SmtTerm): Any {
        checkOpen()
        val affine = requireNotNull(termAffine[term.id]) { "${term.sort} term has no linear form" }
        return affine.terms to affine.constant
    }

    internal fun registerLazyBvOp(
        kind: LazyBvOpKind,
        lhs: IntArray,
        rhs: IntArray = IncrementalBitVectorOpComponent.EMPTY_INT_ARRAY,
        condLit: Int = -1,
    ): IntArray {
        checkOpen()
        check(!recordsClauses) { "a recording session defers no word operation" }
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
        if (neverDistinct(args)) {
            rootUnsat = true
            return
        }
        if (recorder != null && recordedDatatypes.nodeOrNull(args[0]) != null) return assertRecordedDistinct(args)
        if (recorder != null && args.all { termAffine[it.id] != null }) {
            val columns = plainColumns(args)
            if (columns != null) {
                if (columns.distinct().size < columns.size) rootUnsat = true else recorder.distinct(columns)
                return
            }
            val operands = affineDistinctOperandsOrNull(args)
            if (operands == null) rootUnsat = true else recorder.distinctAffine(operands)
            return
        }
        if (args.size == 2) return assertRootDifferent(args[0], args[1])
        val isAbstract = sort is SmtTermSort.Uninterpreted || sort is SmtTermSort.Datatype || sort is SmtTermSort.Array
        if (isAbstract && !recordsClauses) {
            val group = cc.allocateDistinctGroup()
            val reps = IntHashSet(args.size)
            for (arg in args) {
                combinedControl.charge(1L)
                throwIfInterrupted()
                val node = ensureCcNode(arg)
                if (!reps.add(cc.representative(node))) {
                    rootUnsat = true
                    return
                }
                cc.markDistinctConstant(node, group)
            }
            return
        }
        if (sort is SmtTermSort.BitVector) {
            assertRootBitVectorDistinct(args, sort.width)
            return
        }
        forEachPair(args.size) { i, j ->
            if (rootUnsat) return
            assertRootDifferent(args[i], args[j])
        }
    }

    // Asserts a root-level Boolean parity relation over [terms].
    internal fun assertRootXor(terms: List<SmtTerm>, targetParity: Int) {
        checkOpen()
        require(terms.isNotEmpty()) { "xor requires at least one operand" }
        for (term in terms) require(term.sort == SmtTermSort.Bool) { "xor expects Bool" }
        val rec = recorder
        if (rec == null) {
            var parity = terms[0]
            for (i in 1 until terms.size) parity = xor(parity, terms[i])
            assertFormula(if (targetParity == 1) parity else not(parity))
            return
        }
        var target = targetParity and 1
        val kept = IntArrayList(terms.size)
        val falseLit = trueLit xor 1
        for (term in terms) {
            val lit = resolveRootLiteral(termBoolLit[term.id])
            when (lit) {
                trueLit -> target = target xor 1
                falseLit -> Unit
                else -> kept.add(lit)
            }
        }
        when (kept.size) {
            0 -> if (target == 1) rootUnsat = true
            1 -> addPermanentClause(intArrayOf(if (target == 1) kept[0] else kept[0] xor 1))
            else -> rec.xor(kept.toIntArray(), target)
        }
    }

    // Whether some terms of [args], which have one sort, are the same or there are more than the sort has values.
    private fun neverDistinct(args: List<SmtTerm>): Boolean {
        val sort = args[0].sort
        if (sort == SmtTermSort.Bool && args.size > 2) return true
        if (sort is SmtTermSort.BitVector && sort.width < Int.SIZE_BITS - 1 && args.size > (1 shl sort.width)) {
            return true
        }
        val seen = IntHashSet(args.size)
        return args.any { !seen.add(it.id) }
    }

    private inline fun forEachPair(count: Int, action: (Int, Int) -> Unit) {
        for (i in 0 until count) {
            for (j in i + 1 until count) {
                combinedControl.charge(1L)
                throwIfInterrupted()
                action(i, j)
            }
        }
    }

    private fun assertRootDifferent(lhs: SmtTerm, rhs: SmtTerm) {
        if (lhs.sort == SmtTermSort.Bool) {
            assertRootClause(listOf(lhs, rhs))
            assertRootClause(listOf(not(lhs), not(rhs)))
            return
        }
        if (recorder != null && haveLinearForms(lhs, rhs)) {
            assertPermanentLinearRelation(lhs, LinearOp.NE, rhs)
            return
        }
        val different = resolveRootLiteral(termBoolLit[eq(lhs, rhs).id] xor 1)
        if (different == (trueLit xor 1)) {
            rootUnsat = true
        } else if (different != trueLit) {
            addPermanentClause(intArrayOf(different))
        }
    }

    // Returns exact affine distinct operands for [args], or null when two operands already share an affine form.
    private fun affineDistinctOperandsOrNull(args: List<SmtTerm>): List<AllDifferent.Operand>? {
        val seen = HashSet<Any>(args.size * 2)
        val operands = ArrayList<AllDifferent.Operand>(args.size)
        for (arg in args) {
            combinedControl.charge(1L)
            throwIfInterrupted()
            val affine = requireNotNull(termAffine[arg.id])
            if (!seen.add(affine.terms to affine.constant)) return null
            operands.add(AllDifferent.Operand(affine.columns(), affine.coefficients(), affine.constant))
        }
        return operands
    }

    private fun assertRecordedDistinct(args: List<SmtTerm>) {
        val nodes = args.map(recordedDatatypes::nodeOf)
        if (args.size > 2 && nodes.none { it.isComplete }) {
            val numbers = args.map { datatypeNumber(recordedDatatypes.nodeOf(it)) }
            requireNotNull(recorder).distinct(checkNotNull(plainColumns(numbers)))
            recordedDatatypes.distinct.add(nodes)
            return
        }
        for (i in nodes.indices) {
            for (j in i + 1 until nodes.size) {
                combinedControl.charge(1L)
                throwIfInterrupted()
                if (rootUnsat) return
                if (nodes[i].comparesByFields && nodes[j].comparesByFields) {
                    assertRootClause(listOf(not(eq(args[i], args[j]))))
                } else if (nodes[i].constructor < 0 || nodes[j].constructor < 0 ||
                    nodes[i].constructor == nodes[j].constructor
                ) {
                    assertPermanentLinearRelation(datatypeNumber(nodes[i]), LinearOp.NE, datatypeNumber(nodes[j]))
                    recordedDatatypes.distinct.add(listOf(nodes[i], nodes[j]))
                }
            }
        }
    }

    // The integer column that each of [terms] is, or null when one of them is anything else.
    private fun plainColumns(terms: List<SmtTerm>): IntArray? {
        val columns = IntArray(terms.size)
        for ((index, term) in terms.withIndex()) {
            val affine = termAffine[term.id] ?: return null
            val (key, coefficient) = affine.terms.entries.singleOrNull() ?: return null
            if (affine.isReal || coefficient != BigFraction.ONE || affine.constant != BigFraction.ZERO) return null
            columns[index] = Term.ofIntVar(key.varId)
        }
        return columns
    }

    internal fun declareBoundedIntConst(lower: BigInt? = null, upper: BigInt? = null): SmtTerm {
        checkOpen()
        return linearTerm(SmtTermSort.Int, AffineForm.singleInt(addIntColumn(lower, upper)))
    }

    internal fun assertPermanentLinearRelation(
        lhs: SmtTerm,
        op: LinearOp,
        rhs: SmtTerm,
        strict: Boolean = false,
    ) {
        checkOpen()
        require(lhs.sort == rhs.sort && haveLinearForms(lhs, rhs)) {
            "linear relation expects matching terms with a linear form"
        }
        if (rootUnsat) return
        val diff = requireNotNull(termAffine[lhs.id]) - requireNotNull(termAffine[rhs.id])
        if (diff.terms.isEmpty()) {
            if (!op.holds(diff.constant.signum(), strict)) rootUnsat = true
            return
        }
        stateRow(diff, op, strict)
    }

    // Whether both terms are numbers, or in a recording session values of a free sort, which are columns there.
    internal fun haveLinearForms(lhs: SmtTerm, rhs: SmtTerm): Boolean =
        termAffine[lhs.id] != null && termAffine[rhs.id] != null

    // The columns, coefficients and constant of a term with a linear form, by the numbers a recorder gave its columns.
    internal fun recordedForm(term: SmtTerm): SmtLinearForm {
        checkOpen()
        check(recordsClauses) { "a searching session numbers its own columns" }
        val affine = requireNotNull(termAffine[term.id]) { "${term.sort} term has no linear form" }
        return SmtLinearForm(affine.columns(), affine.coefficients(), affine.constant)
    }

    // The terms of each free sort that own an identity column, a choice between two others included.
    internal val identityTerms: Map<SmtTermSort, List<SmtTerm>> get() = identities

    // The applications in an order that has the arguments of each before it.
    internal fun recordedApplications(): List<SmtApplication> = functionApps.flatMap { (id, applications) ->
        applications.map { (arguments, result) -> SmtApplication(functionSymbols[id].symbol, arguments, result) }
    }.sortedBy { it.result.id }

    // Takes note that a statement of the caller makes two words differ.
    internal fun recordDifferentWords(lhs: SmtTerm, rhs: SmtTerm) {
        comparedWords.add(ComparedWords(bvLiterals(lhs), bvLiterals(rhs), trueLit xor 1))
    }

    // The words that were compared since the first function or array was declared, with the literal of their equality.
    internal fun forEachComparedWords(action: (left: IntArray, right: IntArray, equal: Int) -> Unit) {
        for (words in comparedWords) action(words.left, words.right, words.equal)
    }

    internal fun constantRationalOrNull(term: SmtTerm): BigFraction? {
        checkOpen()
        val affine = termAffine.getOrNull(term.id) ?: return null
        return if (affine.terms.isEmpty()) affine.constant else null
    }

    internal fun recordedAbs(term: SmtTerm): SmtTerm {
        checkOpen()
        val rec = requireNotNull(recorder) { "recordedAbs requires a recording session" }
        require(term.sort == SmtTermSort.Int || term.sort == SmtTermSort.Real) {
            "recordedAbs expects Int or Real term, got ${term.sort}"
        }
        val isReal = term.sort == SmtTermSort.Real
        val affine = requireNotNull(termAffine[term.id])
        if (affine.terms.isEmpty()) {
            val mag = affine.constant.abs()
            return if (isReal) realConst(mag) else intConst(mag.num)
        }
        val negatedSingle = if (affine.constant == BigFraction.ZERO && affine.terms.size == 1) {
            val (key, coeff) = affine.terms.entries.first()
            if (coeff == BigFraction.MINUS_ONE && key.isReal == isReal) key.varId else -1
        } else -1
        val operand = if (negatedSingle >= 0) negatedSingle else materializeAffineVar(affine, isReal)
        val result = rec.abs(operand, isReal)
        return linearTerm(
            term.sort,
            if (isReal) AffineForm.singleReal(result) else AffineForm.singleInt(result),
        )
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
            (recorder != null || !isReal || (affA.terms.keys.all { it.isReal } && affB.terms.keys.all { it.isReal }))
        if (canExpand) {
            val merged = LinkedHashMap<VarKey, BigFraction>()
            for ((ka, ca) in affA.terms) {
                for ((kb, cb) in affB.terms) {
                    merged.addTerm(productKey(ka, kb, isReal), ca * cb)
                }
            }
            if (affA.constant != BigFraction.ZERO) {
                for ((kb, cb) in affB.terms) merged.addTerm(kb, affA.constant * cb)
            }
            if (affB.constant != BigFraction.ZERO) {
                for ((ka, ca) in affA.terms) merged.addTerm(ka, affB.constant * ca)
            }
            return linearTerm(lhs.sort, AffineForm(merged, affA.constant * affB.constant, isReal))
        }
        val varA = materializeAffineVar(affA, isReal)
        val varB = materializeAffineVar(affB, isReal)
        val prodVar = productColumn(varA, varB, isReal)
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
        val linked = bothHaveCcNodes(lhs, rhs)
        if (linked) assertFormula(eq(lhs, rhs))
        assertRootBitsEqual(lhs, rhs, exempt = Lit.NONE, constantsOnly = linked)
    }

    // Two words agree on every bit, or on those that are constant in one of them, unless [exempt] holds.
    private fun assertRootBitsEqual(lhs: SmtTerm, rhs: SmtTerm, exempt: Int, constantsOnly: Boolean) {
        fun post(literals: IntArray) =
            addPermanentClause(if (exempt == Lit.NONE) literals else intArrayOf(exempt) + literals)
        val bitsA = bvLiterals(lhs)
        val bitsB = bvLiterals(rhs)
        for (i in bitsA.indices) {
            if (rootUnsat) return
            val a = resolveRootLiteral(bitsA[i])
            val b = resolveRootLiteral(bitsB[i])
            if (a == b) continue
            if (a == (b xor 1)) {
                if (exempt == Lit.NONE) rootUnsat = true else post(emptyIntArray())
                return
            }
            val equal = equalityWithConstant(trueLit, a, b)
            if (equal != Lit.NONE) {
                post(intArrayOf(equal))
            } else if (!constantsOnly) {
                post(intArrayOf(a xor 1, b))
                post(intArrayOf(a, b xor 1))
            }
        }
    }

    // Asserts that two words agree unless one of [alternatives] holds, without the gates of a truth value for that.
    internal fun assertRootBitVectorEqualUnless(alternatives: List<SmtTerm>, lhs: SmtTerm, rhs: SmtTerm) {
        checkOpen()
        require(lhs.sort is SmtTermSort.BitVector && lhs.sort == rhs.sort) {
            "assertRootBitVectorEqualUnless expects matching BitVector sorts"
        }
        require(scopeDepth == 0) { "assertRootBitVectorEqualUnless requires root scope" }
        if (lhs.id == rhs.id || rootUnsat) return
        if (bothHaveCcNodes(lhs, rhs)) return assertRootClause(alternatives + eq(lhs, rhs))
        val exempt = resolveRootLiteral(termBoolLit[or(alternatives).id])
        if (exempt == trueLit) return
        if (exempt == (trueLit xor 1)) return assertRootBitVectorEqual(lhs, rhs)
        assertRootBitsEqual(lhs, rhs, exempt, constantsOnly = false)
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
        if (recorder != null) {
            return recordedResults.getOrPut(symbol.id to args.map(::recordedValue)) {
                val result = declareConst(symbol.name, symbol.resultSort)
                functionApps.getOrPut(symbol.id) { ArrayList() }.add(args.toList() to result)
                result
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

    // Equal only for terms that have the same value in every model.
    private fun recordedValue(term: SmtTerm): Any = when (term.sort) {
        SmtTermSort.Bool -> termBoolLit[term.id]
        is SmtTermSort.BitVector -> bvLiterals(term).asList()
        is SmtTermSort.Array -> term.id
        else -> termAffine[term.id]?.let { it.terms to it.constant } ?: term.id
    }

    // Whether the lowering alone shows that two terms of one sort differ in every model.
    private fun recordedApart(left: SmtTerm, right: SmtTerm): Boolean = when (left.sort) {
        SmtTermSort.Bool -> termBoolLit[left.id] == (termBoolLit[right.id] xor 1)
        is SmtTermSort.BitVector -> {
            val leftBits = bvLiterals(left)
            val rightBits = bvLiterals(right)
            leftBits.indices.any { leftBits[it] == (rightBits[it] xor 1) }
        }
        is SmtTermSort.Array -> false
        else -> {
            val first = recordedDatatypes.nodeOrNull(left)?.constructor
            val second = recordedDatatypes.nodeOrNull(right)?.constructor
            if (first != null && second != null) {
                first >= 0 && second >= 0 && first != second
            } else {
                val difference = requireNotNull(termAffine[left.id]) - requireNotNull(termAffine[right.id])
                difference.terms.isEmpty() && difference.constant != BigFraction.ZERO
            }
        }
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
        return boolTerm(junctionGate(filtered.toIntArray(), flip))
    }

    private fun junctionGate(lits: IntArray, flip: Int): Int =
        sharedGate(JUNCTION_GATE, { lits.sorted() }) { junctionClauses(lits, flip) xor flip } xor flip

    private fun junctionClauses(lits: IntArray, flip: Int): Int {
        val gate = allocateBoolLit()
        for (lit in lits) {
            addPermanentClause(intArrayOf(gate xor flip, lit xor 1))
        }
        addPermanentClause(lits + (gate xor flip xor 1))
        return gate
    }

    private fun xorGate(a: Int, b: Int): Int {
        if (recorder == null) return gateClauses.xor(a, b)
        val left = minOf(a and 1.inv(), b and 1.inv())
        val right = maxOf(a and 1.inv(), b and 1.inv())
        return sharedGate(XOR_GATE, { listOf(left, right) }) { gateClauses.xor(left, right) } xor ((a xor b) and 1)
    }

    private inline fun sharedGate(operator: Int, operands: () -> List<Int>, build: () -> Int): Int =
        if (recorder == null) build() else recordedGates.getOrPut(operands() + operator) { build() }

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
        return boolTerm(xorGate(a, b))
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
            if (t == e) return thenBranch
            if (t == trueLit && e == (trueLit xor 1)) return condition
            return boolTermOf(sharedGate(ITE_GATE, { listOf(c, t, e) }) { gateClauses.foldedIte(trueLit, c, t, e) })
        }
        if (thenBranch.sort is SmtTermSort.BitVector) {
            val resolvedC = resolveRootLiteral(c)
            if (resolvedC == trueLit) return thenBranch
            if (resolvedC == (trueLit xor 1)) return elseBranch
            val tBits = bvLiterals(thenBranch)
            val eBits = bvLiterals(elseBranch)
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
            if (diffBits > 0 && defersClauses(diffBits.toLong() * SmtTuning.BV_ITE_CLAUSES)) {
                val outBits = registerLazyBvOp(LazyBvOpKind.ITE, resolvedT, resolvedE, condLit = resolvedC)
                return registerTerm(thenBranch.sort, bits = outBits)
            }
            val outBits = IntArray(resolvedT.size) { i ->
                gateClauses.foldedIte(trueLit, resolvedC, resolvedT[i], resolvedE[i])
            }
            return registerTerm(thenBranch.sort, bits = outBits)
        }
        if (thenBranch.sort == SmtTermSort.Int || thenBranch.sort is SmtTermSort.Datatype) {
            val whenTrue = termAffine[thenBranch.id]
            val whenFalse = termAffine[elseBranch.id]
            if (whenTrue != null && whenFalse != null && whenTrue.terms.isEmpty() && whenFalse.terms.isEmpty()) {
                return choiceOfConstants(thenBranch.sort, c, whenTrue.constant, whenFalse.constant)
            }
        }
        if (recorder != null && recordedDatatypes.nodeOrNull(thenBranch) != null) {
            return recordedChoice(condition, thenBranch, elseBranch)
        }
        if (recorder != null && thenBranch.sort is SmtTermSort.Array) {
            return recordedArrays.shared(listOf("ite", c, thenBranch.id, elseBranch.id)) {
                val form = SmtArrayNode.Chosen(
                    condition, recordedArrays.nodeOf(thenBranch), recordedArrays.nodeOf(elseBranch),
                )
                recordedArrays.add(registerTerm(thenBranch.sort), form)
            }
        }
        val result = declareConst(".ite.${termSorts.size}", thenBranch.sort)
        val eqThen = termBoolLit[eq(result, thenBranch).id]
        val eqElse = termBoolLit[eq(result, elseBranch).id]
        addPermanentClause(intArrayOf(c xor 1, eqThen))
        addPermanentClause(intArrayOf(c, eqElse))
        return result
    }

    // The choice as an affine form of the 0/1 column of its condition, which a comparison can read as a Boolean.
    private fun choiceOfConstants(
        sort: SmtTermSort,
        condition: Int,
        whenTrue: BigFraction,
        whenFalse: BigFraction,
    ): SmtTerm {
        val literal = resolveRootLiteral(condition)
        val constant = when {
            literal == trueLit || whenTrue == whenFalse -> whenTrue
            literal == (trueLit xor 1) -> whenFalse
            else -> null
        }
        if (constant != null) return linearTerm(sort, AffineForm.constant(constant, isReal = false))
        val one = if (Lit.isPositive(literal)) whenTrue else whenFalse
        val zero = if (Lit.isPositive(literal)) whenFalse else whenTrue
        val chosen = AffineForm.singleInt(indicatorColumn(Lit.variable(literal))).scale(one - zero)
        return linearTerm(sort, chosen + AffineForm.constant(zero, isReal = false))
    }

    // A term of its own. Its caller states which branch it equals.
    private fun recordedChoice(condition: SmtTerm, whenTrue: SmtTerm, whenFalse: SmtTerm): SmtTerm =
        recordedDatatypes.shared(listOf("ite", termBoolLit[condition.id], whenTrue.id, whenFalse.id)) {
            val result = declareConst(".ite", whenTrue.sort)
            val constructor = recordedDatatypes.nodeOf(whenTrue).constructor
            if (constructor == recordedDatatypes.nodeOf(whenFalse).constructor) {
                recordedDatatypes.nodeOf(result).constructor = constructor
            }
            recordedDatatypes.choices.add(SmtRecordedDatatypes.Choice(result, condition, whenTrue, whenFalse))
            result
        }

    // The two clauses leave no leaf where the Boolean is open, so the column and the Boolean agree in every model.
    private fun indicatorColumn(variable: Int): Int {
        val known = indicators.columnOf(variable)
        if (known >= 0) return known
        val column = addIntColumn(BIG_ZERO, BIG_ONE)
        val literal = Lit.make(variable, true)
        if (recorder != null) {
            val terms = intArrayOf(Term.ofIntVar(column))
            recorder.row(literal, terms, listOf(BigFraction.ONE), LinearOp.GE, BigFraction.ONE)
        } else {
            val value = linearTerm(SmtTermSort.Int, AffineForm.singleInt(column))
            val isOne = termBoolLit[eq(value, intConst(BIG_ONE)).id]
            val isZero = termBoolLit[eq(value, intConst(BIG_ZERO)).id]
            addPermanentClause(intArrayOf(literal xor 1, isOne))
            addPermanentClause(intArrayOf(literal, isZero))
        }
        // Registered last, so that no row is stated for the two equalities that define the column.
        indicators.register(column, variable)
        return column
    }

    /** Polymorphic equality `lhs = rhs`. */
    fun eq(lhs: SmtTerm, rhs: SmtTerm): SmtTerm {
        checkOpen()
        require(lhs.sort == rhs.sort) { "equality sorts differ: ${lhs.sort} vs ${rhs.sort}" }
        if (lhs.id == rhs.id) return boolConst(true)
        if (recorder != null && lhs.sort is SmtTermSort.Array) {
            return recordedArrays.equality(lhs, rhs) { declareConst(".equal", SmtTermSort.Bool) }
        }
        if (recorder != null && recordedDatatypes.nodeOrNull(lhs) != null) return recordedEquality(lhs, rhs)
        if (recorder != null && haveLinearForms(lhs, rhs)) {
            val difference = requireNotNull(termAffine[lhs.id]) - requireNotNull(termAffine[rhs.id])
            if (difference.terms.isEmpty()) return boolConst(difference.constant == BigFraction.ZERO)
            return boolTerm(recordedAtom(recorder, difference, LinearOp.EQ))
        }
        val lit = when (lhs.sort) {
            SmtTermSort.Bool -> return not(xor(lhs, rhs))

            SmtTermSort.Int, SmtTermSort.Real -> {
                val ccA = termCcNode[lhs.id]
                val ccB = termCcNode[rhs.id]
                val shared = ccA >= 0 && ccB >= 0
                val diff = requireNotNull(termAffine[lhs.id]) - requireNotNull(termAffine[rhs.id])
                if (!shared && diff.terms.isEmpty()) return boolConst(diff.constant == BigFraction.ZERO)
                val equal = if (shared) {
                    sharer.equalityLiteral(search, ccA, ccB)
                        ?: failed("failed to allocate shared arithmetic equality literal")
                } else {
                    lira.equalityLiteral(search, diff.toBoundTerms(), diff.constant.negated())
                        ?: failed("failed to allocate linear equality literal")
                }
                indicators.stateEquality(equal, diff.toBoundTerms(), diff.constant.negated(), search)
                equal
            }

            is SmtTermSort.BitVector -> {
                val ccA = termCcNode[lhs.id]
                val ccB = termCcNode[rhs.id]
                if (ccA >= 0 && ccB >= 0) {
                    bvDomain.equalityAtom(search, ccA, ccB)
                        ?: failed("failed to allocate shared bitvector equality literal")
                } else {
                    val bitsA = bvLiterals(lhs)
                    val bitsB = bvLiterals(rhs)
                    val equal = bvBitsEqualTerm(bitsA, bitsB)
                    val hasTheory = functionSymbols.isNotEmpty() || recordedArrays.nodes.isNotEmpty() ||
                        recordedDatatypes.isDeclared
                    if (recorder != null && hasTheory) {
                        comparedWords.add(ComparedWords(bitsA, bitsB, termBoolLit[equal.id]))
                    }
                    return equal
                }
            }

            is SmtTermSort.Uninterpreted, is SmtTermSort.Array, is SmtTermSort.Datatype -> {
                val ccA = ensureCcNode(lhs)
                val ccB = ensureCcNode(rhs)
                cc.equalityLiteral(search, ccA, ccB) ?: failed("failed to allocate EUF equality literal")
            }
        }
        syncAllocatedBools(lit)
        when (lhs.sort) {
            SmtTermSort.Int, SmtTermSort.Real -> arithmeticVariables.add(lit ushr 1)
            is SmtTermSort.BitVector -> Unit
            else -> relevant.requireLiteral(lit)
        }
        return boolTerm(lit)
    }

    // Two terms with known fields are equal when those are. Any others are compared by their numbers, and the caller
    // states what that entails.
    private fun recordedEquality(lhs: SmtTerm, rhs: SmtTerm): SmtTerm {
        val comparisons = ArrayList<SmtTerm>()
        val pending = arrayListOf(lhs to rhs)
        val seen = HashSet<Pair<Int, Int>>()
        while (pending.isNotEmpty()) {
            combinedControl.charge(1L)
            throwIfInterrupted()
            val (left, right) = pending.removeAt(pending.lastIndex)
            if (left.id == right.id || !seen.add(left.id to right.id)) continue
            val first = recordedDatatypes.nodeOrNull(left)
            val second = recordedDatatypes.nodeOrNull(right)
            if (first == null || second == null) {
                comparisons.add(eq(left, right))
            } else if (recordedApart(left, right)) {
                return boolConst(false)
            } else if (first.comparesByFields && second.comparesByFields) {
                pending += first.ownFields().zip(second.ownFields())
            } else {
                comparisons += recordedDatatypes.comparison(first, second) {
                    eq(datatypeNumber(first), datatypeNumber(second))
                }
            }
        }
        return and(comparisons)
    }

    // The number that stands for the value of a node. The caller sets the bounds of its column.
    internal fun datatypeNumber(node: SmtDatatypeNode): SmtTerm = node.number
        ?: declareBoundedIntConst(BIG_ZERO, BIG_ZERO).also {
            node.number = it
            recordedDatatypes.numbers.add(node to it)
        }

    // The truth of [node] having the constructor.
    internal fun datatypeTester(node: SmtDatatypeNode, constructor: Int): SmtTerm {
        if (node.constructor >= 0) return boolConst(node.constructor == constructor)
        node.testers[constructor]?.let { return it }
        val constant = node.layout.numberOf(constructor)
        val truth = if (constant >= 0) {
            eq(datatypeNumber(node), intConst(constant.toLong()))
        } else {
            val band = node.layout.bands.indexOf(constructor)
            and(listOf(reaches(node, band), not(reaches(node, band + 1))))
        }
        node.testers[constructor] = truth
        return truth
    }

    // The truth of the number of [node] being in a band or past it.
    private fun reaches(node: SmtDatatypeNode, band: Int): SmtTerm {
        val layout = node.layout
        return when {
            band == layout.bands.size -> boolConst(false)
            band == 0 && layout.constantCount == 0 -> boolConst(true)
            band == 0 && layout.constantCount == 1 -> not(datatypeTester(node, layout.firstConstant))
            else -> node.reached.getOrPut(band) {
                val number = datatypeNumber(node)
                if (band == 0) ge(number, intConst(layout.constantCount.toLong()))
                else declareConst(".band", SmtTermSort.Bool).also {
                    recordedDatatypes.thresholds.add(SmtRecordedDatatypes.Threshold(layout, number, band, it))
                }
            }
        }
    }

    // The term that stands for a field of [node], which is an arbitrary value when the node has another constructor.
    internal fun datatypeField(node: SmtDatatypeNode, position: SmtDatatypePosition): SmtTerm =
        node.fields.getOrPut(position) {
            val field = node.layout.constructors[position.constructor].fields[position.field]
            declareConst(field.name, field.sort)
        }

    /** Pairwise distinctness over two or more terms of the same sort. */
    fun distinct(args: List<SmtTerm>): SmtTerm {
        checkOpen()
        if (args.size <= 1) return boolConst(true)
        val sort = args[0].sort
        for (arg in args) require(arg.sort == sort) { "distinct sorts differ: $sort vs ${arg.sort}" }
        if (neverDistinct(args)) return boolConst(false)
        if (args.size == 2) return not(eq(args[0], args[1]))
        val rec = recorder
        if (rec != null && recordedDatatypes.nodeOrNull(args[0]) == null && args.all { termAffine[it.id] != null }) {
            val operands = affineDistinctOperandsOrNull(args) ?: return boolConst(false)
            return boolTerm(rec.reifiedAffineDistinct(operands))
        }
        return if (sort is SmtTermSort.BitVector) bitVectorDistinct(args, sort.width) else pairwiseDistinct(args)
    }

    private fun pairwiseDistinct(args: List<SmtTerm>): SmtTerm {
        val pairs = ArrayList<SmtTerm>()
        forEachPair(args.size) { i, j ->
            val neq = not(eq(args[i], args[j]))
            val lit = termBoolLit[neq.id]
            if (lit == (trueLit xor 1)) return boolConst(false)
            if (lit != trueLit) pairs.add(neq)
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
                throwIfInterrupted()
                merged.addTerm(k, v)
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
        val scaled = requireNotNull(termAffine[term.id]).scale(BigFraction.ofInteger(coefficient))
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
        if (recorder != null) return recordedSelect(array, index, arraySort.element)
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
        if (recorder != null) {
            return recordedArrays.shared(listOf("store", array.id, recordedValue(index), recordedValue(value))) {
                val form = SmtArrayNode.Stored(recordedArrays.nodeOf(array), index, value)
                recordedArrays.add(registerTerm(arraySort), form)
            }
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

    // The element is a term of its own unless the stores of [array] settle it. Its caller states what it equals.
    private fun recordedSelect(array: SmtTerm, index: SmtTerm, elementSort: SmtTermSort): SmtTerm {
        val value = recordedValue(index)
        var node = recordedArrays.nodeOf(array)
        while (true) {
            combinedControl.charge(1L)
            throwIfInterrupted()
            val form = node.form
            if (form is SmtArrayNode.Constant) return form.element
            if (form !is SmtArrayNode.Stored) break
            if (recordedValue(form.index) == value) return form.value
            if (!recordedApart(form.index, index)) break
            node = form.base
        }
        return recordedArrays.shared(listOf("select", node.term.id, value)) {
            if (elementSort is SmtTermSort.Array) {
                internSortId(elementSort)
                recordedArrays.add(registerTerm(elementSort), SmtArrayNode.Selected(node, index))
            } else {
                declareConst(".select", elementSort).also {
                    recordedArrays.reads.add(SmtArraySelectEntry(result = it, array = node.term, index = index))
                }
            }
        }
    }

    // The array that holds [element] at every index.
    internal fun constantArray(sort: SmtTermSort.Array, element: SmtTerm): SmtTerm {
        checkOpen()
        check(recordsClauses) { "a searching session holds no constant array" }
        require(element.sort == sort.element) { "constant array expects ${sort.element}, got ${element.sort}" }
        internSortId(sort)
        return recordedArrays.shared(listOf("const", sort, recordedValue(element))) {
            recordedArrays.add(registerTerm(sort), SmtArrayNode.Constant(element))
        }
    }

    /** True when [sort] has been registered via [declareDatatypes]. */
    fun isDatatypeDeclared(sort: SmtTermSort.Datatype): Boolean {
        checkOpen()
        val sortId = sortIds[sort] ?: return false
        return sortId in datatypeDeclarations
    }

    /**
     * Declare a mutually recursive group of well-founded ground algebraic datatypes.
     *
     * Every datatype sort in [declarations] becomes usable with [declareConst], [construct],
     * [selectField], [isConstructor], [eq], [distinct], [ite], [declareFun], and [SmtTermSort.Array].
     */
    fun declareDatatypes(declarations: List<SmtDatatypeDeclaration>) {
        checkOpen()
        check(recorder == null) { "a recording session lays datatypes out as terms reach them" }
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
        val constructors = if (recorder != null) {
            recordedDatatypes.layoutOf(sort).constructors
        } else {
            sortIds[sort]?.let { datatypeDeclarations[it] }?.constructors ?: error("undeclared datatype sort $sort")
        }
        require(constructorIndex in constructors.indices) {
            "constructor index $constructorIndex out of bounds for $sort"
        }
        return internSortId(sort) to constructors[constructorIndex]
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
        if (recorder != null) return recordedConstruct(sort, constructorIndex, args)
        val ccArgs = IntArray(args.size) { ensureCcNode(args[it]) }
        val ccNode = datatypes.addConstructor(sortId, constructorIndex, ccArgs)
        return wrapCcTerm(ccNode, sort)
    }

    private fun recordedConstruct(sort: SmtTermSort.Datatype, constructor: Int, args: List<SmtTerm>): SmtTerm {
        val layout = recordedDatatypes.layoutOf(sort)
        if (layout.isEnumeration) return enumerated(sort, constructor)
        return recordedDatatypes.shared(listOf("construct", sort, constructor, args.map(::recordedValue))) {
            val node = recordedDatatypes.add(registerTerm(sort), layout, constructor)
            for ((index, arg) in args.withIndex()) node.fields[SmtDatatypePosition(constructor, index)] = arg
            if (args.isEmpty()) node.number = intConst(layout.numberOf(constructor).toLong())
            node.isGround = args.all(::isGround)
            node.term
        }
    }

    private fun isGround(term: SmtTerm): Boolean = when (term.sort) {
        SmtTermSort.Bool -> Lit.variable(termBoolLit[term.id]) == Lit.variable(trueLit)
        is SmtTermSort.BitVector ->
            requireNotNull(termBits[term.id]).allBits { Lit.variable(it) == Lit.variable(trueLit) }
        is SmtTermSort.Array -> false
        else -> recordedDatatypes.nodeOrNull(term)?.isGround ?: requireNotNull(termAffine[term.id]).terms.isEmpty()
    }

    // The selections that the script makes, of a recording session those that may read another constructor.
    internal val selectedFields: List<SmtDatatypeSelectorEntry> get() = datatypeSelectorEntries

    /** Apply selector [fieldIndex] of constructor [constructorIndex] to datatype term [arg]. */
    fun selectField(arg: SmtTerm, constructorIndex: Int, fieldIndex: Int): SmtTerm =
        selectField(arg, constructorIndex, fieldIndex, isMatched = false)

    // With [isMatched] nothing reads the field unless [arg] has the constructor.
    internal fun selectField(
        arg: SmtTerm,
        constructorIndex: Int,
        fieldIndex: Int,
        isMatched: Boolean,
    ): SmtTerm {
        checkOpen()
        val dtSort = arg.sort as? SmtTermSort.Datatype
            ?: error("selectField expects Datatype sort, got ${arg.sort}")
        val (sortId, ctor) = constructorOf(dtSort, constructorIndex)
        require(fieldIndex in ctor.fields.indices) {
            "field index $fieldIndex out of bounds for constructor '${ctor.name}'"
        }
        val field = ctor.fields[fieldIndex]
        val resultTerm = if (recorder != null) {
            val node = recordedDatatypes.nodeOf(arg)
            val position = SmtDatatypePosition(constructorIndex, fieldIndex)
            val held = datatypeField(node, position)
            if (isMatched || node.constructor == constructorIndex || !node.selected.add(position)) return held
            held
        } else {
            val argNode = ensureCcNode(arg)
            wrapCcTerm(
                datatypes.addSelector(sortId, constructorIndex, fieldIndex, argNode, userTerm = true), field.sort,
            )
        }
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
        if (recorder != null) {
            val node = recordedDatatypes.nodeOrNull(arg) ?: return eq(arg, enumerated(dtSort, constructorIndex))
            return datatypeTester(node, constructorIndex)
        }
        val argNode = ensureCcNode(arg)
        val directCtor = datatypes.constructorIndexOf(argNode, sortId)
        if (directCtor >= 0) return boolConst(directCtor == constructorIndex)
        val nullary = datatypes.nullaryNodeOf(sortId, constructorIndex)
        val lit = datatypes.getOrRegisterTesterLiteral(sortId, constructorIndex, argNode) {
            if (nullary >= 0) {
                cc.equalityLiteral(search, argNode, nullary)
                    ?: failed("failed to allocate nullary tester equality literal")
            } else {
                allocateBoolLit()
            }
        }
        syncAllocatedBools(lit)
        relevant.requireLiteral(lit)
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

    // An arithmetic [cost] changes no verdict and asks for [lastCheckOptimum].
    internal fun checkSatWithProbe(
        assumptions: List<SmtTerm> = emptyList(),
        controls: SmtIncrementalQueryControls = SmtIncrementalQueryControls(),
        minimizeCore: Boolean = true,
        probe: SmtProbeLimits = SmtProbeLimits.None,
        cost: SmtTerm? = null,
    ): SmtTermCheckResult = openCheck(assumptions, controls, minimizeCore, probe, cost).use { check ->
        check.next() ?: unknownWithProbeStatus(controls, probe)
    }

    // The resumable form of [checkSat]. While it is open the session takes no terms, assertions or other checks. An
    // arithmetic [cost] changes no verdict and asks for [lastCheckOptimum]. The check asks
    // [pauseBeforeDecision] before each refinement of products as well. A step that [cut] stops pauses the check too,
    // which starts anew when advanced: its decisions are gone, and what the session learned stays.
    internal fun openCheck(
        assumptions: List<SmtTerm> = emptyList(),
        controls: SmtIncrementalQueryControls = SmtIncrementalQueryControls(),
        minimizeCore: Boolean = true,
        probe: SmtProbeLimits = SmtProbeLimits.None,
        cost: SmtTerm? = null,
        pauseBeforeDecision: () -> Boolean = { false },
        cut: ExecutionControl = ExecutionControl.Never,
    ): SmtTermCheck {
        checkOpen()
        check(!recordsClauses) { "a recording session answers no query" }
        for (assumption in assumptions) {
            require(assumption.sort == SmtTermSort.Bool) { "assumption expects Bool, got ${assumption.sort}" }
        }
        lastCheckDecisions = 0L
        lastCheckConflicts = 0L
        lastCheckRestarts = 0L
        lastCheckLearned = 0L
        lastCheckProbeExhausted = false
        lastCheckWork = 0L
        lastCheckRefinements = 0
        lastCheckOptimum = null
        return SmtTermCheck(assumptions, controls, minimizeCore, probe, cost, pauseBeforeDecision, cut)
    }

    // One satisfiability check, advanced until it pauses or reaches a verdict.
    internal inner class SmtTermCheck(
        private val assumptions: List<SmtTerm>,
        private val controls: SmtIncrementalQueryControls,
        private val minimizeCore: Boolean,
        private val probe: SmtProbeLimits,
        private val cost: SmtTerm?,
        private val pauseBeforeDecision: () -> Boolean,
        private val cut: ExecutionControl,
    ) : AutoCloseable {
        private val namedLitToName = HashMap<Int, String>()
        private val assumptionLitToIndex = MutableIntIntMap()
        private var capturedModel: SmtTermModel? = null
        private var capturedCell: BranchCell? = null
        private var query: AssumptionQuery? = null
        private var verdict: SmtTermCheckResult? = null
        private var closed = false

        // Product refinement depends on the relaxation point. Decide comparisons and check the full relaxation
        // along the trail before refining spurious points, including when a nonlinear logic selects a probe
        // before any product is registered.
        private val probingNonlinear = nonlinear.hasProducts || probe != SmtProbeLimits.None
        private val branching = if (probingNonlinear) comparisonBranching else focusedBranching
        private val decisionBudget = controls.nodeBudget?.let { budget ->
            SearchDecisionBudget {
                val available = !budget.allowance.exhausted()
                budget.allowance.spend()
                available
            }
        } ?: SearchDecisionBudget.Unlimited
        private val maxDecisions = minOf(
            controls.maxDecisions, controls.nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE, probe.maxDecisions,
        )

        private val observer = object : SearchRunObserver {
            override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                lastCheckDecisions++
            }

            override fun onCommitBoolean(literal: Int, decisionLevel: Int) {
                lastCheckDecisions++
            }

            override fun onConflict(decision: SearchDecision?) {
                lastCheckConflicts++
                branching.onConflict(decision)
            }

            override fun onConflictBoolean(literal: Int) {
                lastCheckConflicts++
                branching.onConflictBoolean(literal)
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
                // An accepted leaf keeps its model even when the query is stopped now.
                val boolVals = completeAcceptedBooleans()
                // The snapshot may add arithmetic columns, which the point does not cover.
                capturedCell = cost?.let { captureCell(it, boolVals) }
                capturedModel = captureModelSnapshot(boolVals)
            }
        }

        // Null when the check paused before a decision or a refinement of products, or was cut.
        fun next(): SmtTermCheckResult? {
            verdict?.let { return it }
            check(!closed) { "SMT check is closed" }
            var paused = false
            try {
                verdict = advanceUncut()
                paused = verdict == null
                return verdict
            } finally {
                if (!paused) close()
            }
        }

        override fun close() {
            if (closed) return
            closed = true
            release()
        }

        private fun advanceUncut(): SmtTermCheckResult? {
            val result = try {
                advance()
            } catch (stopped: CancellationException) {
                if (!wasCut()) throw stopped
                release()
                return null
            }
            if (result !is SmtTermCheckResult.Unknown || !wasCut()) return result
            release()
            return null
        }

        private fun wasCut(): Boolean = cut() && !cancellation() && !controls.cancellation()

        private fun release() {
            query?.close()
            query = null
            if (!hasOpenQuery) return
            hasOpenQuery = false
            lastCheckWork = queryWorkUsed
            lastCheckRefinements = nonlinear.queryRefinements
            nonlinear.endQuery()
            queryStop = ExecutionControl.Never
            hasQueryStop = false
            hasDistinctQueryStop = false
            hasQueryAccounting = false
            queryWorkLimit = 0L
            queryWorkUsed = 0L
        }

        private fun advance(): SmtTermCheckResult? {
            if (query == null) prepare()?.let { return it }
            return checkNotNull(query).next()?.let(::verdictOf)
        }

        private fun prepare(): SmtTermCheckResult? {
            if (rootUnsat) return SmtTermCheckResult.Unsatisfiable(emptyList(), emptyList())
            beginQuery()
            // The model of a query reads every Boolean of the session, the bits of an unused word included.
            combinedControl.charge(allocatedBoolCount.toLong())
            if (combinedControl()) return unknown()
            if (!flushPendingPermanentClauses()) return unknown()
            when (flushComponentClauses()) {
                ComponentResult.Consistent -> Unit
                is ComponentResult.Conflict -> rootUnsat = true
                ComponentResult.Indeterminate -> return unknown()
            }
            if (rootUnsat) return SmtTermCheckResult.Unsatisfiable(emptyList(), emptyList())
            if (!flushPendingBoolCcNodes() || !flushPendingBvCcNodes()) return unknown()
            if (!lira.beginQuery(search, combinedControl, useDifferences = !probingNonlinear)) return unknown()
            relevant.beginQuery()
            query = search.openAssumptionQuery(
                assumptions = activeLiterals(),
                numBoolVars = 0,
                params = SearchSolveParams(maxDecisions = maxDecisions, restart = createRestartPolicy()),
                booleanBranching = branching,
                observer = observer,
                decisionBudget = decisionBudget,
                pauseBeforeDecision = pauseBeforeDecision,
            )
            return null
        }

        private fun beginQuery() {
            check(!recordsClauses) { "a recording session answers no query" }
            check(!hasOpenQuery) { "another SMT check is open" }
            hasOpenQuery = true
            queryStop = controls.cancellation or cut
            hasQueryStop = queryStop !== ExecutionControl.Never
            hasDistinctQueryStop = hasQueryStop &&
                queryStop.unboundStopControl() !== cancellation.unboundStopControl()
            hasQueryAccounting = queryStop.accounting != null
            queryWorkLimit = when {
                controls.workLimit > 0L && probe.workLimit > 0L -> minOf(controls.workLimit, probe.workLimit)
                controls.workLimit > 0L -> controls.workLimit
                else -> probe.workLimit
            }
            queryWorkUsed = 0L
            nonlinear.beginQuery(probe.maxRefinements, pauseBeforeDecision)
            lazyBv.beginQuery()
        }

        private fun activeLiterals(): IntArray {
            val activeLits = IntArrayList()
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
            return activeLits.toIntArray()
        }

        private fun verdictOf(result: AssumptionSearchResult): SmtTermCheckResult = when (result) {
            is AssumptionSearchResult.Satisfied -> {
                if (pendingBoolCcNodes.size > 0 || pendingBvCcNodes.size > 0 ||
                    bvDomain.hasPendingClauses() || nonlinear.hasPendingClauses() ||
                    lazyBv.hasPendingClauses()
                ) {
                    unknown()
                } else {
                    lastCheckOptimum = capturedCell?.optimum(combinedControl) { spent ->
                        combinedControl.charge(spent.preparationWork + spent.floatWork + spent.continuationWork)
                    }
                    SmtTermCheckResult.Satisfiable(
                        capturedModel ?: error("model observer did not capture satisfying leaf"),
                    )
                }
            }
            is AssumptionSearchResult.Unsatisfiable -> unsatVerdict(result.unsatCore)
            AssumptionSearchResult.Indeterminate -> unknown()
        }

        private fun unsatVerdict(initialCore: IntArray): SmtTermCheckResult.Unsatisfiable {
            val core = if (search.isRootRefuted) {
                IntArray(0)
            } else if (minimizeCore) {
                minimizeAssumptionCore(
                    branching = branching,
                    initialCore = initialCore,
                    scopeActivationLits = scopeActivationSet(scopes),
                    maxDecisions = maxDecisions,
                    decisionBudget = decisionBudget,
                )
            } else {
                initialCore
            }
            if (search.isRootRefuted) {
                rootUnsat = true
                return SmtTermCheckResult.Unsatisfiable(emptyList(), emptyList())
            }
            return namedCore(core)
        }

        private fun namedCore(core: IntArray): SmtTermCheckResult.Unsatisfiable {
            val coreNames = LinkedHashSet<String>()
            val coreAssumptions = IntHashSet()
            for (lit in core) {
                namedLitToName[lit]?.let(coreNames::add)
                val index = assumptionLitToIndex.getOrDefault(lit, -1)
                if (index >= 0) coreAssumptions.add(index)
            }
            return SmtTermCheckResult.Unsatisfiable(coreNames.toList(), coreAssumptions.toSortedIntArray().asList())
        }

        private fun unknown(): SmtTermCheckResult.Unknown = unknownWithProbeStatus(controls, probe)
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

    private fun flushPendingBoolCcNodes(): Boolean = flushPendingNodes(pendingBoolCcNodes, ::ensureBoolLiteral)

    private fun flushPendingBvCcNodes(): Boolean = flushPendingNodes(pendingBvCcNodes) { ccNode ->
        val sortId = cc.sortOf(ccNode)
        val sort = idToSort.getOrNull(sortId) as? SmtTermSort.BitVector
        sort == null || ensureBits(ccNode, sortId, sort)
    }

    // Keeps the nodes from the first one that could not be settled on.
    private inline fun flushPendingNodes(nodes: IntArrayList, settle: (Int) -> Boolean): Boolean {
        var i = 0
        while (i < nodes.size) {
            if (!settle(nodes[i])) {
                val remaining = nodes.size - i
                for (j in 0 until remaining) nodes[j] = nodes[i + j]
                nodes.truncateTo(remaining)
                return false
            }
            i++
        }
        nodes.clear()
        return true
    }

    // Answers false when the allocation was interrupted.
    private fun ensureBoolLiteral(ccNode: Int): Boolean {
        if (boolDomain.boolLitOf(ccNode) >= 0) return true
        val lit = (search.allocateBoolean() ?: return false) shl 1
        syncAllocatedBools(lit)
        linkBoolCcNode(ccNode, lit)
        return true
    }

    // Answers false when the allocation was interrupted.
    private fun ensureBits(ccNode: Int, sortId: Int, sort: SmtTermSort.BitVector): Boolean {
        if (bvDomain.bitsOf(ccNode) != null) return true
        val bits = tryAllocateBvBits(sort.width) ?: return false
        bvDomain.register(ccNode, sortId, bits)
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
            return bvDomain.equalityAtom(ctx, a, b)
        }
        return sharer.equalityLiteral(ctx, a, b)
    }

    private fun defersClauses(estimate: Long): Boolean =
        !recordsClauses && permanentClauseCount + estimate > eagerWordClauses

    private fun bvBitsEqualTerm(bitsA: IntArray, bitsB: IntArray): SmtTerm {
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
            if (equalityWithConstant(trueLit, a, b) == Lit.NONE) nonTrivial++
        }
        val estimatedClauses = nonTrivial.toLong() * SmtTuning.BV_XOR_CLAUSES +
            if (diffCount > 1) diffCount.toLong() + 1L else 0L
        if (estimatedClauses > 0L && defersClauses(estimatedClauses)) {
            return boolTerm(registerLazyBvOp(LazyBvOpKind.COMP, resolvedA, resolvedB)[0])
        }
        val eqLits = IntArrayList(resolvedA.size)
        for (i in resolvedA.indices) {
            val a = resolvedA[i]
            val b = resolvedB[i]
            if (a == b) continue
            val equal = equalityWithConstant(trueLit, a, b)
            eqLits.add(if (equal != Lit.NONE) equal else xorGate(a, b) xor 1)
        }
        if (eqLits.size == 0) return boolConst(true)
        if (eqLits.size == 1) return boolTerm(eqLits[0])
        return boolTerm(junctionGate(IntArray(eqLits.size) { eqLits[it] xor 1 }, flip = 1))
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
        branching: HeuristicBooleanBranching,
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
            relevant.beginQuery()
            val verdict = search.solveWithAssumptions(
                assumptions = probe,
                numBoolVars = 0,
                params = SearchSolveParams(maxDecisions = maxDecisions, restart = createRestartPolicy()),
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

    private fun createRestartPolicy(): SearchRestartPolicy = SmtSearchRestart(
        decisionBase = SmtTuning.LOW_CONFLICT_RESTART_DECISIONS,
        clauseGrowthLimit = lowConflictClauseGrowth,
        clauseCount = { search.learnedClauseCount },
    )

    private fun throwIfInterrupted() {
        if (combinedControl()) throw CancellationException("SMT session interrupted")
    }

    // A component that stops early gives the same null or false as one that cannot take the term.
    private fun failed(message: String): Nothing {
        throwIfInterrupted()
        error(message)
    }

    private fun allocateBoolLit(): Int {
        if (recorder != null) return recorder.allocate()
        val variable = search.allocateBoolean() ?: failed("failed to allocate dynamic Boolean variable")
        if (variable + 1 > allocatedBoolCount) allocatedBoolCount = variable + 1
        return variable shl 1
    }

    private fun addIntColumn(lower: BigInt? = null, upper: BigInt? = null): Int =
        if (recorder != null) recorder.integer(lower, upper) else lira.addIntVariable(lower, upper)

    private fun addRealColumn(): Int = if (recorder != null) recorder.real() else lira.addRealVariable()

    private fun productKey(ka: VarKey, kb: VarKey, isReal: Boolean): VarKey {
        val rec = recorder ?: return VarKey(nonlinear.registerProduct(ka.varId, kb.varId, isReal), isReal)
        return when {
            !ka.isReal && !kb.isReal -> VarKey(rec.product(ka.varId, kb.varId, real = false), isReal = false)
            ka.isReal && kb.isReal -> VarKey(rec.product(ka.varId, kb.varId, real = true), isReal = true)
            !ka.isReal -> VarKey(rec.mixedProduct(ka.varId, kb.varId), isReal = true)
            else -> VarKey(rec.mixedProduct(kb.varId, ka.varId), isReal = true)
        }
    }

    private fun productColumn(left: Int, right: Int, isReal: Boolean): Int =
        if (recorder != null) recorder.product(left, right, isReal) else nonlinear.registerProduct(left, right, isReal)

    // States `form op 0` in every model.
    private fun stateRow(form: AffineForm, op: LinearOp, strict: Boolean = false) {
        val bound = form.constant.negated()
        if (recorder != null) {
            recorder.row(Lit.NONE, form.columns(), form.coefficients(), op, bound, strict)
        } else {
            check(lira.addRow(form.toBoundTerms(), op, bound, strict = strict)) { "failed to register a linear row" }
        }
    }

    // The literal of `form op 0`. The recorded rows say everything, so the ones that [indicators] repeats over Booleans
    // to propagate a comparison earlier are left out.
    private fun recordedAtom(
        recorder: ProblemRecorder,
        form: AffineForm,
        op: LinearOp,
        strict: Boolean = false,
    ): Int = recorder.atom(form.columns(), form.coefficients(), op, form.constant.negated(), strict)

    private fun syncAllocatedBools(literal: Int) {
        val variable = literal ushr 1
        if (variable + 1 > allocatedBoolCount) allocatedBoolCount = variable + 1
    }

    private fun flushComponentClauses(): ComponentResult {
        val bitVectors = bvDomain.flushPendingClauses(search)
        if (bitVectors !is ComponentResult.Consistent) return bitVectors
        val products = nonlinear.flushPendingClauses(search)
        if (products !is ComponentResult.Consistent) return products
        return lazyBv.flushPendingClauses(search)
    }

    private fun flushPendingPermanentClauses(): Boolean {
        if (!rootUnsat) {
            when (pendingPermanentClauses.flush(search)) {
                ComponentResult.Consistent -> return true
                is ComponentResult.Conflict -> rootUnsat = true
                ComponentResult.Indeterminate -> return false
            }
        }
        pendingPermanentClauses.clear()
        return true
    }

    private fun addPermanentClause(literals: IntArray) {
        if (rootUnsat) return
        emittedPermanentClauses++
        if (recorder != null) {
            if (!recorder.add(literals)) rootUnsat = true
            return
        }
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
        boolLit: Int = -1,
        ccNode: Int = -1,
        affine: AffineForm? = null,
        bits: IntArray? = null,
        bitSlice: IntBitSlice? = null,
    ): SmtTerm {
        check(!recordsClauses || ccNode < 0 || ccNode == ccTrue || ccNode == ccFalse) {
            "a recording session holds only Booleans, words, numbers and identities"
        }
        val id = termSorts.size
        termSorts.add(sort)
        termBoolLit.add(boolLit)
        termCcNode.add(ccNode)
        termAffine.add(affine)
        termBits.add(bitSlice ?: bits?.let(::intBitSliceOf))
        if (ccNode >= 0 && ccNodeToTermId.getOrDefault(ccNode, -1) < 0) {
            ccNodeToTermId.put(ccNode, id)
        }
        return SmtTerm(id, sort)
    }

    private fun boolTerm(literal: Int): SmtTerm = registerTerm(SmtTermSort.Bool, boolLit = literal)

    private fun linearTerm(sort: SmtTermSort, affine: AffineForm): SmtTerm = registerTerm(sort, affine = affine)

    private fun linkVariable(ccNode: Int, variable: Int, isReal: Boolean) {
        if (isReal) {
            ccNodeToRealVar.put(ccNode, variable)
            sharer.shareRealTerm(ccNode, variable)
        } else {
            ccNodeToIntVar.put(ccNode, variable)
            sharer.shareIntTerm(ccNode, variable)
        }
    }

    private fun shareVariable(variable: Int, isReal: Boolean): Int =
        cc.addConstant(if (isReal) realSortId else intSortId).also { linkVariable(it, variable, isReal) }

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

            SmtTermSort.Int, SmtTermSort.Real -> {
                val affine = requireNotNull(termAffine[term.id])
                val constant = affine.constant
                val isReal = term.sort == SmtTermSort.Real
                if (affine.terms.isNotEmpty() || (!isReal && !constant.isInteger)) {
                    shareVariable(materializeAffineVar(affine, isReal), isReal)
                } else if (isReal) {
                    realConstCcCache.getOrPut(constant) {
                        shareVariable(lira.addRealVariable(lower = constant, upper = constant), isReal)
                    }
                } else {
                    intConstCcCache.getOrPut(constant.num) {
                        shareVariable(lira.addIntVariable(lower = constant.num, upper = constant.num), isReal)
                    }
                }
            }

            is SmtTermSort.BitVector -> {
                val bits = bvLiterals(term)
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
                registerTerm(sort, boolLit = lit, ccNode = ccNode)
            }

            SmtTermSort.Int -> registerTerm(
                sort, ccNode = ccNode, affine = AffineForm.singleInt(sharedVariable(ccNode, isReal = false)),
            )

            SmtTermSort.Real -> registerTerm(
                sort, ccNode = ccNode, affine = AffineForm.singleReal(sharedVariable(ccNode, isReal = true)),
            )

            is SmtTermSort.BitVector -> {
                val sortId = internSortId(sort)
                val bits = bvDomain.bitsOf(ccNode)
                    ?: IntArray(sort.width) { allocateBoolLit() }.also { bvDomain.register(ccNode, sortId, it) }
                registerTerm(sort, ccNode = ccNode, bits = bits)
            }

            is SmtTermSort.Uninterpreted, is SmtTermSort.Array -> {
                registerTerm(sort, ccNode = ccNode)
            }

            is SmtTermSort.Datatype -> {
                val sortId = internSortId(sort)
                if (registerDatatypeTerm) datatypes.registerTerm(ccNode, sortId, userTerm = true)
                registerTerm(sort, ccNode = ccNode)
            }
        }
    }

    private fun sharedVariable(ccNode: Int, isReal: Boolean): Int {
        val existing = (if (isReal) ccNodeToRealVar else ccNodeToIntVar).getOrDefault(ccNode, -1)
        if (existing >= 0) return existing
        val variable = if (isReal) lira.addRealVariable() else lira.addIntVariable()
        linkVariable(ccNode, variable, isReal)
        return variable
    }

    private fun onDynamicTheoryTerm(ccNode: Int, sortId: Int) {
        when (sortId) {
            intSortId -> sharedVariable(ccNode, isReal = false)
            realSortId -> sharedVariable(ccNode, isReal = true)
            boolSortId -> if (!ensureBoolLiteral(ccNode)) pendingBoolCcNodes.add(ccNode)

            else -> {
                val sort = idToSort.getOrNull(sortId)
                when {
                    sort is SmtTermSort.BitVector ->
                        if (!ensureBits(ccNode, sortId, sort)) pendingBvCcNodes.add(ccNode)

                    datatypes.isDatatypeSort(sortId) -> {
                        datatypes.registerTerm(ccNode, sortId, userTerm = false)
                    }
                }
            }
        }
    }

    private fun isFiniteSortId(sortId: Int): Boolean = idToSort.getOrNull(sortId)?.let(::isFiniteTermSort) ?: false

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
        relevant.requireLiteral(lit)
        boolDomain.register(ccNode, lit)
    }

    private fun materializeAffineVar(affine: AffineForm, isReal: Boolean): Int {
        if (affine.constant == BigFraction.ZERO && affine.terms.size == 1) {
            val (key, coeff) = affine.terms.entries.first()
            if (coeff == BigFraction.ONE && key.isReal == isReal) return key.varId
        }
        val fresh = if (isReal) addRealColumn() else addIntColumn()
        val column = if (isReal) AffineForm.singleReal(fresh) else AffineForm.singleInt(fresh)
        stateRow(column - affine, LinearOp.EQ)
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
        if (recorder != null) return boolTerm(recordedAtom(recorder, diff, LinearOp.LE, strict))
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
        arithmeticVariables.add(lit ushr 1)
        indicators.stateBound(lit, diff.toBoundTerms(), diff.constant.negated(), strict, search)
        return boolTerm(lit)
    }

    // Materializes an independent Boolean snapshot for an accepted leaf. Unassigned variables filled by lazy
    // bit-vector checks keep their computed values, open comparisons read the arithmetic point, and any other
    // open Boolean is false.
    private fun completeAcceptedBooleans(): BooleanArray {
        combinedControl.charge(allocatedBoolCount.toLong())
        val values = if (arithmeticVariables.isEmpty()) {
            search.booleansWithFalseDefault(allocatedBoolCount)
        } else {
            BooleanArray(allocatedBoolCount).also { array ->
                for (variable in array.indices) {
                    val assigned = search.rawBoolValue(variable)
                    if (assigned >= 0) {
                        array[variable] = assigned == 1
                    } else if (variable in arithmeticVariables) {
                        array[variable] = lira.comparisonValue(variable shl 1)
                    }
                }
            }
        }
        lazyBv.applyCompletedValues(search, values)
        return values
    }

    // Reads one literal of the completion, so that a few words do not take every Boolean of the session.
    private fun completedTruth(literal: Int): Boolean {
        val assigned = search.rawLiteralTruth(literal)
        if (assigned >= 0) return assigned == 1
        val variable = literal ushr 1
        val filled = lazyBv.completedBoolValue(search, variable)
        val value = when {
            filled >= 0 -> filled == 1
            !arithmeticVariables.isEmpty() && variable in arithmeticVariables ->
                lira.comparisonValue(variable shl 1)
            else -> false
        }
        return value == Lit.isPositive(literal)
    }

    // The arithmetic freedom around the point of the current leaf. Each peer theory keeps the choices it reads off
    // that point, so every point of the cell completes to a model with the same assignment and the same classes.
    private fun captureCell(cost: SmtTerm, boolVals: BooleanArray): BranchCell? {
        val affine = requireNotNull(termAffine[cost.id])
        val cell = lira.modelCell { boolVals.truth(it) } ?: return null
        val activity = HashMap<Int, BigFraction>()
        for ((key, coefficient) in affine.terms) activity[cell.column(key.varId, key.isReal)] = coefficient
        sharer.arrange(cell)
        nonlinear.linearize(cell, activity.keys)
        return cell.toBranchCell(activity, affine.constant)
    }

    private fun captureModelSnapshot(boolVals: BooleanArray): SmtTermModel {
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
        val constructors = datatypes.snapshotModel()
        val allSelectors = ArrayList<SmtDatatypeSelectorEntry>(datatypeSelectorEntries.size)
        allSelectors.addAll(datatypeSelectorEntries)
        val existingSelectorTerms = IntHashSet()
        for (entry in datatypeSelectorEntries) existingSelectorTerms.add(entry.result.id)
        for (rec in constructors.selectorApplications) {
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
        val classes = cc.snapshotModel()
        val integers = Array(lira.intVarCount) { v -> lira.currentIntValue(v) ?: BIG_ZERO }
        val reals = Array(lira.realVarCount) { v -> lira.currentRealValue(v) ?: BigFraction.ZERO }
        val affineSnapshot = termAffine.toList()
        val terms = SmtModelTerms(
            sorts = idToSort.toList(),
            datatypes = datatypeDeclarations.toMap(),
            termLiterals = termBoolLit.toIntArray(),
            termNodes = termCcNode.toIntArray(),
            termBits = Array(termBits.size) { termBits[it] },
            nodeSources = IntArray(classes.termCount) { node ->
                when (classes.sortOf(node)) {
                    boolSortId -> boolDomain.boolLitOf(node)
                    intSortId -> ccNodeToIntVar.getOrDefault(node, -1)
                    realSortId -> ccNodeToRealVar.getOrDefault(node, -1)
                    else -> -1
                }
            },
            nodeBits = Array(classes.termCount) { bvDomain.bitsOf(it) },
            trueNode = ccTrue,
            falseNode = ccFalse,
            functionApps = functionApps.mapValues { (_, applications) -> applications.toList() },
            arraySelects = allSelects,
            arrayStores = arrayStoreEntries.toList(),
            datatypeSelectors = allSelectors,
        )
        val assignment = SmtModelAssignment(
            booleans = boolVals,
            integers = integers,
            reals = reals,
            classes = classes,
            constructors = constructors,
            integerValue = { termId -> affineSnapshot.getOrNull(termId)?.evaluate(integers, reals) },
            realValue = { termId ->
                affineSnapshot.getOrNull(termId)?.let { SmtModelReal.Rational(it.evaluate(integers, reals)) }
            },
        )
        return SmtModelSynthesis(terms, assignment).model()
    }

    // The model of a recording session at one point of its recorded problem, whose columns are read by their numbers.
    // Terms of a free sort have the same value exactly when their identities are equal, and so do compared terms of a
    // datatype and their numbers. A witness comes after the lowering is over, so this also answers once the session is
    // closed, and to several threads.
    internal fun recordedModel(
        booleans: BooleanArray,
        integers: Array<BigInt>,
        reals: SmtModelReals,
    ): SmtTermModel {
        val realValues = HashMap<Int, SmtModelReal>()
        fun integerValue(termId: Int): BigFraction =
            requireNotNull(termAffine[termId]).evaluate(integers, emptyArray<BigFraction>())
        fun realValue(termId: Int): SmtModelReal = realValues.getOrPut(termId) {
            requireNotNull(termAffine[termId]).evaluate(integers, reals)
        }
        val nodes = IntArray(termSorts.size) { -1 }
        val representatives = IntArrayList()
        val sorts = IntArrayList()
        for ((sort, terms) in identities) {
            val nodeOfIdentity = HashMap<BigFraction, Int>()
            for (term in terms) {
                val node = representatives.size
                nodes[term.id] = node
                val identity = integerValue(term.id)
                representatives.add(nodeOfIdentity.getOrPut(identity) { node })
                sorts.add(sortIds.getValue(sort))
            }
        }
        fun valueOf(term: SmtTerm): Any = when (term.sort) {
            SmtTermSort.Bool -> booleans.truth(termBoolLit[term.id])
            is SmtTermSort.BitVector -> booleans.bitString(requireNotNull(termBits[term.id]))
            SmtTermSort.Real -> realValue(term.id)
            else -> integerValue(term.id)
        }
        val datatypeValues = recordedDatatypes.values({ integerValue(it.id).num.toLong() }, ::valueOf)
        val valueClasses = HashMap<Int, SmtDatatypeValue>()
        val classOfValue = HashMap<Any, Int>()
        fun addDatatypeTerm(termId: Int, key: Any, value: SmtDatatypeValue) {
            val node = representatives.size
            nodes[termId] = node
            representatives.add(classOfValue.getOrPut(key) { node.also { valueClasses[it] = value } })
            sorts.add(sortIds.getValue(value.layout.sort))
        }
        for (node in recordedDatatypes.nodes) {
            val value = datatypeValues.getValue(node.resolved())
            addDatatypeTerm(node.term.id, value, value)
        }
        if (recordedDatatypes.isDeclared) {
            for ((termId, sort) in termSorts.withIndex()) {
                if (sort !is SmtTermSort.Datatype || termAffine[termId] == null) continue
                val constructor = integerValue(termId).num.toLong().toInt()
                val value = SmtDatatypeValue(recordedDatatypes.layoutOf(sort), constructor)
                addDatatypeTerm(termId, sort to constructor, value)
            }
        }
        val asked = functionApps.values.flatMap { applications ->
            applications.flatMap { (arguments, result) -> arguments + result }
        } + recordedDatatypes.nodes.flatMap { it.fields.values }
        val contents = recordedArrays.contents(asked, holds = { booleans.truth(termBoolLit[it.id]) }) { term ->
            recordedDatatypes.nodeOrNull(term)?.let { datatypeValues.getValue(it.resolved()) } ?: valueOf(term)
        }
        val selects = ArrayList<SmtArraySelectEntry>()
        val defaults = HashMap<Int, SmtTerm>()
        for (content in contents) {
            val node = representatives.size
            nodes[content.array.id] = node
            representatives.add(node)
            sorts.add(sortIds.getValue(content.array.sort))
            content.elsewhere?.let { defaults[node] = it }
            for (read in content.reads) selects.add(SmtArraySelectEntry(read.value, content.array, read.index))
        }
        val terms = SmtModelTerms(
            sorts = idToSort,
            datatypes = emptyMap(),
            termLiterals = termBoolLit.toIntArray(),
            termNodes = nodes,
            termBits = Array(termBits.size) { termBits[it] },
            nodeSources = IntArray(0),
            nodeBits = emptyArray(),
            trueNode = -1,
            falseNode = -1,
            functionApps = functionApps,
            arraySelects = selects,
            arrayStores = emptyList(),
            datatypeSelectors = datatypeSelectorEntries,
            arrayDefaults = defaults,
            datatypeClasses = valueClasses,
        )
        val assignment = SmtModelAssignment(
            booleans = booleans,
            integers = integers,
            // Only a value for a declared datatype keeps clear of them, and [terms] lists none.
            reals = emptyArray(),
            classes = CongruenceModel(representatives.toIntArray(), sorts.toIntArray()),
            constructors = DatatypeModelSnapshot(MutableIntObjectMap(), emptyList()),
            integerValue = ::integerValue,
            realValue = ::realValue,
        )
        return SmtModelSynthesis(terms, assignment).model()
    }

    private data class VarKey(val varId: Int, val isReal: Boolean) {
        val source: SearchValueKey get() = if (isReal) SearchRealValue(varId) else SearchIntValue(varId)
    }

    private class AffineForm(
        val terms: Map<VarKey, BigFraction>,
        val constant: BigFraction,
        val isReal: Boolean,
    ) {
        operator fun plus(other: AffineForm): AffineForm {
            val merged = LinkedHashMap<VarKey, BigFraction>(terms.size + other.terms.size)
            for ((k, v) in terms) merged[k] = v
            for ((k, v) in other.terms) merged.addTerm(k, v)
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
            SourceBoundTerm(key.source, coeff)
        }

        fun columns(): IntArray {
            val columns = IntArray(terms.size)
            var next = 0
            for (key in terms.keys) {
                columns[next++] = if (key.isReal) Term.ofRealVar(key.varId) else Term.ofIntVar(key.varId)
            }
            return columns
        }

        fun coefficients(): List<BigFraction> = terms.values.toList()

        fun evaluate(intValues: Array<BigInt>, realValues: Array<BigFraction>): BigFraction {
            var acc = constant
            for ((key, coeff) in terms) {
                val value = if (key.isReal) {
                    realValues.getOrNull(key.varId) ?: BigFraction.ZERO
                } else {
                    BigFraction.ofInteger(intValues.getOrNull(key.varId) ?: BIG_ZERO)
                }
                acc += coeff * value
            }
            return acc
        }

        fun evaluate(integers: Array<BigInt>, reals: SmtModelReals): SmtModelReal {
            var rational = constant
            val irrational = ArrayList<Pair<BigFraction, ExactRealValue>>()
            for ((key, coeff) in terms) {
                if (!key.isReal) {
                    rational += coeff * BigFraction.ofInteger(integers[key.varId])
                    continue
                }
                val value = reals.column(key.varId) ?: continue
                val point = value.rational
                if (point == null) irrational.add(coeff to value) else rational += coeff * point
            }
            return reals.sum(rational, irrational)
        }

        companion object {
            fun constant(value: BigFraction, isReal: Boolean): AffineForm = AffineForm(emptyMap(), value, isReal)
            fun singleInt(varId: Int): AffineForm =
                AffineForm(mapOf(VarKey(varId, isReal = false) to BigFraction.ONE), BigFraction.ZERO, isReal = false)

            fun singleReal(varId: Int): AffineForm =
                AffineForm(mapOf(VarKey(varId, isReal = true) to BigFraction.ONE), BigFraction.ZERO, isReal = true)
        }
    }

    // Resolves each bit-vector word at root and returns null when any two words already match identically.
    private fun resolveDistinctWordsOrNull(args: List<SmtTerm>): Array<IntArray>? {
        val seen = HashSet<IntArrayKey>(args.size * 2)
        return Array(args.size) { idx ->
            combinedControl.charge(1L)
            throwIfInterrupted()
            val raw = bvLiterals(args[idx])
            val resolved = IntArray(raw.size) { resolveRootLiteral(raw[it]) }
            if (!seen.add(IntArrayKey(resolved))) return null
            resolved
        }
    }

    private fun assertRootBitVectorDistinct(args: List<SmtTerm>, width: Int) {
        val resolved = resolveDistinctWordsOrNull(args) ?: run {
            rootUnsat = true
            return
        }
        val rec = recorder
        if (rec != null && fitsAllDifferent(args.size, width)) {
            val columns = IntArray(args.size) { Term.ofIntVar(bvIntChannel(resolved[it], width).column) }
            rec.distinct(columns)
            return
        }
        if (args.size >= SmtTuning.BV_DISTINCT_SORT_MIN_ARITY) {
            val sorted = BitVectorCircuit(bvSortGates()).sort(resolved.map { it.asList() })
            for (i in 0 until sorted.lastIndex) {
                if (rootUnsat) return
                assertRootBitsDiffer(sorted[i], sorted[i + 1])
            }
            return
        }
        val hasTheory = rec != null &&
            (functionSymbols.isNotEmpty() || recordedArrays.nodes.isNotEmpty() || recordedDatatypes.isDeclared)
        forEachPair(args.size) { i, j ->
            if (rootUnsat) return
            if (bothHaveCcNodes(args[i], args[j]) || hasTheory) {
                assertRootDifferent(args[i], args[j])
            } else {
                assertRootBitsDiffer(resolved[i], resolved[j])
            }
        }
    }

    // Whether words of this width can go to an AllDifferent over one integer column each.
    private fun fitsAllDifferent(count: Int, width: Int): Boolean =
        width <= SmtTuning.BV_DISTINCT_ALLDIFF_MAX_WIDTH && count >= SmtTuning.BV_DISTINCT_ALLDIFF_MIN_ARITY

    private fun bitVectorDistinct(args: List<SmtTerm>, width: Int): SmtTerm {
        val resolved = resolveDistinctWordsOrNull(args) ?: return boolConst(false)
        val rec = recorder
        if (rec != null && fitsAllDifferent(args.size, width)) {
            var domainMin = Long.MAX_VALUE
            var domainMax = Long.MIN_VALUE
            val columns = IntArray(args.size) { idx ->
                val channel = bvIntChannel(resolved[idx], width)
                if (channel.min < domainMin) domainMin = channel.min
                if (channel.max > domainMax) domainMax = channel.max
                Term.ofIntVar(channel.column)
            }
            val domainSize = (domainMax - domainMin + 1L).toInt()
            return boolTerm(rec.reifiedDistinct(columns, domainMin, domainSize))
        }
        if (args.size >= SmtTuning.BV_DISTINCT_SORT_MIN_ARITY) {
            val lit = BitVectorCircuit(bvSortGates()).distinct(resolved.map { it.asList() })
            return boolTermOf(lit)
        }
        return pairwiseDistinct(args)
    }

    // Channels a small-width bit-vector word into a bounded integer column `[minVal, maxVal]` for AllDifferent.
    private fun bvIntChannel(resolvedBits: IntArray, width: Int): BvIntChannel {
        val key = IntArrayKey(resolvedBits)
        bvIntChannels[key]?.let { return it }
        val falseLit = trueLit xor 1
        var minVal = 0L
        var maxVal = 0L
        var constRhs = 0L
        val coeffs = LinkedHashMap<Int, Long>(width)
        for (i in 0 until width) {
            val bit = resolvedBits[i]
            val weight = 1L shl i
            when (bit) {
                trueLit -> {
                    minVal += weight
                    maxVal += weight
                    constRhs += weight
                }
                falseLit -> Unit
                else -> {
                    maxVal += weight
                    val col = indicatorColumn(Lit.variable(bit))
                    if (Lit.isPositive(bit)) {
                        coeffs[col] = (coeffs[col] ?: 0L) - weight
                    } else {
                        constRhs += weight
                        coeffs[col] = (coeffs[col] ?: 0L) + weight
                    }
                }
            }
        }
        val column = addIntColumn(bigIntOf(minVal), bigIntOf(maxVal))
        val nonZero = coeffs.entries.filter { it.value != 0L }
        if (nonZero.isNotEmpty()) {
            val rec = requireNotNull(recorder)
            val rowCols = IntArray(nonZero.size + 1)
            val rowCoeffs = ArrayList<BigFraction>(nonZero.size + 1)
            rowCols[0] = Term.ofIntVar(column)
            rowCoeffs.add(BigFraction.ONE)
            var idx = 1
            for ((c, coeff) in nonZero) {
                rowCols[idx++] = Term.ofIntVar(c)
                rowCoeffs.add(BigFraction.ofLong(coeff))
            }
            rec.row(Lit.NONE, rowCols, rowCoeffs, LinearOp.EQ, BigFraction.ofLong(constRhs))
        }
        return BvIntChannel(column, minVal, maxVal).also { bvIntChannels[key] = it }
    }

    // Emits a single disjunction clause `∨_k (left[k] xor right[k])` asserting root-level word inequality.
    private fun assertRootBitsDiffer(left: List<Int>, right: List<Int>) {
        val diffLits = IntArrayList(left.size)
        for (i in left.indices) {
            combinedControl.charge(1L)
            throwIfInterrupted()
            val a = resolveRootLiteral(left[i])
            val b = resolveRootLiteral(right[i])
            if (a == b) continue
            if (a == (b xor 1)) return
            val equal = equalityWithConstant(trueLit, a, b)
            val diff = if (equal == Lit.NONE) gateClauses.xor(a, b) else equal xor 1
            diffLits.add(diff)
        }
        if (diffLits.size == 0) {
            rootUnsat = true
        } else {
            addPermanentClause(diffLits.toIntArray())
        }
    }

    private fun assertRootBitsDiffer(left: IntArray, right: IntArray) =
        assertRootBitsDiffer(left.asList(), right.asList())

    private fun bvSortGates(): LiteralGates = object : LiteralGates(
        gateClauses,
        SmtTuning.BV_DISTINCT_SORT_GATE_CACHE_LIMIT,
    ) {
        override val one: Int get() = trueLit
        override val refuted: Boolean get() = rootUnsat

        override fun step() {
            combinedControl.charge(1L)
            throwIfInterrupted()
        }

        override fun resolve(literal: Int): Int = resolveRootLiteral(literal)
    }

    private class BvIntChannel(val column: Int, val min: Long, val max: Long)

    private class IntArrayKey(val values: IntArray) {
        private val hash = values.contentHashCode()
        override fun hashCode(): Int = hash
        override fun equals(other: Any?): Boolean = other is IntArrayKey && values.contentEquals(other.values)
    }

    private class ComparedWords(val left: IntArray, val right: IntArray, val equal: Int)

    private data class FunctionEntry(val symbol: SmtFunctionSymbol, val ccSymbol: Int)
    private data class NamedAssertion(val name: String, val activationLit: Int)
    private class ScopeFrame(
        val activationLit: Int,
        val namedAssertions: ArrayList<NamedAssertion> = ArrayList(),
    )

    // Ensures every Bool-sorted congruence node belongs to either ccTrue or ccFalse before a leaf is accepted.
    internal class BoolDomainComponent(
        private val cc: CongruenceClosureComponent,
    ) : LiteralSplitComponent(SearchBranchKind.Finite) {
        private var ccTrue = -1
        private var ccFalse = -1
        private val nodes = IntArrayList()
        private val lits = IntArrayList()
        private val nodeToLit = MutableIntIntMap()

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

        override fun check(context: SearchContext): ComponentCheck {
            val cancellation = context.executionControls.cancellation
            for (i in 0 until nodes.size) {
                if (cancellation.pollStop()) return ComponentCheck.Indeterminate
                val node = nodes[i]
                if (cc.areEqual(node, ccTrue) || cc.areEqual(node, ccFalse)) continue
                val lit = lits[i]
                if (context.boolValue(lit ushr 1) == null) {
                    splitOn(lit)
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
        const val JUNCTION_GATE = 0
        const val XOR_GATE = 1
        const val ITE_GATE = 2
    }
}

private fun <K> MutableMap<K, BigFraction>.addTerm(key: K, coefficient: BigFraction) {
    val sum = (this[key] ?: BigFraction.ZERO) + coefficient
    if (sum == BigFraction.ZERO) remove(key) else this[key] = sum
}
