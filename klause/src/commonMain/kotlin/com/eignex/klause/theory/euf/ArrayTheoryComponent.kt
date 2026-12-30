package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.NonAssertingComponent
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap

/**
 * Live extensional array theory [SearchComponent] layered over [CongruenceClosureComponent].
 *
 * Enforces McCarthy read-over-write axioms and extensionality lazily through permanent dynamic
 * lemmas on [SearchContext.addLemma], without eager upfront array expansion or Ackermannization.
 *
 * @param cc Backing congruence-closure component owning array, index, and element terms.
 * @param equalityLiteralProvider Supplies canonical equality literals (for example from
 *   [EqualitySharingComponent.equalityLiteral] when indexes or elements are shared with arithmetic).
 * @param onNewTerm Optional callback notified whenever lazy read-over-write or extensionality
 *   creates a fresh index witness or `select` term of a given sort.
 */
class ArrayTheoryComponent(
    private val cc: CongruenceClosureComponent,
    private val equalityLiteralProvider: (SearchContext, Int, Int) -> Int? = { ctx, a, b ->
        cc.equalityLiteral(ctx, a, b)
    },
    private val onNewTerm: ((term: Int, sort: Int) -> Unit)? = null,
) : SearchComponent, NonAssertingComponent {
    private val selectSymbol = cc.addFunctionSymbol()
    private val storeSymbol = cc.addFunctionSymbol()

    private val arraySorts = MutableIntObjectMap<ArraySortSpec>()
    private val selects = ArrayList<SelectTerm>()
    private val stores = ArrayList<StoreTerm>()
    private val selectIntern = MutableLongIntMap()
    private val extensionalityWitnesses = MutableLongIntMap()

    // Active disequalities on registered array sorts, retracted in lockstep with cc.
    private val activeDiseqLhs = IntArrayList()
    private val activeDiseqRhs = IntArrayList()
    private val activeDiseqSort = IntArrayList()
    private val activeDiseqLevel = IntArrayList()

    // Distinct-constant groups that contain at least one term of a registered array sort.
    private val distinctArrayGroupSet = IntHashSet()
    private val distinctArrayGroupIds = IntArrayList()

    // Array terms shared outside pure read/write target positions (uninterpreted functions,
    // datatype constructors, or array-valued indices of select/store).
    private val sharedArgTermSet = IntHashSet()
    private val sharedArrayTermsBySort = MutableIntObjectMap<IntArrayList>()
    private val sharedArraySortIds = IntArrayList()

    // Shared-position arguments discovered while scanning applications before their sort is registered.
    private val pendingSharedArgsBySort = MutableIntObjectMap<IntArrayList>()
    private var indexedAppNodes = 0

    private var ccListenersAttached = false

    private fun ensureCcListenersAttached() {
        if (ccListenersAttached) return
        ccListenersAttached = true
        cc.addDisequalityListener(::onDisequality)
        cc.addRetractListener(::onCcRetract)
        cc.addDistinctConstantListener(::onDistinctConstant)
        cc.addApplicationListener(::onApplication)
    }

    /** Register [arraySort] as the sort of arrays mapping [indexSort] to [elementSort]. */
    fun registerArraySort(arraySort: Int, indexSort: Int, elementSort: Int) {
        ensureCcListenersAttached()
        val isNew = arraySorts[arraySort] == null
        arraySorts.put(arraySort, ArraySortSpec(indexSort, elementSort))
        if (isNew) syncExistingSortState(arraySort)
    }

    internal fun isArraySort(sortId: Int): Boolean = arraySorts[sortId] != null

    internal fun elementSortOf(arraySort: Int): Int = arraySorts[arraySort]?.elementSort ?: -1

    internal val selectCount: Int get() = selects.size

    internal fun selectTerm(index: Int): Int = selects[index].term

    internal fun selectArray(index: Int): Int = selects[index].array

    /** Snapshot all recorded `select(array, index) = term` nodes, including lazily introduced reads. */
    internal fun selectsSnapshot(): List<Triple<Int, Int, Int>> =
        List(selects.size) { Triple(selects[it].term, selects[it].array, selects[it].index) }

    /** Intern `select(array, index)` in [cc] and register it for lazy read-over-write reasoning. */
    fun addSelect(array: Int, index: Int): Int {
        val sort = arraySorts[cc.sortOf(array)]
            ?: error("term $array has unregistered array sort ${cc.sortOf(array)}")
        val key = CongruenceClosure.packPair(array, index)
        val existing = selectIntern.getOrDefault(key, -1)
        if (existing >= 0) return existing
        val before = cc.termCount
        val term = cc.addApplication(selectSymbol, intArrayOf(array, index), sort = sort.elementSort)
        selectIntern.put(key, term)
        selects.add(SelectTerm(term, array, index, cc.sortOf(array)))
        if (term >= before) onNewTerm?.invoke(term, sort.elementSort)
        return term
    }

    /**
     * Intern `store(array, index, value)` in [cc], register it for lazy read-over-write reasoning,
     * and record the McCarthy read-over-write-same equation `select(store(a, i, v), i) = v`.
     */
    fun addStore(array: Int, index: Int, value: Int): Int {
        val arraySort = cc.sortOf(array)
        require(arraySorts[arraySort] != null) { "term $array has unregistered array sort $arraySort" }
        val before = cc.termCount
        val term = cc.addApplication(storeSymbol, intArrayOf(array, index, value), sort = arraySort)
        if (term >= before) {
            stores.add(StoreTerm(term, array, index, value, arraySort))
            onNewTerm?.invoke(term, arraySort)
            val selfRead = addSelect(term, index)
            cc.addUnconditionalEquality(selfRead, value)
        }
        return term
    }

    override fun check(context: SearchContext): ComponentCheck {
        if (arraySorts.size == 0 ||
            (stores.isEmpty() && activeDiseqLhs.size == 0 &&
                distinctArrayGroupIds.size == 0 && sharedArraySortIds.size == 0)
        ) {
            return ComponentCheck.Feasible
        }
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val ccCheck = cc.check(context)
        if (ccCheck !is ComponentCheck.Feasible) return ccCheck
        checkReadOverWrite(context)?.let { return it }
        checkExtensionality(context)?.let { return it }
        return ComponentCheck.Feasible
    }

    // Publishes every read-over-write instance the current classes violate. Lemmas add terms and assign literals, but
    // classes only change when congruence closure propagates, so the whole pass judges one arrangement.
    private fun checkReadOverWrite(context: SearchContext): ComponentCheck? {
        if (stores.isEmpty() || selects.isEmpty()) return null
        val pass = ReadOverWritePass()
        for (i in stores.indices) {
            if (context.cancelledAfterStep()) return ComponentCheck.Indeterminate
            pass.addStoreEnd(cc.representative(stores[i].term), 2 * i)
            pass.addStoreEnd(cc.representative(stores[i].baseArray), 2 * i + 1)
        }
        for (readIdx in 0 until selects.size) {
            if (context.cancelledAfterStep()) return ComponentCheck.Indeterminate
            val read = selects[readIdx]
            val place = placeOf(read.array, read.index)
            val first = pass.readAt.getOrDefault(place, -1)
            if (first < 0) {
                pass.readAt.put(place, readIdx)
            } else if (cc.areEqual(selects[first].term, read.term)) {
                continue
            }
            pass.reads.add(readIdx)
        }
        return publishAll({ pass.reads.size }) { next ->
            val read = selects[pass.reads[next]]
            pass.storeEnds[cc.representative(read.array)]?.let { ends ->
                publishAll({ ends.size }) { k ->
                    if (context.cancelledAfterStep()) return ComponentCheck.Indeterminate
                    checkReadOverStore(context, pass, read, storeIdx = ends[k] shr 1, onResult = ends[k] and 1 == 0)
                }
            }
        }
    }

    // A read on the stored array takes the stored value or the read of the base array. A read on the base array also
    // moves up to the stored array, so that extensionality witnesses on base arrays constrain equated stores.
    private fun checkReadOverStore(
        context: SearchContext,
        pass: ReadOverWritePass,
        read: SelectTerm,
        storeIdx: Int,
        onResult: Boolean,
    ): ComponentCheck? {
        val store = stores[storeIdx]
        if (read.arraySort != store.arraySort) return null
        if (cc.areEqual(store.index, read.index)) {
            if (!onResult || cc.areEqual(read.term, store.value)) return null
            return emitRowSameLemma(context, store, read)
        }
        val here = if (onResult) store.term else store.baseArray
        val there = if (onResult) store.baseArray else store.term
        val place = placeOf(there, read.index)
        val known = pass.readAt.getOrDefault(place, -1)
        if (known >= 0 && cc.areEqual(read.term, selects[known].term)) return null
        // The reads at both ends of a store ask for the same instance.
        if (!pass.instances.add(CongruenceClosure.packPair(storeIdx, cc.representative(read.index)))) return null
        if (known < 0) pass.readAt.put(place, selects.size)
        val otherRead = addSelect(there, read.index)
        if (cc.areEqual(read.term, otherRead)) return null
        return emitRowDiffLemma(context, here, store.index, read, otherRead)
    }

    // Reads whose arrays and whose indexes are equal are congruent, so they share a place.
    private fun placeOf(array: Int, index: Int): Long =
        CongruenceClosure.packPair(cc.representative(array), cc.representative(index))

    private fun emitRowSameLemma(context: SearchContext, store: StoreTerm, read: SelectTerm): ComponentCheck {
        val lits = IntHashSet()
        if (!cc.addEqualityProof(lits, store.term, read.array)) return ComponentCheck.Indeterminate
        if (!cc.addEqualityProof(lits, store.index, read.index)) return ComponentCheck.Indeterminate
        val eqVal = equalityLiteralProvider(context, read.term, store.value)
            ?: return ComponentCheck.Indeterminate
        lits.add(eqVal)
        return injectLemma(context, lits.toIntArray())
    }

    private fun emitRowDiffLemma(
        context: SearchContext,
        arrayTerm: Int,
        storeIndex: Int,
        read: SelectTerm,
        otherRead: Int,
    ): ComponentCheck {
        val lits = IntHashSet()
        if (!cc.addEqualityProof(lits, arrayTerm, read.array)) return ComponentCheck.Indeterminate
        when (cc.areDisequalOrNull(storeIndex, read.index)) {
            true -> {
                val proof = cc.explainDisequality(storeIndex, read.index) ?: return ComponentCheck.Indeterminate
                for (lit in proof) lits.add(lit)
            }
            null -> return ComponentCheck.Indeterminate
            false -> {
                val eqIdx = equalityLiteralProvider(context, storeIndex, read.index)
                    ?: return ComponentCheck.Indeterminate
                lits.add(eqIdx)
            }
        }
        val eqRead = equalityLiteralProvider(context, read.term, otherRead)
            ?: return ComponentCheck.Indeterminate
        lits.add(eqRead)
        return injectLemma(context, lits.toIntArray())
    }

    private fun checkExtensionality(context: SearchContext): ComponentCheck? {
        if (activeDiseqLhs.size == 0 && distinctArrayGroupIds.size == 0 && sharedArraySortIds.size == 0) return null
        val state = ExtensionalityCheckState()
        publishAll({ activeDiseqLhs.size }) { i ->
            if (context.cancelledAfterStep()) return ComponentCheck.Indeterminate
            checkExtensionalityPair(context, state, activeDiseqLhs[i], activeDiseqRhs[i], activeDiseqSort[i])
        }?.let { return it }
        // The pairs below grow with the square of the arrays, and one read or one merge can settle many of them.
        for (gIdx in 0 until distinctArrayGroupIds.size) {
            if (context.cancelledAfterStep()) return ComponentCheck.Indeterminate
            checkDistinctArrayGroup(context, state, distinctArrayGroupIds[gIdx])?.let { return it }
        }
        for (sIdx in 0 until sharedArraySortIds.size) {
            checkSharedArraySort(context, state, sharedArraySortIds[sIdx])?.let { return it }
        }
        return null
    }

    private fun checkExtensionalityPair(
        context: SearchContext,
        state: ExtensionalityCheckState,
        a: Int,
        b: Int,
        sortId: Int,
    ): ComponentCheck? {
        val repA = cc.representative(a)
        val repB = cc.representative(b)
        if (repA == repB) return null
        val checked = state.checkedRepPairs ?: LongHashSet(8).also { state.checkedRepPairs = it }
        if (!checked.add(CongruenceClosure.unorderedPair(repA, repB))) return null
        val reads = state.readsByArrayRep
            ?: buildReadsByArrayRep(context)?.also { state.readsByArrayRep = it }
            ?: return ComponentCheck.Indeterminate
        val readsA = reads[repA]
        val readsB = reads[repB]
        if (readsA != null && readsB != null) {
            when (hasSeparatingSelect(context, readsA, readsB)) {
                1 -> return null
                -1 -> return ComponentCheck.Indeterminate
            }
        }
        val spec = arraySorts[sortId] ?: return null
        val pairKey = CongruenceClosure.unorderedPair(a, b)
        var witness = extensionalityWitnesses.getOrDefault(pairKey, -1)
        if (witness < 0) {
            witness = cc.addConstant(sort = spec.indexSort)
            extensionalityWitnesses.put(pairKey, witness)
            onNewTerm?.invoke(witness, spec.indexSort)
        }
        val readA = addSelect(a, witness)
        val readB = addSelect(b, witness)
        when (cc.areDisequalOrNull(readA, readB)) {
            true -> return null
            null -> return ComponentCheck.Indeterminate
            false -> Unit
        }
        val eqReads = equalityLiteralProvider(context, readA, readB)
            ?: return ComponentCheck.Indeterminate
        when (cc.areDisequalOrNull(a, b)) {
            true -> {
                val diseqProof = cc.explainDisequality(a, b) ?: return ComponentCheck.Indeterminate
                return injectLemma(context, diseqProof + (eqReads xor 1))
            }
            null -> return ComponentCheck.Indeterminate
            false -> Unit
        }
        val eqArrays = equalityLiteralProvider(context, a, b) ?: return ComponentCheck.Indeterminate
        return injectLemma(context, intArrayOf(eqArrays, eqReads xor 1))
    }

    private fun checkDistinctArrayGroup(
        context: SearchContext,
        state: ExtensionalityCheckState,
        group: Int,
    ): ComponentCheck? {
        val bySort = MutableIntObjectMap<IntArrayList>()
        val sortIds = IntArrayList()
        cc.forEachDistinctGroupTerm(group) { term ->
            val sort = cc.sortOf(term)
            if (arraySorts[sort] == null) return@forEachDistinctGroupTerm
            var list = bySort[sort]
            if (list == null) {
                list = IntArrayList(2)
                bySort.put(sort, list)
                sortIds.add(sort)
            }
            list.add(term)
        }
        val orderedSorts = sortIds.toIntArray().also { if (it.size > 1) it.sort() }
        for (sortId in orderedSorts) {
            val terms = bySort[sortId] ?: continue
            if (terms.size < 2) continue
            val sorted = terms.toIntArray()
            sorted.sort()
            for (i in sorted.indices) {
                val a = sorted[i]
                for (j in i + 1 until sorted.size) {
                    if (context.cancelledAfterStep()) return ComponentCheck.Indeterminate
                    checkExtensionalityPair(context, state, a, sorted[j], sortId)?.let { return it }
                }
            }
        }
        return null
    }

    private fun checkSharedArraySort(
        context: SearchContext,
        state: ExtensionalityCheckState,
        sortId: Int,
    ): ComponentCheck? {
        val terms = sharedArrayTermsBySort[sortId] ?: return null
        if (terms.size < 2) return null
        val reps = IntArrayList()
        val seenReps = MutableIntIntMap()
        for (k in 0 until terms.size) {
            if (context.cancelledAfterStep()) return ComponentCheck.Indeterminate
            val term = terms[k]
            val rep = cc.representative(term)
            if (seenReps.getOrDefault(rep, -1) >= 0) continue
            seenReps.put(rep, term)
            reps.add(term)
        }
        for (i in 0 until reps.size) {
            val a = reps[i]
            for (j in i + 1 until reps.size) {
                if (context.cancelledAfterStep()) return ComponentCheck.Indeterminate
                checkExtensionalityPair(context, state, a, reps[j], sortId)?.let { return it }
            }
        }
        return null
    }

    private fun syncExistingSortState(arraySort: Int) {
        cc.forEachActiveDisequality { lhs, rhs, level ->
            if (cc.sortOf(lhs) == arraySort && cc.sortOf(rhs) == arraySort) {
                recordArrayDisequality(lhs, rhs, arraySort, level)
            }
        }
        cc.forEachDistinctGroup { group, term ->
            if (cc.sortOf(term) == arraySort && distinctArrayGroupSet.add(group)) {
                distinctArrayGroupIds.add(group)
            }
        }
        syncExistingApplications(arraySort)
    }

    private fun syncExistingApplications(arraySort: Int) {
        pendingSharedArgsBySort[arraySort]?.let { pending ->
            pendingSharedArgsBySort.remove(arraySort)
            if (pending.size > 0) {
                sharedArrayTermsBySort.put(arraySort, pending)
                sharedArraySortIds.add(arraySort)
            }
        }
        val currentCount = cc.termCount
        if (indexedAppNodes >= currentCount) return
        val start = indexedAppNodes
        indexedAppNodes = currentCount
        cc.forEachApplicationArg(fromNode = start) { symbol, argIndex, arg ->
            if (isSharedArgPosition(symbol, argIndex)) recordSharedArg(arg)
        }
    }

    private fun onDisequality(lhs: Int, rhs: Int, level: Int) {
        val sortId = cc.sortOf(lhs)
        if (sortId != cc.sortOf(rhs) || arraySorts[sortId] == null) return
        recordArrayDisequality(lhs, rhs, sortId, level)
    }

    private fun recordArrayDisequality(lhs: Int, rhs: Int, sortId: Int, level: Int) {
        activeDiseqLhs.add(lhs)
        activeDiseqRhs.add(rhs)
        activeDiseqSort.add(sortId)
        activeDiseqLevel.add(level)
    }

    private fun onCcRetract(decisionLevel: Int) {
        var newSize = activeDiseqLevel.size
        while (newSize > 0 && activeDiseqLevel[newSize - 1] > decisionLevel) {
            newSize--
        }
        if (newSize < activeDiseqLevel.size) {
            activeDiseqLhs.truncateTo(newSize)
            activeDiseqRhs.truncateTo(newSize)
            activeDiseqSort.truncateTo(newSize)
            activeDiseqLevel.truncateTo(newSize)
        }
    }

    private fun onDistinctConstant(term: Int, group: Int) {
        if (arraySorts[cc.sortOf(term)] != null && distinctArrayGroupSet.add(group)) {
            distinctArrayGroupIds.add(group)
        }
    }

    private fun onApplication(symbol: Int, args: IntArray) {
        if (symbol == selectSymbol || symbol == storeSymbol) {
            if (args.size > 1) markSharedIfArray(args[1])
            return
        }
        for (arg in args) {
            markSharedIfArray(arg)
        }
    }

    private fun isSharedArgPosition(symbol: Int, argIndex: Int): Boolean = when (symbol) {
        selectSymbol, storeSymbol -> argIndex == 1
        else -> true
    }

    private fun markSharedIfArray(term: Int) {
        val sortId = cc.sortOf(term)
        if (arraySorts[sortId] != null && sharedArgTermSet.add(term)) {
            appendSharedArrayTerm(term, sortId)
        }
    }

    private fun recordSharedArg(term: Int) {
        if (!sharedArgTermSet.add(term)) return
        val sortId = cc.sortOf(term)
        if (arraySorts[sortId] != null) {
            appendSharedArrayTerm(term, sortId)
        } else {
            val list = pendingSharedArgsBySort[sortId]
                ?: IntArrayList(4).also { pendingSharedArgsBySort.put(sortId, it) }
            list.add(term)
        }
    }

    private fun appendSharedArrayTerm(term: Int, sortId: Int) {
        val list = sharedArrayTermsBySort[sortId] ?: IntArrayList(4).also {
            sharedArrayTermsBySort.put(sortId, it)
            sharedArraySortIds.add(sortId)
        }
        list.add(term)
    }

    private fun buildReadsByArrayRep(context: SearchContext): MutableIntObjectMap<ArrayReads>? {
        val readsByArrayRep = MutableIntObjectMap<ArrayReads>()
        for (i in 0 until selects.size) {
            if (context.cancelledAfterStep()) return null
            val sel = selects[i]
            val arrRep = cc.representative(sel.array)
            val idxRep = cc.representative(sel.index)
            val reads = readsByArrayRep[arrRep] ?: ArrayReads().also { readsByArrayRep.put(arrRep, it) }
            if (reads.indexToTerm.getOrDefault(idxRep, -1) < 0) {
                reads.indexToTerm.put(idxRep, sel.term)
                reads.indices.add(idxRep)
            }
        }
        return readsByArrayRep
    }

    private fun hasSeparatingSelect(
        context: SearchContext,
        readsA: ArrayReads,
        readsB: ArrayReads,
    ): Int {
        val small: ArrayReads
        val large: ArrayReads
        if (readsA.indices.size <= readsB.indices.size) {
            small = readsA
            large = readsB
        } else {
            small = readsB
            large = readsA
        }
        for (k in 0 until small.indices.size) {
            if (context.cancelledAfterStep()) return -1
            val idxRep = small.indices[k]
            val termLarge = large.indexToTerm.getOrDefault(idxRep, -1)
            if (termLarge >= 0) {
                val termSmall = small.indexToTerm.getOrDefault(idxRep, -1)
                when (cc.areDisequalOrNull(termSmall, termLarge)) {
                    true -> return 1
                    null -> return -1
                    false -> Unit
                }
            }
        }
        return 0
    }

    private class ReadOverWritePass {
        // The stores whose stored array (`2 * store`) or base array (`2 * store + 1`) is in a class.
        val storeEnds = MutableIntObjectMap<IntArrayList>()

        // The first read of each place.
        val readAt = MutableLongIntMap()
        val reads = IntArrayList()
        val instances = LongHashSet()

        fun addStoreEnd(arrayRep: Int, end: Int) {
            val ends = storeEnds[arrayRep] ?: IntArrayList(2).also { storeEnds.put(arrayRep, it) }
            ends.add(end)
        }
    }

    private class ExtensionalityCheckState {
        var readsByArrayRep: MutableIntObjectMap<ArrayReads>? = null
        var checkedRepPairs: LongHashSet? = null
    }

    private class ArrayReads {
        val indexToTerm = MutableIntIntMap()
        val indices = IntArrayList()
    }

    private data class ArraySortSpec(val indexSort: Int, val elementSort: Int)
    private data class SelectTerm(val term: Int, val array: Int, val index: Int, val arraySort: Int)
    private data class StoreTerm(
        val term: Int,
        val baseArray: Int,
        val index: Int,
        val value: Int,
        val arraySort: Int,
    )
}
