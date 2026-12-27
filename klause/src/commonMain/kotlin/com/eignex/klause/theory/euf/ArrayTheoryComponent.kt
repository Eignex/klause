package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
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
) : SearchComponent {
    private val selectSymbol = cc.addFunctionSymbol()
    private val storeSymbol = cc.addFunctionSymbol()

    private val arraySorts = MutableIntObjectMap<ArraySortSpec>()
    private val selects = ArrayList<SelectTerm>()
    private val stores = ArrayList<StoreTerm>()
    private val selectIntern = MutableLongIntMap()
    private val extensionalityWitnesses = MutableLongIntMap()

    /** Register [arraySort] as the sort of arrays mapping [indexSort] to [elementSort]. */
    fun registerArraySort(arraySort: Int, indexSort: Int, elementSort: Int) {
        arraySorts.put(arraySort, ArraySortSpec(indexSort, elementSort))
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
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val ccCheck = cc.check(context)
        if (ccCheck !is ComponentCheck.Feasible) return ccCheck
        checkReadOverWrite(context)?.let { return it }
        checkExtensionality(context)?.let { return it }
        return ComponentCheck.Feasible
    }

    private fun checkReadOverWrite(context: SearchContext): ComponentCheck? {
        if (stores.isEmpty() || selects.isEmpty()) return null
        val selectsByRep = MutableIntObjectMap<IntArrayList>()
        for (readIdx in 0 until selects.size) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val rep = cc.representative(selects[readIdx].array)
            val list = selectsByRep[rep] ?: IntArrayList(2).also { selectsByRep.put(rep, it) }
            list.add(readIdx)
        }
        for (store in stores) {
            selectsByRep[cc.representative(store.term)]?.let { storeReads ->
                checkStoreDownwardRow(context, store, storeReads)?.let { return it }
            }
            selectsByRep[cc.representative(store.baseArray)]?.let { baseReads ->
                checkStoreUpwardRow(context, store, baseReads)?.let { return it }
            }
        }
        return null
    }

    // Downward read-over-write: reads on the stored array propagate to store.value or store.baseArray.
    private fun checkStoreDownwardRow(
        context: SearchContext,
        store: StoreTerm,
        storeReads: IntArrayList,
    ): ComponentCheck? {
        for (k in 0 until storeReads.size) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val read = selects[storeReads[k]]
            if (read.arraySort != store.arraySort) continue
            if (cc.areEqual(store.index, read.index)) {
                if (cc.areEqual(read.term, store.value)) continue
                return emitRowSameLemma(context, store, read)
            }
            val baseRead = addSelect(store.baseArray, read.index)
            if (cc.areEqual(read.term, baseRead)) continue
            return emitRowDiffLemma(context, store.term, store.index, read, baseRead)
        }
        return null
    }

    // Upward read-over-write: reads on the base array at indices distinct from store.index propagate to the
    // stored array so extensionality witnesses on base arrays constrain equated stores.
    private fun checkStoreUpwardRow(
        context: SearchContext,
        store: StoreTerm,
        baseReads: IntArrayList,
    ): ComponentCheck? {
        for (k in 0 until baseReads.size) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val read = selects[baseReads[k]]
            if (read.arraySort != store.arraySort) continue
            if (cc.areEqual(store.index, read.index)) continue
            val storeRead = addSelect(store.term, read.index)
            if (cc.areEqual(read.term, storeRead)) continue
            return emitRowDiffLemma(context, store.baseArray, store.index, read, storeRead)
        }
        return null
    }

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
        if (cc.areDisequal(storeIndex, read.index)) {
            val proof = cc.explainDisequality(storeIndex, read.index) ?: return ComponentCheck.Indeterminate
            for (lit in proof) lits.add(lit)
        } else {
            val eqIdx = equalityLiteralProvider(context, storeIndex, read.index)
                ?: return ComponentCheck.Indeterminate
            lits.add(eqIdx)
        }
        val eqRead = equalityLiteralProvider(context, read.term, otherRead)
            ?: return ComponentCheck.Indeterminate
        lits.add(eqRead)
        return injectLemma(context, lits.toIntArray())
    }

    private fun checkExtensionality(context: SearchContext): ComponentCheck? {
        // Group distinct equivalence classes per registered array sort using the smallest term id per class.
        val classesBySort = MutableIntObjectMap<IntArrayList>()
        val seenReps = MutableIntIntMap()
        val sortIds = IntArrayList()
        for (term in 0 until cc.termCount) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val sort = cc.sortOf(term)
            if (arraySorts[sort] == null) continue
            val rep = cc.representative(term)
            if (seenReps.getOrDefault(rep, -1) >= 0) continue
            seenReps.put(rep, term)
            var list = classesBySort[sort]
            if (list == null) {
                list = IntArrayList()
                classesBySort.put(sort, list)
                sortIds.add(sort)
            }
            list.add(term)
        }
        val readsByArrayRep = buildReadsByArrayRep(context) ?: return ComponentCheck.Indeterminate
        for (sIdx in 0 until sortIds.size) {
            val sortId = sortIds[sIdx]
            val spec = arraySorts[sortId] ?: continue
            val reps = classesBySort[sortId] ?: continue
            for (i in 0 until reps.size) {
                val a = reps[i]
                val readsA = readsByArrayRep[cc.representative(a)]
                for (j in i + 1 until reps.size) {
                    context.executionControls.cancellation.charge(1L)
                    if (context.cancelled()) return ComponentCheck.Indeterminate
                    val b = reps[j]
                    if (cc.areEqual(a, b)) continue
                    val readsB = readsByArrayRep[cc.representative(b)]
                    if (readsA != null && readsB != null) {
                        when (hasSeparatingSelect(context, readsA, readsB)) {
                            1 -> continue
                            -1 -> return ComponentCheck.Indeterminate
                        }
                    }
                    val pairKey = CongruenceClosure.unorderedPair(a, b)
                    var witness = extensionalityWitnesses.getOrDefault(pairKey, -1)
                    if (witness < 0) {
                        witness = cc.addConstant(sort = spec.indexSort)
                        extensionalityWitnesses.put(pairKey, witness)
                        onNewTerm?.invoke(witness, spec.indexSort)
                    }
                    val readA = addSelect(a, witness)
                    val readB = addSelect(b, witness)
                    if (cc.areDisequal(readA, readB)) continue
                    val eqReads = equalityLiteralProvider(context, readA, readB)
                        ?: return ComponentCheck.Indeterminate
                    if (cc.areDisequal(a, b)) {
                        val diseqProof = cc.explainDisequality(a, b) ?: return ComponentCheck.Indeterminate
                        return injectLemma(context, diseqProof + (eqReads xor 1))
                    }
                    val eqArrays = equalityLiteralProvider(context, a, b) ?: return ComponentCheck.Indeterminate
                    return injectLemma(context, intArrayOf(eqArrays, eqReads xor 1))
                }
            }
        }
        return null
    }

    private fun buildReadsByArrayRep(context: SearchContext): MutableIntObjectMap<ArrayReads>? {
        val readsByArrayRep = MutableIntObjectMap<ArrayReads>()
        for (i in 0 until selects.size) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return null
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
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return -1
            val idxRep = small.indices[k]
            val termLarge = large.indexToTerm.getOrDefault(idxRep, -1)
            if (termLarge >= 0) {
                val termSmall = small.indexToTerm.getOrDefault(idxRep, -1)
                if (cc.areDisequal(termSmall, termLarge)) return 1
            }
        }
        return 0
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
