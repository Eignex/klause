package com.eignex.klause.theory.smt

import com.eignex.klause.lowering.IntBitSlice
import com.eignex.klause.theory.euf.CongruenceModel
import com.eignex.klause.theory.euf.DatatypeModelSnapshot
import com.eignex.klause.util.IdentityKey
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus

// The terms a model covers. A sort, a term and a congruence node are each known by their index.
internal class SmtModelTerms(
    val sorts: List<SmtTermSort>,
    // By sort. The declaration order decides which well-founded value a sort gets.
    val datatypes: Map<Int, SmtDatatypeDeclaration>,
    // By term, with -1 or null where the term has none.
    val termLiterals: IntArray,
    val termNodes: IntArray,
    val termBits: Array<IntBitSlice?>,
    // By node: the literal of a Boolean, the column of a number, and -1 for any other node.
    val nodeSources: IntArray,
    val nodeBits: Array<IntArray?>,
    val trueNode: Int,
    val falseNode: Int,
    val functionApps: Map<Int, List<Pair<List<SmtTerm>, SmtTerm>>>,
    val arraySelects: List<SmtArraySelectEntry>,
    val arrayStores: List<SmtArrayStoreEntry>,
    val datatypeSelectors: List<SmtDatatypeSelectorEntry>,
    // By node: the element of an array at every index without a select, where any other has the default of its sort.
    val arrayDefaults: Map<Int, SmtTerm> = emptyMap(),
    // By representative node, for the datatypes that a recording session left without a ground value.
    val datatypeClasses: Map<Int, SmtDatatypeValue> = emptyMap(),
)

// A satisfying assignment of the terms. The Booleans hold the words, and the last two read an integer and a real term.
internal class SmtModelAssignment(
    val booleans: BooleanArray,
    val integers: Array<BigInt>,
    val reals: Array<BigFraction>,
    val classes: CongruenceModel,
    val constructors: DatatypeModelSnapshot,
    val integerValue: (termId: Int) -> BigFraction?,
    val realValue: (termId: Int) -> SmtModelReal?,
)

// Completes an assignment to a model: gives every datatype class a ground value and names equal arrays alike.
internal class SmtModelSynthesis(
    private val terms: SmtModelTerms,
    private val assignment: SmtModelAssignment,
) {
    private val classes = assignment.classes
    private val datatypeIds = HashMap<SmtTermSort, Int>(terms.datatypes.size * 2).also { ids ->
        for ((sortId, declaration) in terms.datatypes) ids[declaration.sort] = sortId
    }

    fun model(): SmtTermModel {
        val datatypeValues = synthesizeDatatypeValues()
        val arrayCanonicalReps = synthesizeArrayCanonicalReps(datatypeValues)
        return SmtTermModel(
            boolValues = assignment.booleans,
            termBoolLiteral = terms.termLiterals,
            termCcNode = terms.termNodes,
            termInteger = assignment.integerValue,
            termReal = assignment.realValue,
            congruence = classes,
            functionApps = terms.functionApps,
            arraySelects = terms.arraySelects,
            arrayStores = terms.arrayStores,
            datatypeSelectors = terms.datatypeSelectors,
            datatypeRepValues = canonicalizeDatatypeArrayFields(datatypeValues, arrayCanonicalReps),
            termBitLiterals = terms.termBits,
            arrayCanonicalReps = arrayCanonicalReps,
            arrayDefaults = terms.arrayDefaults,
            datatypeClasses = terms.datatypeClasses,
        )
    }

    private fun synthesizeArrayCanonicalReps(datatypeRepValues: Map<Int, SmtTermValue.Datatype>): IntArray {
        val repsBySortId = MutableIntObjectMap<IntArrayList>()
        val seenReps = IntHashSet()
        val sortIdsList = IntArrayList()
        for (node in 0 until classes.termCount) {
            val sortId = classes.sortOf(node)
            if (terms.sorts.getOrNull(sortId) !is SmtTermSort.Array) continue
            val rep = classes.representative(node)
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
        for (sel in terms.arraySelects) {
            val ccNode = terms.termNodes[sel.array.id]
            if (ccNode !in 0 until classes.termCount) continue
            val rep = classes.representative(ccNode)
            val list = selectsByRep[rep] ?: ArrayList<SmtArraySelectEntry>(2).also { selectsByRep.put(rep, it) }
            list.add(sel)
        }
        val storeByResultRep = MutableIntObjectMap<SmtArrayStoreEntry>()
        for (st in terms.arrayStores) {
            val resNode = terms.termNodes[st.result.id]
            val baseNode = terms.termNodes[st.base.id]
            if (resNode !in 0 until classes.termCount || baseNode !in 0 until classes.termCount) continue
            val rep = classes.representative(resNode)
            val baseRep = classes.representative(baseNode)
            if (rep != baseRep && storeByResultRep[rep] == null) {
                storeByResultRep.put(rep, st)
            }
        }

        val orderedSortIds = ArrayList<Int>(sortIdsList.size).apply {
            for (i in 0 until sortIdsList.size) add(sortIdsList[i])
            sortWith(compareBy({ arraySortDepth(terms.sorts[it]) }, { it }))
        }

        val concreteByRep = HashMap<Int, CanonicalArrayValue>(seenReps.size * 2)
        val canonicalReps = IntArray(classes.termCount) { it }
        val baseDatatypeValues = BaseDatatypeValues().values
        val zero = SmtModelReal.Rational(BigFraction.ZERO)

        fun defaultElementKey(sort: SmtTermSort): Any = when (sort) {
            SmtTermSort.Bool -> false
            SmtTermSort.Int -> BIG_ZERO
            SmtTermSort.Real -> zero
            is SmtTermSort.BitVector -> "0".repeat(sort.width)
            is SmtTermSort.Uninterpreted -> -1
            is SmtTermSort.Array -> CanonicalArrayValue(sort, emptyMap())
            is SmtTermSort.Datatype -> datatypeIds[sort]?.let { baseDatatypeValues[it] } ?: Unit
        }

        fun termValueKey(term: SmtTerm): Any = when (val sort = term.sort) {
            SmtTermSort.Bool -> assignment.booleans.truth(terms.termLiterals[term.id])
            SmtTermSort.Int -> assignment.integerValue(term.id)?.num ?: BIG_ZERO
            SmtTermSort.Real -> assignment.realValue(term.id) ?: zero
            is SmtTermSort.BitVector -> assignment.booleans.bitString(requireNotNull(terms.termBits[term.id]))
            is SmtTermSort.Uninterpreted -> {
                val node = terms.termNodes[term.id]
                if (node in 0 until classes.termCount) classes.representative(node) else -1
            }

            is SmtTermSort.Datatype -> {
                val node = terms.termNodes[term.id]
                val rep = if (node in 0 until classes.termCount) classes.representative(node) else -1
                datatypeRepValues[rep] ?: rep
            }

            is SmtTermSort.Array -> {
                val node = terms.termNodes[term.id]
                val rep = if (node in 0 until classes.termCount) classes.representative(node) else -1
                concreteByRep[rep] ?: CanonicalArrayValue(sort, emptyMap())
            }
        }

        val building = IntHashSet()
        fun buildArrayValue(sort: SmtTermSort.Array, rep: Int): CanonicalArrayValue {
            concreteByRep[rep]?.let { return it }
            if (!building.add(rep)) return CanonicalArrayValue(sort, emptyMap())
            val result = try {
                val sortDefault = defaultElementKey(sort.element)
                val defaultElem = terms.arrayDefaults[rep]?.let(::termValueKey) ?: sortDefault
                val store = storeByResultRep[rep]
                val entryMap = LinkedHashMap<Any, Any>()
                if (store != null) {
                    val baseRep = classes.representative(terms.termNodes[store.base.id])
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
                CanonicalArrayValue(sort, entryMap, defaultElem.takeIf { it != sortDefault })
            } finally {
                building.remove(rep)
            }
            concreteByRep[rep] = result
            return result
        }

        for (sortId in orderedSortIds) {
            val sort = terms.sorts[sortId] as SmtTermSort.Array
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

    // The smallest well-founded value of every declared datatype sort and the depth of its tree.
    private inner class BaseDatatypeValues {
        val values = HashMap<Int, SmtTermValue.Datatype>(terms.datatypes.size * 2)
        private val depths = MutableIntIntMap()
        var maxDepth = 0
            private set

        init {
            var progress = true
            while (progress) {
                progress = false
                for ((sortId, decl) in terms.datatypes) {
                    if (sortId !in values && decl.constructors.any { build(sortId, decl.sort, it) }) progress = true
                }
            }
        }

        private fun build(sortId: Int, sort: SmtTermSort.Datatype, ctor: SmtDatatypeConstructor): Boolean {
            val args = ctor.fields.map { field(it.sort) ?: return false }
            val depth = ctor.fields.maxOfOrNull { fieldDepth(it.sort) + 1 } ?: 0
            values[sortId] = SmtTermValue.Datatype(sort, ctor.name, args)
            depths.put(sortId, depth)
            if (depth > maxDepth) maxDepth = depth
            return true
        }

        fun depthOf(sortId: Int): Int = depths.getOrDefault(sortId, 0)

        fun field(sort: SmtTermSort): SmtTermValue? = when (sort) {
            SmtTermSort.Bool -> SmtTermValue.Bool(false)
            SmtTermSort.Int -> SmtTermValue.Int(BIG_ZERO)
            SmtTermSort.Real -> SmtTermValue.Real(BigFraction.ZERO)
            is SmtTermSort.BitVector -> SmtTermValue.BitVector("0".repeat(sort.width))
            is SmtTermSort.Uninterpreted -> SmtTermValue.Uninterpreted(sort, -1)
            is SmtTermSort.Array -> SmtTermValue.Array(sort, -1)
            is SmtTermSort.Datatype -> datatypeIds[sort]?.let { values[it] }
        }

        fun fieldDepth(sort: SmtTermSort): Int = when (sort) {
            is SmtTermSort.Datatype -> datatypeIds[sort]?.let(::depthOf) ?: 0
            else -> -1
        }
    }

    private fun canonicalizeDatatypeArrayFields(
        datatypeRepValues: Map<Int, SmtTermValue.Datatype>,
        arrayCanonicalReps: IntArray,
    ): Map<Int, SmtTermValue.Datatype> {
        if (datatypeRepValues.isEmpty() || arrayCanonicalReps.isEmpty()) return datatypeRepValues
        val memo = HashMap<IdentityKey, SmtTermValue>()
        val stack = ArrayList<SmtTermValue.Datatype>()
        val indices = ArrayList<Int>()
        fun rewrite(root: SmtTermValue.Datatype): SmtTermValue.Datatype {
            memo[IdentityKey(root)]?.let { return it as SmtTermValue.Datatype }
            stack.add(root)
            indices.add(0)
            while (stack.isNotEmpty()) {
                val top = stack.lastIndex
                val node = stack[top]
                val nodeKey = IdentityKey(node)
                if (nodeKey in memo) {
                    stack.removeAt(top)
                    indices.removeAt(top)
                    continue
                }
                val idx = indices[top]
                if (idx < node.arguments.size) {
                    indices[top] = idx + 1
                    val arg = node.arguments[idx]
                    if (arg is SmtTermValue.Datatype && IdentityKey(arg) !in memo) {
                        stack.add(arg)
                        indices.add(0)
                    }
                } else {
                    stack.removeAt(top)
                    indices.removeAt(top)
                    var changed = false
                    val rewritten = ArrayList<SmtTermValue>(node.arguments.size)
                    for (arg in node.arguments) {
                        val next = when (arg) {
                            is SmtTermValue.Array -> {
                                val rep = arg.representative
                                val canonical = if (rep in arrayCanonicalReps.indices) arrayCanonicalReps[rep] else rep
                                if (canonical == rep) arg else SmtTermValue.Array(arg.sort, canonical)
                            }
                            is SmtTermValue.Datatype -> memo.getValue(IdentityKey(arg))
                            else -> arg
                        }
                        if (next !== arg) changed = true
                        rewritten.add(next)
                    }
                    memo[nodeKey] = if (changed) {
                        SmtTermValue.Datatype(node.sort, node.constructor, rewritten)
                    } else {
                        node
                    }
                }
            }
            return memo.getValue(IdentityKey(root)) as SmtTermValue.Datatype
        }
        val out = HashMap<Int, SmtTermValue.Datatype>(datatypeRepValues.size * 2)
        for ((rep, dtVal) in datatypeRepValues) {
            out[rep] = rewrite(dtVal)
        }
        return out
    }

    private fun synthesizeDatatypeValues(): Map<Int, SmtTermValue.Datatype> {
        if (terms.datatypes.isEmpty()) return emptyMap()

        // Map E-class representatives to scalar values for dynamic/unwrapped constructor fields.
        val repToBoolVal = MutableIntIntMap()
        repToBoolVal.put(classes.representative(terms.trueNode), 1)
        repToBoolVal.put(classes.representative(terms.falseNode), 0)
        val repToIntVal = MutableIntObjectMap<BigInt>()
        val repToRealVal = MutableIntObjectMap<BigFraction>()
        val repToBvVal = MutableIntObjectMap<String>()
        var maxInt = BIG_ZERO
        for (v in assignment.integers) {
            if (v > maxInt) maxInt = v
        }
        var maxReal = BigFraction.ZERO
        for (v in assignment.reals) {
            if (v > maxReal) maxReal = v
        }
        val dtRepSort = MutableIntIntMap()
        val dtReps = IntArrayList()
        for (node in 0 until classes.termCount) {
            val rep = classes.representative(node)
            val sortId = classes.sortOf(node)
            val source = terms.nodeSources[node]
            when (terms.sorts.getOrNull(sortId)) {
                SmtTermSort.Bool -> if (source >= 0 && repToBoolVal.getOrDefault(rep, -1) < 0) {
                    repToBoolVal.put(rep, if (assignment.booleans.truth(source)) 1 else 0)
                }

                SmtTermSort.Int -> if (source >= 0 && repToIntVal[rep] == null) {
                    repToIntVal.put(rep, assignment.integers.getOrNull(source) ?: BIG_ZERO)
                }

                SmtTermSort.Real -> if (source >= 0 && repToRealVal[rep] == null) {
                    repToRealVal.put(rep, assignment.reals.getOrNull(source) ?: BigFraction.ZERO)
                }

                is SmtTermSort.BitVector -> if (repToBvVal[rep] == null) {
                    terms.nodeBits[node]?.let { bits -> repToBvVal.put(rep, assignment.booleans.bitString(bits)) }
                }

                else -> if (sortId in terms.datatypes && dtRepSort.getOrDefault(rep, -1) < 0) {
                    dtRepSort.put(rep, sortId)
                    dtReps.add(rep)
                }
            }
        }
        if (dtReps.isEmpty()) return emptyMap()

        val base = BaseDatatypeValues()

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
                val app = assignment.constructors.constructorForRep(cur)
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
                if (classes.sortOf(arg) !in terms.datatypes) continue
                val childRep = classes.representative(arg)
                if (state.getOrDefault(childRep, 0) == 0) {
                    state.put(childRep, 1)
                    dfsNode.add(childRep)
                    dfsIdx.add(0)
                }
            }
        }

        val heights = MutableIntIntMap()
        val hasFreeDescendant = MutableIntIntMap()
        var maxConcreteDepth = base.maxDepth
        var maxFreeHeight = 0
        for (i in 0 until postOrder.size) {
            val rep = postOrder[i]
            val app = assignment.constructors.constructorForRep(rep)
            var h = 0
            var hasFree = app == null
            if (app != null) {
                for (arg in app.args) {
                    if (classes.sortOf(arg) in terms.datatypes) {
                        val childRep = classes.representative(arg)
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
                val depth = h + base.maxDepth
                if (depth > maxConcreteDepth) maxConcreteDepth = depth
            }
        }

        // Assign distinct values to constructor-free infinite E-classes using disjoint depth bands,
        // extending each recursive sort's previous witness so shared spines stay linear in size.
        val repValues = HashMap<Int, SmtTermValue.Datatype>(dtReps.size * 2)
        val cycleCache = HashMap<Int, List<RecursiveCycleStep>>()
        val lastWitness = HashMap<Int, Pair<SmtTermValue.Datatype, Int>>()
        var freshIndex = 0
        var nextMinDepth = maxConcreteDepth + 1
        for (i in 0 until postOrder.size) {
            val rep = postOrder[i]
            if (assignment.constructors.constructorForRep(rep) != null) continue
            val sortId = dtRepSort.getOrDefault(rep, -1)
            val decl = terms.datatypes[sortId] ?: continue
            val k = freshIndex++
            val fallback = base.values.getValue(sortId)
            val cycle = cycleCache.getOrPut(sortId) { findRecursiveCycle(sortId) }
            val value = if (cycle.isNotEmpty()) {
                val previous = lastWitness[sortId]
                var cur = previous?.first ?: fallback
                var curDepth = previous?.second ?: base.depthOf(sortId)
                while (curDepth < nextMinDepth) {
                    for (step in cycle.asReversed()) {
                        val stepDecl = terms.datatypes.getValue(step.sortId)
                        val ctor = stepDecl.constructors[step.ctorIndex]
                        var nextDepth = curDepth + 1
                        val args = List(ctor.fields.size) { f ->
                            if (f == step.fieldIndex) {
                                cur
                            } else {
                                val fd = base.fieldDepth(ctor.fields[f].sort)
                                if (fd + 1 > nextDepth) nextDepth = fd + 1
                                base.field(ctor.fields[f].sort)!!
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
                buildFreshNonRecursiveDatatypeValue(decl, fallback, k, maxInt, maxReal, base::field)
            }
            repValues[rep] = value
        }

        // Reconstruct constructor-backed E-classes bottom-up in topological order.
        for (i in 0 until postOrder.size) {
            val rep = postOrder[i]
            val app = assignment.constructors.constructorForRep(rep) ?: continue
            val decl = terms.datatypes[app.sortId] ?: continue
            val ctor = decl.constructors[app.ctorIndex]
            val args = List(ctor.fields.size) { f ->
                val arg = app.args[f]
                val argRep = classes.representative(arg)
                when (val fieldSort = ctor.fields[f].sort) {
                    SmtTermSort.Bool -> SmtTermValue.Bool(repToBoolVal.getOrDefault(argRep, 0) == 1)
                    SmtTermSort.Int -> SmtTermValue.Int(repToIntVal[argRep] ?: BIG_ZERO)
                    SmtTermSort.Real -> SmtTermValue.Real(repToRealVal[argRep] ?: BigFraction.ZERO)
                    is SmtTermSort.BitVector ->
                        SmtTermValue.BitVector(repToBvVal[argRep] ?: "0".repeat(fieldSort.width))
                    is SmtTermSort.Uninterpreted -> SmtTermValue.Uninterpreted(fieldSort, argRep)
                    is SmtTermSort.Array -> SmtTermValue.Array(fieldSort, argRep)
                    is SmtTermSort.Datatype -> repValues[argRep]
                        ?: base.values.getValue(datatypeIds.getValue(fieldSort))
                }
            }
            repValues[rep] = SmtTermValue.Datatype(decl.sort, ctor.name, args)
        }
        return repValues
    }

    // The shortest way from a sort back to itself through datatype fields, or empty when there is none.
    private fun findRecursiveCycle(startSortId: Int): List<RecursiveCycleStep> {
        val visited = IntHashSet()
        val parent = HashMap<Int, Pair<Int, RecursiveCycleStep>>()
        val queue = ArrayDeque<Int>()
        queue.addLast(startSortId)
        while (queue.isNotEmpty()) {
            val cur = queue.removeFirst()
            val decl = terms.datatypes[cur] ?: continue
            for (c in decl.constructors.indices) {
                val ctor = decl.constructors[c]
                for (f in ctor.fields.indices) {
                    val targetSort = ctor.fields[f].sort as? SmtTermSort.Datatype ?: continue
                    val targetId = datatypeIds[targetSort] ?: continue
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
        return emptyList()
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
                        SmtTermSort.Real -> SmtTermValue.Real(maxReal + BigFraction.ofInteger(offset))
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
        // The element at every other index, or null for the default of the sort.
        val default: Any? = null,
    )

    private data class RecursiveCycleStep(val sortId: Int, val ctorIndex: Int, val fieldIndex: Int)
}
