package com.eignex.klause.formats.smtlib

import com.eignex.klause.formats.smtlib.SmtLibIncrementalBackend.Bailout
import com.eignex.klause.theory.smt.SmtArraySelectEntry
import com.eignex.klause.theory.smt.SmtArrayStoreEntry
import com.eignex.klause.theory.smt.SmtFunctionSymbol
import com.eignex.klause.theory.smt.SmtModelReal
import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermModel
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.theory.smt.SmtTermValue
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.IdentityKey
import com.eignex.util.collections.IntHashSet
import kotlin.coroutines.cancellation.CancellationException

private sealed interface ConvertWork {
    class Visit(val value: SmtTermValue, val sort: SmtSort) : ConvertWork
    class Build(val source: IdentityKey, val constructor: String, val arity: Int) : ConvertWork
}

internal data class DeclaredConstant(
    val declaration: SmtSourceDeclaration,
    val term: SmtTerm,
)

internal data class DeclaredFunction(
    val declaration: SmtSourceDeclaration,
    val symbol: SmtFunctionSymbol,
)

internal class SmtModelCapture(
    private val modelDatatypes: SmtDatatypes,
    private val freeSorts: Map<String, Int>,
    private val termSortToSmtSort: Map<SmtTermSort.Datatype, SmtSort.Uninterpreted>,
    private val findDatatypeEpoch: (String) -> Int?,
    private val toSmtSort: (SmtTermSort) -> SmtSort,
    private val recordsClauses: Boolean,
    private val arithmetic: SmtIncrementalArithmetic,
) {
    fun capture(
        termModel: SmtTermModel,
        declaredConstants: List<DeclaredConstant>,
        declaredFunctions: List<DeclaredFunction>,
        control: ExecutionControl,
    ): SmtModelParts {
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
                            if (recordsClauses || elemVal != default || updated.entries.isNotEmpty()) {
                                updated = smtArrayStore(updated, idxVal, elemVal)
                            }
                        }
                        if (store != null) {
                            val idxVal = valueOfTerm(store.index, sort.index)
                            val elemVal = valueOfTerm(store.value, sort.element)
                            if (recordsClauses || elemVal != default || updated.entries.isNotEmpty()) {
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
                            if (recordsClauses || v != default) entries.add(k to v)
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
                                val instance =
                                    modelDatatypes.instance(smtSort) ?: throw Bailout()
                                val ctorIndex = instance.constructors.indexOfFirst { it.name == tv.constructor }
                                if (ctorIndex < 0) throw Bailout()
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
            termModel::representative, toSmtSort, defaultValueFor,
        ) { valueOfTerm(it, toSmtSort(it.sort)) }
        valueOfTerm = { term: SmtTerm, smtSort: SmtSort ->
            when (smtSort) {
                SmtSort.Bool -> SmtValue.Boolean(termModel.boolValue(term))
                SmtSort.Int -> SmtValue.Integer(termModel.intValue(term).toString())
                SmtSort.Real -> realValue(term)
                is SmtSort.Uninterpreted -> {
                    if (term.sort is SmtTermSort.Datatype && recordsClauses) {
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
}
