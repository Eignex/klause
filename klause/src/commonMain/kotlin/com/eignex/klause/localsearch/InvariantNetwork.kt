package com.eignex.klause.localsearch

import com.eignex.klause.propagation.prepared
import com.eignex.klause.solution.Assignment
import com.eignex.klause.util.awaitResult
import com.eignex.klause.util.paused
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.storage.borrowBackingArray
import com.eignex.util.collections.toSortedIntArray

/**
 * Passive index over definitional nodes: [affectedNodes] returns the cone to re-evaluate after a move, in topological
 * order, and defined vars are excluded from search. The state performs the writes through its incremental apply path
 * so payloads and break/make counts stay maintained.
 */
class InvariantNetwork private constructor(data: DefinitionIndex) {
    internal constructor(nodes: List<DefinitionalSweep.SweepNode>, numIntVars: Int, numBoolVars: Int) :
        this(indexPreparation(nodes, numIntVars, numBoolVars).filterNotNull().first())

    private val nodeArr: Array<DefinitionalSweep.SweepNode> = data.nodeArr
    private val definedInt: BooleanArray = data.definedInt
    private val definedBool: BooleanArray = data.definedBool
    private val intDefinitions: MutableIntObjectMap<FunctionalObjective.Node> = data.intDefinitions
    private val literalChannels: MutableIntObjectMap<LiteralIntDefinition> = data.literalChannels
    private val unaryPredicates: MutableIntObjectMap<UnaryPredicateDefinition> = data.unaryPredicates
    private val booleanLiterals: MutableIntIntMap = data.booleanLiterals
    private val elementResults: MutableIntObjectMap<ElementResultDefinition> = data.elementResults
    private val extremumRepairs: BooleanArray = data.extremumRepairs
    private val intReaders: Array<IntArray> = data.intReaders
    private val boolReaders: Array<IntArray> = data.boolReaders
    private val intWriters: IntArray = data.intWriters
    private val boolWriters: IntArray = data.boolWriters

    internal companion object {
        fun preparation(
            nodes: List<DefinitionalSweep.SweepNode>,
            numIntVars: Int,
            numBoolVars: Int,
        ): Sequence<InvariantNetwork?> = indexPreparation(nodes, numIntVars, numBoolVars).map {
            it?.let { data -> InvariantNetwork(data) }
        }

        private fun indexPreparation(
            nodes: List<DefinitionalSweep.SweepNode>,
            numIntVars: Int,
            numBoolVars: Int,
        ): Sequence<DefinitionIndex?> = sequence {
            val nodeArr = paused(nodes.toTypedArray())
            val definedInt = paused(BooleanArray(numIntVars))
            val definedBool = paused(BooleanArray(numBoolVars))
            val extremumRepairs = paused(BooleanArray(numIntVars))
            val intWriters = paused(IntArray(numIntVars))
            val boolWriters = paused(IntArray(numBoolVars))
            val intDefinitions = MutableIntObjectMap<FunctionalObjective.Node>()
            val literalChannels = MutableIntObjectMap<LiteralIntDefinition>()
            val unaryPredicates = MutableIntObjectMap<UnaryPredicateDefinition>()
            val booleanLiterals = MutableIntIntMap()
            val elementResults = MutableIntObjectMap<ElementResultDefinition>()
            var hasDynamicReaders = false
            for (i in nodeArr.indices) {
                if (i % INITIALIZATION_BATCH == 0) yield(null)
                val n = nodeArr[i]
                if (n.outIsBool) definedBool[n.out] = true else definedInt[n.out] = true
                if (n.outIsBool) boolWriters[n.out] = i + 1 else intWriters[n.out] = i + 1
                val intDef = n as? DefinitionalSweep.SweepNode.IntDef
                if (intDef != null) {
                    intDefinitions.put(n.out, intDef.node)
                    extremumRepairs[n.out] = intDef.inverseRepair
                }
                if (n is LiteralIntDefinition) literalChannels.put(n.out, n)
                if (n is UnaryPredicateDefinition) unaryPredicates.put(n.out, n)
                if (n is DefinitionalSweep.SweepNode.BoolFold && n.ins.size == 1) {
                    booleanLiterals.put(n.out, n.ins[0])
                }
                if (n is ElementResultDefinition) {
                    elementResults.put(n.out, n)
                    hasDynamicReaders = true
                }
            }
            val intReaders = prepared(readerPreparation(nodeArr, numIntVars, boolean = false))
            val boolReaders = awaitResult(readerPreparation(nodeArr, numBoolVars, boolean = true).iterator())
            yield(
                DefinitionIndex(
                    nodeArr, definedInt, definedBool, intDefinitions, literalChannels,
                    unaryPredicates, booleanLiterals, elementResults, extremumRepairs,
                    intReaders, boolReaders,
                    intWriters, boolWriters, hasDynamicReaders,
                ),
            )
        }

        private fun readerPreparation(
            nodes: Array<DefinitionalSweep.SweepNode>,
            slots: Int,
            boolean: Boolean,
        ): Sequence<Array<IntArray>?> = sequence {
            val counts = paused(IntArray(slots))
            var visits = 0
            for (node in nodes) {
                if (++visits % INITIALIZATION_BATCH == 0) yield(null)
                forEachReader(node, boolean) { v ->
                    counts[v]++
                    if (++visits % INITIALIZATION_BATCH == 0) yield(null)
                }
            }
            val result = paused(arrayOfNulls<IntArray>(slots))
            for (v in result.indices) {
                result[v] = if (counts[v] == 0) emptyIntArray() else IntArray(counts[v])
                counts[v] = 0
                if ((v + 1) % INITIALIZATION_BATCH == 0) yield(null)
            }
            for (i in nodes.indices) {
                if (++visits % INITIALIZATION_BATCH == 0) yield(null)
                forEachReader(nodes[i], boolean) { v ->
                    checkNotNull(result[v])[counts[v]++] = i
                    if (++visits % INITIALIZATION_BATCH == 0) yield(null)
                }
            }
            @Suppress("UNCHECKED_CAST")
            yield(result as Array<IntArray>)
        }

        private inline fun forEachReader(node: DefinitionalSweep.SweepNode, boolean: Boolean, visit: (Int) -> Unit) {
            if (boolean) node.forEachBooleanInput(visit) else for (input in node.intInputs) visit(input)
        }
    }

    /** Number of indexed definitions. */
    val size: Int get() = nodeArr.size

    /** True iff int var `v` is definitionally determined (should not be searched). */
    fun isDefinedInt(v: Int): Boolean = definedInt[v]

    /** True iff bool var `v` is definitionally determined (should not be searched). */
    fun isDefinedBool(v: Int): Boolean = definedBool[v]

    internal fun intDefinition(v: Int): FunctionalObjective.Node? = intDefinitions[v]

    internal fun literalChannel(v: Int): LiteralIntDefinition? = literalChannels[v]

    internal fun equalityPredicate(v: Int): EqualityPredicateDefinition? =
        unaryPredicates[v] as? EqualityPredicateDefinition

    internal fun unaryPredicate(v: Int): UnaryPredicateDefinition? = unaryPredicates[v]

    internal val hasBooleanLiterals: Boolean get() = booleanLiterals.size > 0

    internal fun booleanLiteral(v: Int): Int? = booleanLiterals.getOrDefault(v, -1).takeIf { it >= 0 }

    internal fun elementResultDefinition(v: Int): ElementResultDefinition? = elementResults[v]

    internal fun hasExtremumRepair(v: Int): Boolean = extremumRepairs[v]

    internal fun readsInt(v: Int): Boolean = intReaders[v].isNotEmpty()

    internal fun readsBool(v: Int): Boolean = boolReaders[v].isNotEmpty()

    internal fun intReaders(v: Int): IntArray = intReaders[v]

    internal fun boolReaders(v: Int): IntArray = boolReaders[v]

    internal fun intWriter(v: Int): Int = intWriters[v] - 1

    internal fun boolWriter(v: Int): Int = boolWriters[v] - 1

    internal val hasDynamicReaders: Boolean = data.hasDynamicReaders

    internal fun linearDefinition(v: Int): FunctionalObjective.Lin? = intDefinitions[v] as? FunctionalObjective.Lin

    /** The node at [index] (indexes ascend in topological order). */
    fun node(index: Int): DefinitionalSweep.SweepNode = nodeArr[index]

    private val members: Set<DefinitionalSweep.SweepNode> by lazy { nodeArr.toHashSet() }

    internal fun maintains(node: DefinitionalSweep.SweepNode): Boolean = node in members

    /** Topologically ordered indexes of the read-cone of the seed vars; negative ids are ignored for scratch reuse. */
    fun affectedNodes(seedInts: IntArray, seedBools: IntArray): IntArray = findAffectedNodes(seedInts, seedBools, null)

    internal fun affectedNodes(seedInts: IntArray, seedBools: IntArray, assignment: Assignment): IntArray =
        findAffectedNodes(seedInts, seedBools, assignment)

    private fun findAffectedNodes(seedInts: IntArray, seedBools: IntArray, assignment: Assignment?): IntArray {
        val marked = IntHashSet()
        val work = IntArrayDeque()
        fun seed(v: Int, isBool: Boolean) =
            forEachLiveReader(v, isBool, assignment) { if (marked.add(it)) work.addLast(it) }
        for (v in seedInts) seed(v, isBool = false)
        for (v in seedBools) seed(v, isBool = true)
        while (work.isNotEmpty()) {
            val n = nodeArr[work.removeFirst()]
            seed(n.out, n.outIsBool)
        }
        return marked.toSortedIntArray()
    }

    internal fun affectedNodes(
        seedInts: IntArrayList,
        seedBools: IntArrayList,
        assignment: Assignment?,
        traversal: DefinitionTraversal,
        probe: LocalSearchProbe? = null,
    ): IntArrayList = findAffectedNodes(
        seedInts.borrowBackingArray(),
        seedInts.size,
        seedBools.borrowBackingArray(),
        seedBools.size,
        assignment,
        traversal,
        probe,
    )

    private fun findAffectedNodes(
        seedInts: IntArray,
        intCount: Int,
        seedBools: IntArray,
        boolCount: Int,
        assignment: Assignment?,
        traversal: DefinitionTraversal,
        probe: LocalSearchProbe?,
    ): IntArrayList {
        check(traversal.network === this) { "definition traversal belongs to another network" }
        if (traversal.reuses(seedInts, intCount, seedBools, boolCount)) return traversal.nodes
        traversal.clear(probe)
        val work = traversal.nodes
        fun seed(v: Int, isBool: Boolean) {
            probe?.checkWork()
            forEachLiveReader(v, isBool, assignment, probe, traversal::add)
        }
        for (p in 0 until intCount) seed(seedInts[p], isBool = false)
        for (p in 0 until boolCount) seed(seedBools[p], isBool = true)
        var position = 0
        while (position < work.size) {
            val n = nodeArr[work[position++]]
            seed(n.out, n.outIsBool)
        }
        traversal.orderNodes(probe)
        traversal.remember(seedInts, intCount, seedBools, boolCount)
        return work
    }

    // With an assignment, an element definition reads only its index and the cell it selects.
    private inline fun forEachLiveReader(
        v: Int,
        isBool: Boolean,
        assignment: Assignment?,
        probe: LocalSearchProbe? = null,
        visit: (Int) -> Unit,
    ) {
        if (v < 0) return
        val cells = if (isBool || !hasDynamicReaders) null else assignment
        for (i in if (isBool) boolReaders[v] else intReaders[v]) {
            probe?.checkWork()
            if (cells != null && (nodeArr[i] as? ElementResultDefinition)?.reads(v, cells) == false) continue
            visit(i)
        }
    }
}

private class DefinitionIndex(
    val nodeArr: Array<DefinitionalSweep.SweepNode>,
    val definedInt: BooleanArray,
    val definedBool: BooleanArray,
    val intDefinitions: MutableIntObjectMap<FunctionalObjective.Node>,
    val literalChannels: MutableIntObjectMap<LiteralIntDefinition>,
    val unaryPredicates: MutableIntObjectMap<UnaryPredicateDefinition>,
    val booleanLiterals: MutableIntIntMap,
    val elementResults: MutableIntObjectMap<ElementResultDefinition>,
    val extremumRepairs: BooleanArray,
    val intReaders: Array<IntArray>,
    val boolReaders: Array<IntArray>,
    val intWriters: IntArray,
    val boolWriters: IntArray,
    val hasDynamicReaders: Boolean,
)
