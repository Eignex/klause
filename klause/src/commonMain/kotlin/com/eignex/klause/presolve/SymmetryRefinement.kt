package com.eignex.klause.presolve

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

// Marks the focal variable in a port signature; far above any dense colour id, so it never collides.
private const val WL_FOCAL = 1_000_000_000

// The leading `RefineKey` word is a space tag so an int and a bool variable never share a colour (bool
// sorts below int); the next word tags the seed or signature shape so distinct shapes never collide.
internal const val SPACE_BOOL = 0L
internal const val SPACE_INT = 1L
private const val SEED_DOMAIN = 0L
private const val SEED_OBJECTIVE = 1L
private const val SEED_BOOL = 2L
internal const val SEED_INDIVIDUALIZED = 3L
private const val SIG_PORT = 4L
private const val SEED_DOMAIN_SURVIVORS = 5L
internal const val SEED_OPEN_RANGE = 6L
private const val SEED_BOOL_FIXED = 7L
private const val SEED_PARTITION = 8L

internal fun partitionSeed(space: Long, colour: Int): RefineKey =
    RefineKey(longArrayOf(space, SEED_PARTITION, colour.toLong()))

// The values each integer column admits, as far as the lane running the search knows them.
internal interface SymmetryColumns {
    fun active(v: Int): Boolean = true

    // Null when `v` has an open side.
    fun finite(v: Int): IntDomain?

    fun contains(v: Int, value: Long): Boolean

    // Equal for two columns exactly when they admit the same values.
    fun seed(v: Int): RefineKey

    // Equal for two Boolean columns exactly when they admit the same values.
    fun boolSeed(v: Int): RefineKey
}

internal class ActiveSymmetryColumns(
    private val columns: SymmetryColumns,
    private val readInts: BooleanArray,
    private val readBools: BooleanArray,
) : SymmetryColumns by columns {
    override fun active(v: Int): Boolean = readInts[v]

    override fun finite(v: Int): IntDomain? = if (readInts[v]) columns.finite(v) else null

    override fun contains(v: Int, value: Long): Boolean = readInts[v] && columns.contains(v, value)

    fun heldInts(objective: Set<Int>): Set<Int> = objective + readInts.indices.filter { !readInts[it] }

    fun heldBools(objective: Set<Int>): Set<Int> = objective + readBools.indices.filter { !readBools[it] }
}

internal fun activeColumns(
    problem: Problem, columns: SymmetryColumns, cancellation: ExecutionControl,
): ActiveSymmetryColumns? =
    PresolveScan(cancellation).use { activeColumnsWithin(problem, columns, it) }

private fun activeColumnsWithin(problem: Problem, columns: SymmetryColumns,
    cancellation: PresolveScan): ActiveSymmetryColumns? {
    cancellation.charge(problem.numIntVars.toLong() + problem.numBoolVars)
    if (cancellation.poll()) return null
    val readInts = BooleanArray(problem.numIntVars)
    val readBools = BooleanArray(problem.numBoolVars)
    for (factor in problem.factors) {
        cancellation.charge(1L)
        if (cancellation.poll()) return null
        for (variable in factor.intVars) {
            cancellation.charge(1L)
            if ( cancellation.poll()) return null
            readInts[variable] = true
        }
        for (variable in factor.boolVars) {
            cancellation.charge(1L)
            if ( cancellation.poll()) return null
            readBools[variable] = true
        }
    }
    // Reconstructed columns have no remaining readers; posting a break would put them back into search.
    if (cancellation()) return null
    return ActiveSymmetryColumns(columns, readInts, readBools)
}

private val FREE_BOOL_SEED = RefineKey(longArrayOf(SPACE_BOOL, SEED_BOOL))

// The seed of a Boolean fixed to [value], or of a free one when it is null. No factor may read a fixed Boolean any
// more, so only its seed keeps it from being swapped with a free or oppositely fixed one.
internal fun fixedBoolSeed(value: Boolean?): RefineKey =
    if (value == null) FREE_BOOL_SEED else RefineKey(longArrayOf(SPACE_BOOL, SEED_BOOL_FIXED, if (value) 1L else 0L))

// Only variables with the same domain (bounds and holes) can group.
internal fun domainSeed(d: IntDomain): RefineKey {
    // Fingerprint by the smaller of holes and survivors, so a wide sparse domain costs
    // O(min(holes, survivors)) rather than O(span). Distinct marker words keep the two forms apart.
    val survivors = d.spanOrNull()
    if (survivors != null && survivors.size <= d.holeCount) {
        val words = LongArray(4 + survivors.size)
        words[0] = SPACE_INT
        words[1] = SEED_DOMAIN_SURVIVORS
        words[2] = d.min
        words[3] = d.max
        var i = 4
        survivors.forEach { words[i++] = it }
        return RefineKey(words)
    }
    val holes = LongArrayList()
    d.forEachHole { holes.add(it) }
    val words = LongArray(5 + holes.size)
    words[0] = SPACE_INT
    words[1] = SEED_DOMAIN
    words[2] = d.min
    words[3] = d.max
    words[4] = holes.size.toLong()
    for (i in 0 until holes.size) words[5 + i] = holes[i]
    return RefineKey(words)
}

// Each objective variable is its own colour.
internal fun objectiveSeed(space: Long, v: Int): RefineKey =
    RefineKey(longArrayOf(space, SEED_OBJECTIVE, v.toLong()))

internal class SymmetryIncidence private constructor(
    val problem: Problem,
    val ints: Array<IntArrayList>,
    val bools: Array<IntArrayList>,
    val intVisits: LongArray,
    val boolVisits: LongArray,
    val arcs: Int,
) {
    companion object {
        fun build(problem: Problem, cancellation: ExecutionControl = ExecutionControl.Never): SymmetryIncidence? {
            val ints = Array(problem.numIntVars) { IntArrayList() }
            val bools = Array(problem.numBoolVars) { IntArrayList() }
            // A variable's signature rehashes every incident factor whole, so it costs their summed key weights.
            val intVisits = LongArray(problem.numIntVars)
            val boolVisits = LongArray(problem.numBoolVars)
            var arcs = 0
            for (fi in problem.factors.indices) {
                if ((fi and 63) == 0 && cancellation()) return null
                val factor = problem.factors[fi]
                val weight = factor.structuralKeyWeight.toLong()
                var factorArcs = 0L
                for (v in factor.intVars.distinct()) {
                    ints[v].add(fi)
                    intVisits[v] += weight
                    factorArcs++
                }
                for (v in factor.boolVars.distinct()) {
                    bools[v].add(fi)
                    boolVisits[v] += weight
                    factorArcs++
                }
                arcs += factorArcs.toInt()
                cancellation.charge(1L + factorArcs)
            }
            if (cancellation()) return null
            return SymmetryIncidence(problem, ints, bools, intVisits, boolVisits, arcs)
        }
    }
}

// Weisfeiler–Leman refinement to an equitable partition, shared by candidate seeding and the
// individualization–refinement generator search. Colours are assigned in canonical order, so a discrete
// partition's colouring is a labeling comparable across individualization branches.
@Suppress("LongParameterList")
internal fun equitablePartition(
    problem: Problem,
    seedInt: Array<RefineKey>,
    seedBool: Array<RefineKey>,
    cancellation: ExecutionControl = ExecutionControl.Never,
    incidence: SymmetryIncidence = checkNotNull(SymmetryIncidence.build(problem)),
    keyWorkWeight: Long = PresolveTuning.DEFAULT.symmetryKeyWorkWeight,
): Pair<IntArray, IntArray> {
    require(incidence.problem === problem)
    val nInt = problem.numIntVars
    val nBool = problem.numBoolVars
    val intInc = incidence.ints
    val boolInc = incidence.bools
    val intColour = IntArray(nInt)
    val boolColour = IntArray(nBool)
    var numColours = assignColours(seedInt, seedBool, intColour, boolColour)
    val intMap = IntArray(nInt)
    val boolMap = IntArray(nBool)
    // The remap reads these arrays, so loading a round's colours into them re-aims it in place.
    val mapping = VarRemap.borrowed(boolMap, intMap)
    repeat(nInt + nBool + 1) {
        if (cancellation()) return intColour to boolColour
        if (numColours == nInt + nBool) {
            cancellation.charge(nInt.toLong() + nBool)
            return intColour to boolColour
        }
        for (v in 0 until nInt) intMap[v] = intColour[v]
        for (v in 0 until nBool) boolMap[v] = boolColour[v]
        val cellSize = IntArray(numColours)
        for (c in intColour) cellSize[c]++
        for (c in boolColour) cellSize[c]++
        val sigInt = arrayOfNulls<RefineKey>(nInt)
        for (v in 0 until nInt) {
            val colour = intColour[v]
            if (cellSize[colour] == 1) {
                sigInt[v] = settledSignature(SPACE_INT, colour)
                cancellation.charge(1L)
            } else {
                cancellation.charge(1L + keyWorkWeight * incidence.intVisits[v])
                if (cancellation()) return intColour to boolColour
                sigInt[v] = portSignature(problem, intInc[v], v, isBool = false, intMap, boolMap, mapping, colour)
            }
        }
        val sigBool = arrayOfNulls<RefineKey>(nBool)
        for (v in 0 until nBool) {
            val colour = boolColour[v]
            if (cellSize[colour] == 1) {
                sigBool[v] = settledSignature(SPACE_BOOL, colour)
                cancellation.charge(1L)
            } else {
                cancellation.charge(1L + keyWorkWeight * incidence.boolVisits[v])
                if (cancellation()) return intColour to boolColour
                sigBool[v] = portSignature(problem, boolInc[v], v, isBool = true, intMap, boolMap, mapping, colour)
            }
        }
        if (cancellation()) return intColour to boolColour
        val next = assignColours(Array(nInt) { sigInt[it]!! }, Array(nBool) { sigBool[it]!! }, intColour, boolColour)
        if (next == numColours) return intColour to boolColour
        numColours = next
    }
    return intColour to boolColour
}

// A variable alone in its colour keeps a cell of its own, and every signature leads with space and old
// colour, so these words alone order it among the rest. It skips rehashing its factors; neighbours still
// read its colour through the remap. Seeds lead with the space too, so colour ids already follow it.
private fun settledSignature(space: Long, oldColour: Int): RefineKey =
    RefineKey(longArrayOf(space, SIG_PORT, oldColour.toLong()))

// `oldColour` plus the sorted incident factor-key hashes with `v` remapped to `WL_FOCAL`. One hash word per
// port rather than the full `StructuralKey` keeps large keys (a table's tuples) cheap; a collision only
// coarsens the partition, and every candidate is verified, so it never admits a false symmetry.
private fun portSignature(
    problem: Problem,
    incident: IntArrayList,
    v: Int,
    isBool: Boolean,
    intMap: IntArray,
    boolMap: IntArray,
    mapping: VarRemap,
    oldColour: Int,
): RefineKey {
    val portHashes = LongArray(incident.size)
    var n = 0
    incident.forEach { fi ->
        val saved: Int
        if (isBool) {
            saved = boolMap[v]
            boolMap[v] = WL_FOCAL
        } else {
            saved = intMap[v]
            intMap[v] = WL_FOCAL
        }
        portHashes[n++] = problem.factors[fi].remapStructuralHash(mapping).toLong()
        if (isBool) boolMap[v] = saved else intMap[v] = saved
    }
    portHashes.sort()
    // space | SIG_PORT | oldColour | port count | each port's key hash, in canonical order.
    val words = LongArray(4 + portHashes.size)
    words[0] = if (isBool) SPACE_BOOL else SPACE_INT
    words[1] = SIG_PORT
    words[2] = oldColour.toLong()
    words[3] = portHashes.size.toLong()
    portHashes.copyInto(words, 4)
    return RefineKey(words)
}

// Dense ids in canonical order (sorted signatures, bool below int), so a discrete partition is a labeling
// comparable across individualization branches. Returns the number of distinct colours.
private fun assignColours(
    sigInt: Array<RefineKey>,
    sigBool: Array<RefineKey>,
    intColour: IntArray,
    boolColour: IntArray,
): Int {
    val distinct = HashSet<RefineKey>()
    for (s in sigInt) distinct.add(s)
    for (s in sigBool) distinct.add(s)
    val ids = HashMap<RefineKey, Int>(distinct.size)
    for (s in distinct.sorted()) ids[s] = ids.size
    for (v in sigInt.indices) intColour[v] = ids.getValue(sigInt[v])
    for (v in sigBool.indices) boolColour[v] = ids.getValue(sigBool[v])
    return ids.size
}

// `compareTo` is the canonical order colour ids are assigned in.
internal class RefineKey(private val words: LongArray) : Comparable<RefineKey> {
    fun withCoefficient(coefficient: Long?): RefineKey =
        if (coefficient == null) this else RefineKey(words + coefficient)

    override fun equals(other: Any?): Boolean =
        this === other || (other is RefineKey && words.contentEquals(other.words))

    // Immutable, so the content hash is memoised. `0` is the not-yet-computed sentinel.
    private var cachedHash = 0

    override fun hashCode(): Int {
        var h = cachedHash
        if (h == 0) {
            h = words.contentHashCode()
            cachedHash = h
        }
        return h
    }

    override fun compareTo(other: RefineKey): Int {
        val shared = minOf(words.size, other.words.size)
        for (i in 0 until shared) {
            if (words[i] != other.words[i]) return if (words[i] < other.words[i]) -1 else 1
        }
        return words.size - other.words.size
    }
}
