package com.eignex.klause.presolve

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.collections.LongArrayList

// Marks the focal variable in a port signature; above any dense colour id while fitting inside packed Term and Lit
// ranges so factors that re-encode ids during remapStructuralHash never overflow.
private const val WL_FOCAL = 250_000_000

// The leading `RefineKey` word is a space tag so bool, int and real variables never share a colour (bool < int < real);
// the next word tags the seed or signature shape so distinct shapes never collide.
internal const val SPACE_BOOL = 0L
internal const val SPACE_INT = 1L
internal const val SPACE_REAL = 2L
private const val SEED_DOMAIN = 0L
private const val SEED_OBJECTIVE = 1L
private const val SEED_BOOL = 2L
private const val SIG_PORT = 4L
private const val SEED_DOMAIN_SURVIVORS = 5L
internal const val SEED_OPEN_RANGE = 6L
private const val SEED_BOOL_FIXED = 7L
private const val SEED_REAL_RANGE = 9L
private const val PROFILE_ROUND_END = -1

internal fun Factor.symmetryKeyWeight(): Long =
    maxOf(structuralKeyWeight.toLong(), intVars.size.toLong() + boolVars.size + variables.reals.size)

// The values each column admits, as far as the lane running the search knows them.
internal interface SymmetryColumns {
    fun active(v: Int): Boolean = true

    // Null when `v` has an open side.
    fun finite(v: Int): IntDomain?

    fun contains(v: Int, value: Long): Boolean

    // Equal for two integer columns exactly when they admit the same values.
    fun seed(v: Int): RefineKey

    // Equal for two Boolean columns exactly when they admit the same values.
    fun boolSeed(v: Int): RefineKey

    // Equal for two real columns exactly when they share identical lower and upper bounds.
    fun realSeed(r: Int): RefineKey
}

internal class ActiveSymmetryColumns(
    private val columns: SymmetryColumns,
    private val readInts: BooleanArray,
    private val readBools: BooleanArray,
    private val readReals: BooleanArray = BooleanArray(0),
) : SymmetryColumns by columns {
    override fun active(v: Int): Boolean = readInts[v]

    override fun finite(v: Int): IntDomain? = if (readInts[v]) columns.finite(v) else null

    override fun contains(v: Int, value: Long): Boolean = readInts[v] && columns.contains(v, value)

    fun heldInts(objective: Set<Int>): Set<Int> = objective + readInts.indices.filter { !readInts[it] }

    fun heldBools(objective: Set<Int>): Set<Int> = objective + readBools.indices.filter { !readBools[it] }

    fun heldReals(objective: Set<Int>): Set<Int> = objective + readReals.indices.filter { !readReals[it] }
}

private val FREE_BOOL_SEED = RefineKey(longArrayOf(SPACE_BOOL, SEED_BOOL))

// The seed of a Boolean fixed to [value], or of a free one when it is null. No factor may read a fixed Boolean any
// more, so only its seed keeps it from being swapped with a free or oppositely fixed one.
internal fun fixedBoolSeed(value: Boolean?): RefineKey =
    if (value == null) FREE_BOOL_SEED else RefineKey(longArrayOf(SPACE_BOOL, SEED_BOOL_FIXED, if (value) 1L else 0L))

internal fun realRangeSeed(lo: Double, hi: Double): RefineKey = RefineKey(
    longArrayOf(
        SPACE_REAL,
        SEED_REAL_RANGE,
        normalizeZeroBits(lo),
        normalizeZeroBits(hi),
    ),
)

internal fun normalizeZeroBits(value: Double): Long = (if (value == 0.0) 0.0 else value).toRawBits()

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

// Each protected variable is its own colour.
internal fun objectiveSeed(space: Long, v: Int): RefineKey =
    RefineKey(longArrayOf(space, SEED_OBJECTIVE, v.toLong()))

internal class PartitionColours(
    val ints: IntArray,
    val bools: IntArray,
    val reals: IntArray,
)

internal class SymmetryComponents(
    val compOf: IntArray,
    val compVars: Array<IntArray>,
    val compFactorCounts: IntArray,
)

internal class SymmetryIncidence private constructor(
    val problem: Problem,
    val ints: Array<IntArrayList>,
    val bools: Array<IntArrayList>,
    val reals: Array<IntArrayList>,
    val intVisits: LongArray,
    val boolVisits: LongArray,
    val realVisits: LongArray,
    val arcs: Int,
) {
    val nInt: Int = problem.numIntVars
    val nBool: Int = problem.numBoolVars
    val nReal: Int = problem.numRealVars
    val discreteCount: Int = nInt + nBool
    val totalVars: Int = discreteCount + nReal

    fun incident(g: Int): IntArrayList = when {
        g < nInt -> ints[g]
        g < discreteCount -> bools[g - nInt]
        else -> reals[g - discreteCount]
    }

    fun visits(g: Int): Long = when {
        g < nInt -> intVisits[g]
        g < discreteCount -> boolVisits[g - nInt]
        else -> realVisits[g - discreteCount]
    }

    fun spaceOf(g: Int): Long = when {
        g < nInt -> SPACE_INT
        g < discreteCount -> SPACE_BOOL
        else -> SPACE_REAL
    }

    // Connected components over non-singleton vertices only. Singleton vertices can never split or change colour,
    // so refinement never propagates across them and every base-preserving automorphism decomposes across these blocks.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    fun nonSingletonBlocks(partition: RefinementPartition): SymmetryComponents {
        val ds = IntDisjointSet(totalVars)
        for (factor in problem.factors) {
            var anchor = -1
            fun connect(g: Int) {
                if (partition.cellLen[partition.cellOf[g]] <= 1) return
                if (anchor < 0) anchor = g else ds.union(anchor, g)
            }
            for (v in factor.intVars) connect(v)
            for (v in factor.boolVars) connect(nInt + v)
            for (r in factor.variables.reals) connect(discreteCount + r)
        }
        val rootToComp = IntArray(totalVars) { -1 }
        val compOf = IntArray(totalVars)
        val sizes = IntArrayList()
        for (g in 0 until totalVars) {
            val root = ds.find(g)
            var cid = rootToComp[root]
            if (cid < 0) {
                cid = sizes.size
                rootToComp[root] = cid
                sizes.add(0)
            }
            compOf[g] = cid
            sizes[cid] = sizes[cid] + 1
        }
        val numComps = sizes.size
        val compVars = Array(numComps) { IntArray(sizes[it]) }
        val writePos = IntArray(numComps)
        for (g in 0 until totalVars) {
            val cid = compOf[g]
            compVars[cid][writePos[cid]++] = g
        }
        val compFactorCounts = IntArray(numComps)
        for (factor in problem.factors) {
            var first = -1
            for (v in factor.intVars) {
                if (partition.cellLen[partition.cellOf[v]] > 1) {
                    first = v
                    break
                }
            }
            if (first < 0) {
                for (v in factor.boolVars) {
                    val g = nInt + v
                    if (partition.cellLen[partition.cellOf[g]] > 1) {
                        first = g
                        break
                    }
                }
            }
            if (first < 0) {
                for (r in factor.variables.reals) {
                    val g = discreteCount + r
                    if (partition.cellLen[partition.cellOf[g]] > 1) {
                        first = g
                        break
                    }
                }
            }
            if (first >= 0) compFactorCounts[compOf[first]]++
        }
        return SymmetryComponents(compOf, compVars, compFactorCounts)
    }

    companion object {
        fun build(problem: Problem, cancellation: ExecutionControl = ExecutionControl.Never): SymmetryIncidence? {
            val ints = Array(problem.numIntVars) { IntArrayList() }
            val bools = Array(problem.numBoolVars) { IntArrayList() }
            val reals = Array(problem.numRealVars) { IntArrayList() }
            // A variable's signature rehashes every incident factor whole, so it costs their summed key weights.
            val intVisits = LongArray(problem.numIntVars)
            val boolVisits = LongArray(problem.numBoolVars)
            val realVisits = LongArray(problem.numRealVars)
            var arcs = 0
            for (fi in problem.factors.indices) {
                if ((fi and SYMMETRY_SCAN_POLL_MASK) == 0 && cancellation()) return null
                val factor = problem.factors[fi]
                val weight = factor.symmetryKeyWeight()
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
                for (r in factor.variables.reals.distinct()) {
                    reals[r].add(fi)
                    realVisits[r] += weight
                    factorArcs++
                }
                arcs += factorArcs.toInt()
                cancellation.charge(1L + factorArcs)
            }
            if (cancellation()) return null
            return SymmetryIncidence(problem, ints, bools, reals, intVisits, boolVisits, realVisits, arcs)
        }
    }
}

internal enum class RefineStatus {
    EQUITABLE,
    MISMATCH,
    CANCELLED,
}

// Records the canonical split sequence of a reference individualization branch, then matches candidate branches
// against it so non-isomorphic candidates abort on the first diverging split.
internal class SplitProfile private constructor(
    private val recorded: IntArrayList,
    private val expected: IntArrayList?,
) {
    private var cursor = 0

    fun accept(value: Int): Boolean {
        val target = expected
        if (target == null) {
            recorded.add(value)
            return true
        }
        if (cursor >= target.size || target[cursor] != value) return false
        cursor++
        return true
    }

    fun matchesEnd(): Boolean = expected == null || cursor == expected.size

    fun matcher(): SplitProfile = SplitProfile(IntArrayList(), recorded)

    companion object {
        fun recorder(): SplitProfile = SplitProfile(IntArrayList(), null)
    }
}

// Ordered canonical partition over bool, int and real coordinates with incremental Hopcroft-style refinement and
// an undo trail. When a cell splits, the largest subcell keeps its cell id and colour (preferring clean vertices
// on ties), so unchanged cells never shift colour and each vertex changes colour at most O(log n) times.
@Suppress("LongParameterList", "TooManyFunctions")
internal class RefinementPartition private constructor(
    val problem: Problem,
    val incidence: SymmetryIncidence,
    val lab: IntArray,
    val pos: IntArray,
    val cellOf: IntArray,
    val cellStart: IntArray,
    val cellLen: IntArray,
    val intMap: IntArray,
    val boolMap: IntArray,
    val realMap: IntArray,
    var numCells: Int,
) {
    private val nInt = incidence.nInt
    private val discreteCount = incidence.discreteCount
    private val totalVars = incidence.totalVars
    private val mapping = VarRemap.borrowed(boolMap, intMap, realMap)

    private var stamp = 0
    private val factorStamp = IntArray(problem.factors.size)
    private val vertexStamp = IntArray(totalVars)
    private val cellStamp = IntArray(totalVars)
    private val dirtyFactors = IntArrayList()
    private val dirtyCells = IntArrayList()
    private val dirtyCellMembers = arrayOfNulls<IntArrayList>(totalVars)
    private val changedVertices = IntArrayList()

    private val trailOldCid = IntArrayList()
    private val trailOldStart = IntArrayList()
    private val trailOldLen = IntArrayList()
    private val trailFirstNew = IntArrayList()
    private val trailNewCount = IntArrayList()

    fun checkpoint(): Int = trailOldCid.size

    fun restoreTo(mark: Int) {
        for (i in trailOldCid.size - 1 downTo mark) {
            val oldCid = trailOldCid[i]
            val firstNew = trailFirstNew[i]
            val newCount = trailNewCount[i]
            for (newCid in firstNew until firstNew + newCount) {
                val start = cellStart[newCid]
                val end = start + cellLen[newCid]
                for (k in start until end) {
                    val g = lab[k]
                    cellOf[g] = oldCid
                    setMap(g, oldCid)
                }
            }
            cellStart[oldCid] = trailOldStart[i]
            cellLen[oldCid] = trailOldLen[i]
            numCells = firstNew
        }
        trailOldCid.truncateTo(mark)
        trailOldStart.truncateTo(mark)
        trailOldLen.truncateTo(mark)
        trailFirstNew.truncateTo(mark)
        trailNewCount.truncateTo(mark)
        changedVertices.clear()
    }

    fun individualize(g: Int): Int {
        val cid = cellOf[g]
        val len = cellLen[cid]
        require(len > 1)
        val oldStart = cellStart[cid]
        val endIdx = oldStart + len - 1
        swapLab(pos[g], endIdx)
        val newCid = numCells++
        cellLen[cid] = len - 1
        cellStart[newCid] = endIdx
        cellLen[newCid] = 1
        cellOf[g] = newCid
        setMap(g, newCid)
        recordSplit(cid, oldStart, len, newCid, 1)
        changedVertices.clear()
        changedVertices.add(g)
        return newCid
    }

    fun refine(
        cancellation: ExecutionControl,
        profile: SplitProfile? = null,
        onlyComp: Int = -1,
        compOf: IntArray? = null,
    ): RefineStatus = refineIncremental(
        cancellation = cancellation,
        recordTrail = true,
        profile = profile,
        onlyComp = onlyComp,
        compOf = compOf,
    )

    fun toColours(): PartitionColours {
        val orderedCells = IntArrayList(numCells)
        for (cid in 0 until numCells) orderedCells.add(cid)
        orderedCells.sortByIntKey { cellStart[it] }
        val denseId = IntArray(numCells)
        for (rank in 0 until orderedCells.size) denseId[orderedCells[rank]] = rank
        val ints = IntArray(nInt) { denseId[cellOf[it]] }
        val bools = IntArray(incidence.nBool) { denseId[cellOf[nInt + it]] }
        val reals = IntArray(incidence.nReal) { denseId[cellOf[discreteCount + it]] }
        return PartitionColours(ints, bools, reals)
    }

    private fun refineInitial(cancellation: ExecutionControl): Boolean {
        val initialCells = numCells
        changedVertices.clear()
        for (cid in 0 until initialCells) {
            if (cellLen[cid] <= 1) {
                cancellation.charge(1L)
                continue
            }
            if (cancellation()) return false
            val start = cellStart[cid]
            val len = cellLen[cid]
            val members = IntArrayList(len)
            for (k in start until start + len) members.add(lab[k])
            val status = splitDirtyCell(
                cid = cid,
                dirty = members,
                allDirty = true,
                cancellation = cancellation,
                recordTrail = false,
                profile = null,
                onlyComp = -1,
                compOf = null,
            )
            if (status != RefineStatus.EQUITABLE) return false
        }
        commitChangedMaps()
        return refineIncremental(
            cancellation = cancellation,
            recordTrail = false,
            profile = null,
            onlyComp = -1,
            compOf = null,
        ) == RefineStatus.EQUITABLE
    }

    @Suppress("ReturnCount")
    private fun refineIncremental(
        cancellation: ExecutionControl,
        recordTrail: Boolean,
        profile: SplitProfile?,
        onlyComp: Int,
        compOf: IntArray?,
    ): RefineStatus {
        while (changedVertices.size > 0) {
            if (cancellation()) return RefineStatus.CANCELLED
            val roundStamp = nextStamp()
            if (!collectDirtyFactors(roundStamp, cancellation)) return RefineStatus.CANCELLED
            if (!collectDirtyCells(roundStamp, cancellation)) return RefineStatus.CANCELLED
            changedVertices.clear()
            if (dirtyCells.isEmpty()) break
            dirtyCells.sortByIntKey { cellStart[it] }
            // Keep the colour map frozen for the whole round so every clean vertex in a dirty cell still
            // shares the exact previous-round port signature before new subcell colours take effect.
            for (i in 0 until dirtyCells.size) {
                val cid = dirtyCells[i]
                val dirty = dirtyCellMembers[cid]!!
                val status = splitDirtyCell(
                    cid = cid,
                    dirty = dirty,
                    allDirty = dirty.size == cellLen[cid],
                    cancellation = cancellation,
                    recordTrail = recordTrail,
                    profile = profile,
                    onlyComp = onlyComp,
                    compOf = compOf,
                )
                if (status != RefineStatus.EQUITABLE) return status
            }
            commitChangedMaps()
        }
        if (profile != null && !profile.accept(PROFILE_ROUND_END)) return RefineStatus.MISMATCH
        return RefineStatus.EQUITABLE
    }

    private fun collectDirtyFactors(roundStamp: Int, cancellation: ExecutionControl): Boolean {
        dirtyFactors.clear()
        for (i in 0 until changedVertices.size) {
            if ((i and SYMMETRY_SCAN_POLL_MASK) == 0 && cancellation()) return false
            val u = changedVertices[i]
            val inc = incidence.incident(u)
            cancellation.charge(1L + inc.size.toLong())
            inc.forEach { fi ->
                if (factorStamp[fi] != roundStamp) {
                    factorStamp[fi] = roundStamp
                    dirtyFactors.add(fi)
                }
            }
        }
        return true
    }

    private fun collectDirtyCells(roundStamp: Int, cancellation: ExecutionControl): Boolean {
        dirtyCells.clear()
        for (i in 0 until dirtyFactors.size) {
            if ((i and SYMMETRY_SCAN_POLL_MASK) == 0 && cancellation()) return false
            val factor = problem.factors[dirtyFactors[i]]
            val ints = factor.intVars
            val bools = factor.boolVars
            val reals = factor.variables.reals
            cancellation.charge(1L + ints.size + bools.size + reals.size)
            for (v in ints) markDirtyVertex(v, roundStamp)
            for (v in bools) markDirtyVertex(nInt + v, roundStamp)
            for (r in reals) markDirtyVertex(discreteCount + r, roundStamp)
        }
        return true
    }

    private fun markDirtyVertex(w: Int, roundStamp: Int) {
        val cid = cellOf[w]
        if (cellLen[cid] <= 1 || vertexStamp[w] == roundStamp) return
        vertexStamp[w] = roundStamp
        if (cellStamp[cid] != roundStamp) {
            cellStamp[cid] = roundStamp
            dirtyCells.add(cid)
            val list = dirtyCellMembers[cid]
            if (list == null) {
                dirtyCellMembers[cid] = IntArrayList()
            } else {
                list.clear()
            }
        }
        dirtyCellMembers[cid]!!.add(w)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun splitDirtyCell(
        cid: Int,
        dirty: IntArrayList,
        allDirty: Boolean,
        cancellation: ExecutionControl,
        recordTrail: Boolean,
        profile: SplitProfile?,
        onlyComp: Int,
        compOf: IntArray?,
    ): RefineStatus {
        val oldStart = cellStart[cid]
        val len = cellLen[cid]
        val d = dirty.size
        val dirtySigs = arrayOfNulls<RefineKey>(d)
        for (i in 0 until d) {
            val w = dirty[i]
            cancellation.charge(1L + SYMMETRY_KEY_WORK_WEIGHT * incidence.visits(w))
            if (cancellation()) return RefineStatus.CANCELLED
            dirtySigs[i] = computePortSignature(w, cid)
        }

        val cleanSig: RefineKey? = if (allDirty) {
            null
        } else {
            val uClean = findCleanVertex(oldStart, len)
            cancellation.charge(1L + SYMMETRY_KEY_WORK_WEIGHT * incidence.visits(uClean))
            if (cancellation()) return RefineStatus.CANCELLED
            val sig = computePortSignature(uClean, cid)
            var anyDifferent = false
            for (i in 0 until d) {
                if (dirtySigs[i] != sig) {
                    anyDifferent = true
                    break
                }
            }
            if (!anyDifferent) return RefineStatus.EQUITABLE
            sig
        }

        val buckets = HashMap<RefineKey, IntArrayList>()
        if (cleanSig != null) buckets[cleanSig] = IntArrayList()
        for (i in 0 until d) {
            buckets.getOrPut(dirtySigs[i]!!) { IntArrayList() }.add(dirty[i])
        }
        if (buckets.size <= 1) return RefineStatus.EQUITABLE

        val sortedSigs = buckets.keys.sorted()
        val m = sortedSigs.size
        val cleanCount = if (allDirty) 0 else len - d
        val subSizes = IntArray(m)
        var big = 0
        var maxSize = -1
        for (j in 0 until m) {
            val sig = sortedSigs[j]
            val size = buckets.getValue(sig).size + if (sig == cleanSig) cleanCount else 0
            subSizes[j] = size
            if (size > maxSize || (size == maxSize && sig == cleanSig)) {
                maxSize = size
                big = j
            }
        }

        if (profile != null) {
            if (!profile.accept(cid) || !profile.accept(m) || !profile.accept(big)) return RefineStatus.MISMATCH
            for (j in 0 until m) {
                if (!profile.accept(subSizes[j]) || !profile.accept(sortedSigs[j].hashCode())) {
                    return RefineStatus.MISMATCH
                }
            }
        }

        // If the clean subcell is not the largest (only possible when len < 2 * d), collect its vertices
        // explicitly so every non-`big` bucket has a complete list for O(sum_{j != big} |S_j|) placement.
        if (cleanSig != null && sortedSigs[big] != cleanSig) {
            val cleanBucket = buckets.getValue(cleanSig)
            for (k in oldStart until oldStart + len) {
                val g = lab[k]
                if (vertexStamp[g] != stamp) cleanBucket.add(g)
            }
        }

        val subStarts = IntArray(m)
        var cursor = oldStart
        for (j in 0 until m) {
            subStarts[j] = cursor
            cursor += subSizes[j]
        }
        for (j in 0 until m) {
            if (j == big) continue
            val members = buckets.getValue(sortedSigs[j])
            var slot = subStarts[j]
            for (i in 0 until members.size) {
                swapLab(pos[members[i]], slot++)
            }
        }

        val firstNew = numCells
        cellStart[cid] = subStarts[big]
        cellLen[cid] = subSizes[big]
        for (j in 0 until m) {
            if (j == big) continue
            val newCid = numCells++
            val s = subStarts[j]
            val size = subSizes[j]
            cellStart[newCid] = s
            cellLen[newCid] = size
            for (k in s until s + size) {
                val g = lab[k]
                cellOf[g] = newCid
                if (onlyComp < 0 || compOf!![g] == onlyComp) {
                    changedVertices.add(g)
                }
            }
        }
        if (recordTrail) {
            recordSplit(cid, oldStart, len, firstNew, m - 1)
        }
        return RefineStatus.EQUITABLE
    }

    private fun findCleanVertex(start: Int, len: Int): Int {
        for (k in start until start + len) {
            val g = lab[k]
            if (vertexStamp[g] != stamp) return g
        }
        error("Expected at least one clean vertex in partially dirty cell")
    }

    private fun computePortSignature(g: Int, oldColour: Int): RefineKey = when {
        g < nInt -> portSignature(problem, incidence.ints[g], g, SPACE_INT, intMap, mapping, oldColour)
        g < discreteCount -> portSignature(
            problem, incidence.bools[g - nInt], g - nInt, SPACE_BOOL, boolMap, mapping, oldColour,
        )
        else -> portSignature(
            problem, incidence.reals[g - discreteCount], g - discreteCount, SPACE_REAL, realMap, mapping, oldColour,
        )
    }

    private fun commitChangedMaps() {
        for (i in 0 until changedVertices.size) {
            val g = changedVertices[i]
            setMap(g, cellOf[g])
        }
    }

    private fun setMap(g: Int, colour: Int) {
        when {
            g < nInt -> intMap[g] = colour
            g < discreteCount -> boolMap[g - nInt] = colour
            else -> realMap[g - discreteCount] = colour
        }
    }

    private fun swapLab(i: Int, j: Int) {
        if (i == j) return
        val gi = lab[i]
        val gj = lab[j]
        lab[i] = gj
        lab[j] = gi
        pos[gj] = i
        pos[gi] = j
    }

    private fun recordSplit(oldCid: Int, oldStart: Int, oldLen: Int, firstNew: Int, newCount: Int) {
        trailOldCid.add(oldCid)
        trailOldStart.add(oldStart)
        trailOldLen.add(oldLen)
        trailFirstNew.add(firstNew)
        trailNewCount.add(newCount)
    }

    private fun nextStamp(): Int {
        if (stamp == Int.MAX_VALUE) {
            factorStamp.fill(0)
            vertexStamp.fill(0)
            cellStamp.fill(0)
            stamp = 0
        }
        return ++stamp
    }

    companion object {
        @Suppress("LongParameterList")
        fun equitable(
            problem: Problem,
            seedInt: Array<RefineKey>,
            seedBool: Array<RefineKey>,
            seedReal: Array<RefineKey> = emptyArray(),
            cancellation: ExecutionControl = ExecutionControl.Never,
            incidence: SymmetryIncidence = checkNotNull(SymmetryIncidence.build(problem)),
        ): RefinementPartition? {
            require(incidence.problem === problem)
            val partition = fromSeeds(problem, seedInt, seedBool, seedReal, incidence)
            if (partition.totalVars == 0) return partition
            if (partition.numCells == partition.totalVars) {
                cancellation.charge(partition.totalVars.toLong())
                return if (cancellation()) null else partition
            }
            return if (partition.refineInitial(cancellation)) partition else null
        }

        private fun fromSeeds(
            problem: Problem,
            seedInt: Array<RefineKey>,
            seedBool: Array<RefineKey>,
            seedReal: Array<RefineKey>,
            incidence: SymmetryIncidence,
        ): RefinementPartition {
            val nInt = incidence.nInt
            val nBool = incidence.nBool
            val nReal = incidence.nReal
            val discreteCount = incidence.discreteCount
            val totalVars = incidence.totalVars
            val grouped = HashMap<RefineKey, IntArrayList>()
            for (v in 0 until nInt) grouped.getOrPut(seedInt[v]) { IntArrayList() }.add(v)
            for (v in 0 until nBool) grouped.getOrPut(seedBool[v]) { IntArrayList() }.add(nInt + v)
            for (r in 0 until nReal) grouped.getOrPut(seedReal[r]) { IntArrayList() }.add(discreteCount + r)

            val lab = IntArray(totalVars)
            val pos = IntArray(totalVars)
            val cellOf = IntArray(totalVars)
            val cellStart = IntArray(totalVars)
            val cellLen = IntArray(totalVars)
            val intMap = IntArray(nInt)
            val boolMap = IntArray(nBool)
            val realMap = IntArray(nReal)

            var cellId = 0
            var cursor = 0
            for (seed in grouped.keys.sorted()) {
                val members = grouped.getValue(seed)
                cellStart[cellId] = cursor
                cellLen[cellId] = members.size
                for (i in 0 until members.size) {
                    val g = members[i]
                    lab[cursor] = g
                    pos[g] = cursor
                    cellOf[g] = cellId
                    when {
                        g < nInt -> intMap[g] = cellId
                        g < discreteCount -> boolMap[g - nInt] = cellId
                        else -> realMap[g - discreteCount] = cellId
                    }
                    cursor++
                }
                cellId++
            }
            return RefinementPartition(
                problem = problem,
                incidence = incidence,
                lab = lab,
                pos = pos,
                cellOf = cellOf,
                cellStart = cellStart,
                cellLen = cellLen,
                intMap = intMap,
                boolMap = boolMap,
                realMap = realMap,
                numCells = cellId,
            )
        }
    }
}

// Weisfeiler–Leman refinement to an equitable partition over bool, int and real coordinates, shared by candidate
// seeding and the individualization–refinement generator search. Colours are assigned in canonical order.
@Suppress("LongParameterList")
internal fun equitablePartition(
    problem: Problem,
    seedInt: Array<RefineKey>,
    seedBool: Array<RefineKey>,
    seedReal: Array<RefineKey> = emptyArray(),
    cancellation: ExecutionControl = ExecutionControl.Never,
    incidence: SymmetryIncidence = checkNotNull(SymmetryIncidence.build(problem)),
): PartitionColours {
    val partition = RefinementPartition.equitable(problem, seedInt, seedBool, seedReal, cancellation, incidence)
    if (partition != null) return partition.toColours()
    return PartitionColours(
        IntArray(problem.numIntVars),
        IntArray(problem.numBoolVars),
        IntArray(problem.numRealVars),
    )
}

// `oldColour` plus the sorted incident factor-key hashes with `v` remapped to `WL_FOCAL`. One hash word per
// port rather than the full `StructuralKey` keeps large keys (a table's tuples) cheap; a collision only
// coarsens the partition, and every candidate is verified, so it never admits a false symmetry.
@Suppress("LongParameterList")
private fun portSignature(
    problem: Problem,
    incident: IntArrayList,
    v: Int,
    space: Long,
    spaceMap: IntArray,
    mapping: VarRemap,
    oldColour: Int,
): RefineKey {
    val portHashes = LongArray(incident.size)
    var n = 0
    incident.forEach { fi ->
        val saved = spaceMap[v]
        spaceMap[v] = WL_FOCAL
        portHashes[n++] = problem.factors[fi].remapStructuralHash(mapping).toLong()
        spaceMap[v] = saved
    }
    portHashes.sort()
    // space | SIG_PORT | oldColour | port count | each port's key hash, in canonical order.
    val words = LongArray(4 + portHashes.size)
    words[0] = space
    words[1] = SIG_PORT
    words[2] = oldColour.toLong()
    words[3] = portHashes.size.toLong()
    portHashes.copyInto(words, 4)
    return RefineKey(words)
}

// `compareTo` is the canonical order colour ids are assigned in.
internal class RefineKey(private val words: LongArray) : Comparable<RefineKey> {
    fun withCoefficient(coefficient: Long?): RefineKey =
        if (coefficient == null) this else RefineKey(words + coefficient)

    fun withRealCoefficient(coefficient: Double?): RefineKey =
        if (coefficient == null) this else RefineKey(words + normalizeZeroBits(coefficient))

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
