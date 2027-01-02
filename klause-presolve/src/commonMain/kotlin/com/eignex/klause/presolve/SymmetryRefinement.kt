package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntSpan
import com.eignex.klause.ir.LinearObjectiveCoefficients
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.intdomain.AbstractIntDomain
import com.eignex.klause.ir.intdomain.BitsetDomain
import com.eignex.klause.ir.intdomain.RunsDomain
import com.eignex.klause.ir.intdomain.SurvivorsDomain
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul

// Marks the focal variable in a port signature; above any dense colour id while fitting inside packed Term and Lit
// ranges so factors that re-encode ids during remapStructuralHash never overflow.
private const val WL_FOCAL = 250_000_000

// The leading `RefineKey` word is a space tag so bool, int and real variables never share a colour (bool < int < real);
// the next word tags the seed or signature shape so distinct shapes never collide.
private const val SPACE_BOOL = 0L
private const val SPACE_INT = 1L
private const val SPACE_REAL = 2L
private const val SEED_DOMAIN = 0L
private const val SEED_OBJECTIVE = 1L
private const val SEED_BOOL = 2L
private const val SIG_PORT = 4L
private const val SEED_OPEN_RANGE = 6L
private const val SEED_BOOL_FIXED = 7L
private const val SEED_REAL_RANGE = 9L
private const val PROFILE_ROUND_END = -1

internal fun Factor.symmetryDegree(): Long =
    if (this is Clause) structuralKeyWeight.toLong() else intVars.size.toLong() + boolVars.size + variables.reals.size

internal fun Factor.symmetryKeyWeight(degree: Long = symmetryDegree()): Long =
    if (this is Clause) degree else maxOf(structuralKeyWeight.toLong(), degree)

// Clauses hash small literal arrays directly; non-clausal factors (Linear, AllDifferent, tables, etc.) allocate
// and sort term buffers or materialize structural keys inside remapStructuralHash and charge full key weight.
internal fun Factor.symmetryPortHashWeight(): Long =
    if (this is Clause) SYMMETRY_PORT_HASH_WORK_WEIGHT else SYMMETRY_KEY_WORK_WEIGHT

private inline fun Factor.forEachCacheablePort(action: (space: Long, localVar: Int, portKey: Long) -> Unit): Boolean {
    when (this) {
        is Linear -> if (reification == Linear.Reification.NONE && boolLits.isEmpty()) {
            when (val s = storage) {
                is LinearStorage.Int64 -> {
                    for (i in vars.indices) action(SPACE_INT, vars[i], s.coefficients.at(i))
                    for (i in realVars.indices) action(SPACE_REAL, realVars[i], s.coefficients.at(vars.size + i))
                    return true
                }
                is LinearStorage.Float64 -> {
                    for (i in vars.indices) action(SPACE_INT, vars[i], normalizeZeroBits(s.discreteCoefficients.at(i)))
                    for (i in realVars.indices) {
                        action(SPACE_REAL, realVars[i], normalizeZeroBits(s.realCoefficients.at(i)))
                    }
                    return true
                }
                else -> Unit
            }
        }
        is Clause, is Cardinality -> {
            val lits = if (this is Clause) literals else (this as Cardinality).literals
            for (lit in lits) action(SPACE_BOOL, Lit.variable(lit), if (Lit.isPositive(lit)) 1L else 0L)
            return true
        }
        else -> Unit
    }
    return false
}

// Cacheable factors reuse portHashCache per distinct (space, portKey) and pay 1 work per hit;
// non-cacheable factors hash every incident port.
@Suppress("ReturnCount")
internal fun Factor.symmetryPortHashRoundWork(remainingCap: Long): Long {
    val d = symmetryDegree()
    if (d == 0L) return 0L
    val perMiss = saturatedMul(symmetryKeyWeight(d), symmetryPortHashWeight())
    val minWork = saturatedAdd(perMiss, d - 1L)
    if (d == 1L || minWork > remainingCap) return minWork
    fun work(misses: Long): Long = saturatedAdd(saturatedMul(misses, perMiss), d - misses)
    val missLimit = minOf(d, (remainingCap - d) / (perMiss - 1L) + 1L)
    var total = 0L
    var curSpace = -1L
    var first = 0L
    var seen: LongHashSet? = null
    val cacheable = forEachCacheablePort { space, _, key ->
        if (space != curSpace) {
            if (curSpace >= 0L) total += seen?.size ?: 1
            curSpace = space
            first = key
            seen = null
        } else if (key != first) {
            if (space == SPACE_BOOL) return work(2L)
            val set = seen ?: LongHashSet().also {
                it.add(first)
                seen = it
            }
            set.add(key)
        }
        if (total + (seen?.size ?: 1) >= missLimit) return work(missLimit)
    }
    val distinct = if (curSpace >= 0L) total + (seen?.size ?: 1) else 0L
    return work(if (cacheable) minOf(distinct, d) else d)
}

// The columns that no symmetry may move, because an objective or no live factor reads them.
internal class HeldColumns(val ints: Set<Int>, val bools: Set<Int>, val reals: Set<Int>)

// The values the matrix leaves each column that a live factor reads.
internal class SymmetryColumns(private val matrix: PresolveMatrix) {
    private val columns = matrix.columns
    private val readInts = BooleanArray(matrix.numIntVars) { matrix.occurrences.intDegree(it) > 0 }
    private val readBools = BooleanArray(matrix.numBoolVars) { matrix.occurrences.boolDegree(it) > 0 }
    private val readReals = BooleanArray(matrix.numRealVars) { matrix.occurrences.realDegree(it) > 0 }

    fun active(v: Int): Boolean = readInts[v]

    // Null when `v` has an open side or is unread.
    fun finite(v: Int): IntDomain? = if (readInts[v]) columns.closedIntDomainOrNull(v) else null

    fun contains(v: Int, value: Long): Boolean = readInts[v] && !columns.isIntValueExcluded(v, value)

    fun held(ints: Set<Int>, bools: Set<Int>, reals: Set<Int>): HeldColumns = HeldColumns(
        ints + readInts.indices.filter { !readInts[it] },
        bools + readBools.indices.filter { !readBools[it] },
        reals + readReals.indices.filter { !readReals[it] },
    )

    // One seed per vertex of [SymmetryIncidence]. Two of them are equal exactly when their columns admit the same
    // values at the same cost, and a held column shares its seed with no other. Returns null when stopped.
    fun seeds(
        held: HeldColumns,
        cancellation: PresolveScan,
        objective: LinearObjectiveCoefficients? = null,
    ): Array<RefineKey>? {
        val discreteCount = matrix.numIntVars + matrix.numBoolVars
        val total = discreteCount + matrix.numRealVars
        val out = arrayOfNulls<RefineKey>(total)
        for (g in 0 until total) {
            val key = if ((g and SYMMETRY_SCAN_POLL_MASK) == 0 && cancellation()) {
                null
            } else {
                vertexSeed(g, discreteCount, held, objective, cancellation)
            } ?: return null
            out[g] = key
        }
        return if (cancellation()) null else out.requireNoNulls()
    }

    private fun vertexSeed(
        g: Int,
        discreteCount: Int,
        held: HeldColumns,
        objective: LinearObjectiveCoefficients?,
        cancellation: PresolveScan,
    ): RefineKey? = when {
        g < matrix.numIntVars -> if (g in held.ints) {
            cancellation.charge(1L)
            objectiveSeed(SPACE_INT, g)
        } else {
            intSeed(g, cancellation)?.withCoefficient(objective?.intCoefficientValues?.getOrElse(g) { 0L })
        }
        g < discreteCount -> {
            cancellation.charge(1L)
            val v = g - matrix.numIntVars
            if (v in held.bools) {
                objectiveSeed(SPACE_BOOL, v)
            } else {
                boolSeed(v).withCoefficient(objective?.boolWeightValues?.getOrElse(v) { 0L })
            }
        }
        else -> {
            cancellation.charge(1L)
            val r = g - discreteCount
            val coefficient = objective?.realCoefficientValues?.getOrElse(r) { 0.0 }
            if (r in held.reals || coefficient?.isFinite() == false) {
                objectiveSeed(SPACE_REAL, r)
            } else {
                realSeed(r).withRealCoefficient(coefficient)
            }
        }
    }

    private fun intSeed(v: Int, cancellation: PresolveScan): RefineKey? {
        columns.closedIntDomainOrNull(v)?.let { return domainSeed(it, cancellation) }
        cancellation.charge(1L)
        return RefineKey(
            longArrayOf(
                SPACE_INT,
                SEED_OPEN_RANGE,
                if (columns.hasIntLower(v)) 1L else 0L,
                if (columns.hasIntLower(v)) columns.intLower(v) else 0L,
                if (columns.hasIntUpper(v)) 1L else 0L,
                if (columns.hasIntUpper(v)) columns.intUpper(v) else 0L,
            ),
        )
    }

    // No factor may read a fixed Boolean any more, so only its seed keeps it from being swapped with a free or
    // oppositely fixed one.
    private fun boolSeed(v: Int): RefineKey {
        val value = columns.boolValueOrNull(v) ?: return FREE_BOOL_SEED
        return RefineKey(longArrayOf(SPACE_BOOL, SEED_BOOL_FIXED, if (value) 1L else 0L))
    }

    private fun realSeed(r: Int): RefineKey {
        val lo = columns.realLower(r)
        val hi = columns.realUpper(r)
        if (lo.isNaN() || hi.isNaN()) return objectiveSeed(SPACE_REAL, r)
        return RefineKey(longArrayOf(SPACE_REAL, SEED_REAL_RANGE, normalizeZeroBits(lo), normalizeZeroBits(hi)))
    }
}

private val FREE_BOOL_SEED = RefineKey(longArrayOf(SPACE_BOOL, SEED_BOOL))

private fun normalizeZeroBits(value: Double): Long = (if (value == 0.0) 0.0 else value).toRawBits()

// Only variables with the same domain (bounds and holes) can group. Encodes the canonical maximal
// value runs `(start, end)` so cost and memory follow the run count rather than the gap width.
private fun domainSeed(d: IntDomain, cancellation: PresolveScan): RefineKey? = when {
    d.holeCount == 0L -> {
        cancellation.charge(1L)
        RefineKey(longArrayOf(SPACE_INT, SEED_DOMAIN, 1L, d.min, d.max))
    }
    d is AbstractIntDomain -> abstractDomainSeed(d, cancellation)
    else -> fallbackDomainSeed(d, cancellation)
}

private fun abstractDomainSeed(d: AbstractIntDomain, cancellation: PresolveScan): RefineKey? {
    val work = when (d) {
        is RunsDomain -> d.storedEndpointCount.toLong()
        is BitsetDomain -> d.storedWordCount.toLong()
        is SurvivorsDomain -> d.size.toLong()
        else -> 1L
    }
    if (cancellation()) return null
    val runs = LongArrayList(if (d is RunsDomain) d.storedEndpointCount else 0)
    var runIndex = 0
    var charged = 0L
    val completed = d.forEachRunWhile { lo, hi ->
        if ((runIndex and SYMMETRY_SCAN_POLL_MASK) == 0) {
            val due = minOf(work, (runIndex shl 1).toLong()) - charged
            if (due > 0L) {
                cancellation.charge(due)
                charged += due
            }
            if (cancellation()) return@forEachRunWhile false
        }
        runs.add(lo)
        runs.add(hi)
        runIndex++
        true
    }
    val remaining = (if (completed) work else minOf(work, (runIndex shl 1).toLong())) - charged
    if (remaining > 0L) cancellation.charge(remaining)
    return if (completed && !cancellation()) runsRefineKey(runs) else null
}

private fun fallbackDomainSeed(d: IntDomain, cancellation: PresolveScan): RefineKey? {
    val survivors = d.spanOrNull()
    return if (survivors != null && survivors.size.toLong() <= d.holeCount) {
        survivorFallbackSeed(survivors, cancellation)
    } else {
        holeFallbackSeed(d, cancellation)
    }
}

private fun survivorFallbackSeed(survivors: IntSpan, cancellation: PresolveScan): RefineKey? {
    val work = survivors.size.toLong()
    if (cancellation()) return null
    val runs = LongArrayList()
    var runLo = survivors.valueAt(0)
    var runHi = runLo
    var charged = 0L
    for (i in 1 until survivors.size) {
        if ((i and SYMMETRY_SCAN_POLL_MASK) == 0) {
            val due = i.toLong() - charged
            if (due > 0L) {
                cancellation.charge(due)
                charged += due
            }
            if (cancellation()) return null
        }
        val value = survivors.valueAt(i)
        if (value == runHi + 1L) {
            runHi = value
        } else {
            runs.add(runLo)
            runs.add(runHi)
            runLo = value
            runHi = value
        }
    }
    if (work > charged) cancellation.charge(work - charged)
    if (cancellation()) return null
    runs.add(runLo)
    runs.add(runHi)
    return runsRefineKey(runs)
}

private fun holeFallbackSeed(d: IntDomain, cancellation: PresolveScan): RefineKey? {
    if (cancellation()) return null
    val runs = LongArrayList()
    var runLo = d.min
    var visited = 0L
    var charged = 0L
    var stopped = false
    d.forEachHole { hole ->
        if (stopped) return@forEachHole
        if ((visited and SYMMETRY_SCAN_POLL_MASK.toLong()) == 0L) {
            val due = visited - charged
            if (due > 0L) {
                cancellation.charge(due)
                charged += due
            }
            if (cancellation()) {
                stopped = true
                return@forEachHole
            }
        }
        if (hole > runLo) {
            runs.add(runLo)
            runs.add(hole - 1L)
        }
        runLo = hole + 1L
        visited++
    }
    if (visited > charged) cancellation.charge(visited - charged)
    return if (stopped || cancellation()) {
        null
    } else {
        runs.add(runLo)
        runs.add(d.max)
        runsRefineKey(runs)
    }
}

private fun runsRefineKey(runs: LongArrayList): RefineKey {
    val words = LongArray(3 + runs.size)
    words[0] = SPACE_INT
    words[1] = SEED_DOMAIN
    words[2] = (runs.size ushr 1).toLong()
    for (i in 0 until runs.size) words[3 + i] = runs[i]
    return RefineKey(words)
}

// Each protected variable is its own colour.
private fun objectiveSeed(space: Long, v: Int): RefineKey = RefineKey(longArrayOf(space, SEED_OBJECTIVE, v.toLong()))

internal class SymmetryComponents(
    val compOf: IntArray,
    val compVars: Array<IntArray>,
    val compFactorCounts: IntArray,
)

// The factors that read each column. A column is one vertex, numbered integers first, then Booleans, then reals.
internal class SymmetryIncidence private constructor(val problem: Problem) {
    val nInt: Int = problem.numIntVars
    val nBool: Int = problem.numBoolVars
    val nReal: Int = problem.numRealVars
    val discreteCount: Int = nInt + nBool
    val totalVars: Int = discreteCount + nReal

    val incident = Array(totalVars) { IntArrayList() }

    // Parallel per-arc port key for symmetric factors whose remapStructuralHash depends only on (oldColour, portKey)
    // within one variable space (plain Linear Int64/Float64 without boolLits, Clause, Cardinality).
    val incidentPortKey = Array(totalVars) { LongArrayList() }
    val factorPortWork = LongArray(problem.factors.size)
    val factorCacheable = BooleanArray(problem.factors.size)

    // A variable's signature rehashes every incident factor whole, weighted by each factor's port-hash cost.
    val portWork = LongArray(totalVars)
    var arcs = 0
        private set

    inline fun forEachVertex(factor: Factor, action: (Int) -> Unit) {
        for (v in factor.intVars) action(v)
        for (v in factor.boolVars) action(nInt + v)
        for (r in factor.variables.reals) action(discreteCount + r)
    }

    private inline fun forEachVertexWithPortKey(factor: Factor, action: (vertex: Int, portKey: Long) -> Unit): Boolean {
        val cacheable = factor.forEachCacheablePort { space, v, portKey ->
            val g = if (space == SPACE_INT) v else if (space == SPACE_BOOL) nInt + v else discreteCount + v
            action(g, portKey)
        }
        if (cacheable) return true
        forEachVertex(factor) { g -> action(g, 0L) }
        return false
    }

    // Connected components over non-singleton vertices only. Singleton vertices can never split or change colour,
    // so refinement never propagates across them and every base-preserving automorphism decomposes across these blocks.
    fun nonSingletonBlocks(partition: RefinementPartition): SymmetryComponents {
        val ds = IntDisjointSet(totalVars)
        val anchors = IntArray(problem.factors.size) { -1 }
        for ((fi, factor) in problem.factors.withIndex()) {
            var anchor = -1
            forEachVertex(factor) { g ->
                if (partition.cellLen[partition.cellOf[g]] > 1) {
                    if (anchor < 0) anchor = g else ds.union(anchor, g)
                }
            }
            anchors[fi] = anchor
        }
        val compVars = ds.groups()
        val compOf = IntArray(totalVars)
        for ((cid, members) in compVars.withIndex()) for (g in members) compOf[g] = cid
        val compFactorCounts = IntArray(compVars.size)
        for (anchor in anchors) if (anchor >= 0) compFactorCounts[compOf[anchor]]++
        return SymmetryComponents(compOf, compVars.toTypedArray(), compFactorCounts)
    }

    companion object {
        fun build(problem: Problem, cancellation: ExecutionControl): SymmetryIncidence? {
            val incidence = SymmetryIncidence(problem)
            for (fi in problem.factors.indices) {
                if ((fi and SYMMETRY_SCAN_POLL_MASK) == 0 && cancellation()) return null
                val factor = problem.factors[fi]
                val factorPortWork = saturatedMul(factor.symmetryKeyWeight(), factor.symmetryPortHashWeight())
                incidence.factorPortWork[fi] = factorPortWork
                var factorArcs = 0
                var hasDuplicate = false
                val cacheable = incidence.forEachVertexWithPortKey(factor) { g, portKey ->
                    val factors = incidence.incident[g]
                    if (factors.isEmpty() || factors.last() != fi) {
                        factors.add(fi)
                        incidence.incidentPortKey[g].add(portKey)
                        incidence.portWork[g] = saturatedAdd(incidence.portWork[g], factorPortWork)
                        factorArcs++
                    } else {
                        hasDuplicate = true
                    }
                }
                incidence.factorCacheable[fi] = cacheable && !hasDuplicate
                incidence.arcs += factorArcs
                cancellation.charge(1L + factorArcs)
            }
            return if (cancellation()) null else incidence
        }
    }
}

// A value for every vertex, which [remap] reads as the columns' new ids.
internal class VertexImages(private val incidence: SymmetryIncidence) {
    val ints = IntArray(incidence.nInt) { it }
    val bools = IntArray(incidence.nBool) { it }
    private val reals = IntArray(incidence.nReal) { it }
    val remap = VarRemap.borrowed(bools, ints, reals)

    operator fun get(g: Int): Int = when {
        g < incidence.nInt -> ints[g]
        g < incidence.discreteCount -> bools[g - incidence.nInt]
        else -> reals[g - incidence.discreteCount]
    }

    operator fun set(g: Int, value: Int) {
        when {
            g < incidence.nInt -> ints[g] = value
            g < incidence.discreteCount -> bools[g - incidence.nInt] = value
            else -> reals[g - incidence.discreteCount] = value
        }
    }

    // Sends the column of [from] to the column of [to], a vertex of the same space.
    fun send(from: Int, to: Int) {
        this[from] = when {
            from < incidence.nInt -> to
            from < incidence.discreteCount -> to - incidence.nInt
            else -> to - incidence.discreteCount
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
@Suppress("TooManyFunctions")
internal class RefinementPartition private constructor(
    private val incidence: SymmetryIncidence,
    seeds: Array<RefineKey>,
) {
    private val problem = incidence.problem
    private val totalVars = incidence.totalVars
    private val lab = IntArray(totalVars)
    private val pos = IntArray(totalVars)
    private val colours = VertexImages(incidence)
    val cellOf = IntArray(totalVars)
    val cellStart = IntArray(totalVars)
    val cellLen = IntArray(totalVars)
    var numCells = 0
        private set

    private val factorMarks = GenerationMarks(problem.factors.size)
    private val vertexMarks = GenerationMarks(totalVars)
    private val cellMarks = GenerationMarks(totalVars)
    private val dirtyFactors = IntArrayList()
    private val dirtyCells = IntArrayList()
    private val dirtyCellMembers = arrayOfNulls<IntArrayList>(totalVars)
    private val changedVertices = IntArrayList()
    private val portHashCache = arrayOfNulls<MutableLongIntMap>(problem.factors.size)
    private val touchedCacheFactors = IntArrayList()

    private val trailOldCid = IntArrayList()
    private val trailOldStart = IntArrayList()
    private val trailOldLen = IntArrayList()
    private val trailFirstNew = IntArrayList()
    private val trailNewCount = IntArrayList()

    init {
        val grouped = HashMap<RefineKey, IntArrayList>()
        for (g in 0 until totalVars) grouped.getOrPut(seeds[g]) { IntArrayList() }.add(g)
        var cursor = 0
        for (seed in grouped.keys.sorted()) {
            val members = grouped.getValue(seed)
            cellStart[numCells] = cursor
            cellLen[numCells] = members.size
            for (i in 0 until members.size) {
                val g = members[i]
                lab[cursor] = g
                pos[g] = cursor++
                cellOf[g] = numCells
                colours[g] = numCells
            }
            numCells++
        }
    }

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
                    colours[g] = oldCid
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
        colours[g] = newCid
        recordSplit(cid, oldStart, len, newCid, 1)
        changedVertices.clear()
        changedVertices.add(g)
        return newCid
    }

    // The cells of two or more free discrete vertices, which alone can hold interchangeable columns.
    fun discreteCells(held: HeldColumns): List<IntArray> {
        val cells = MutableIntObjectMap<IntArrayList>()
        for (g in 0 until incidence.discreteCount) {
            val free = if (g < incidence.nInt) g !in held.ints else g - incidence.nInt !in held.bools
            if (free) cells.getOrPut(cellOf[g]) { IntArrayList() }.add(g)
        }
        val out = ArrayList<IntArray>()
        cells.forEach { _, members -> if (members.size >= 2) out.add(members.toIntArray()) }
        return out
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
            if (splitDirtyCell(cid, members, cancellation) != RefineStatus.EQUITABLE) return false
        }
        commitChangedMaps()
        return refine(cancellation) == RefineStatus.EQUITABLE
    }

    @Suppress("ReturnCount")
    fun refine(
        cancellation: ExecutionControl,
        profile: SplitProfile? = null,
        onlyComp: Int = -1,
        compOf: IntArray? = null,
    ): RefineStatus {
        while (changedVertices.size > 0) {
            if (cancellation()) return RefineStatus.CANCELLED
            if (!collectDirtyFactors(cancellation)) return RefineStatus.CANCELLED
            if (!collectDirtyCells(cancellation)) return RefineStatus.CANCELLED
            changedVertices.clear()
            if (dirtyCells.isEmpty()) break
            dirtyCells.sortByIntKey { cellStart[it] }
            // Keep the colour map frozen for the whole round so every clean vertex in a dirty cell still
            // shares the exact previous-round port signature before new subcell colours take effect.
            for (i in 0 until dirtyCells.size) {
                val cid = dirtyCells[i]
                val status = splitDirtyCell(cid, dirtyCellMembers[cid]!!, cancellation, profile, onlyComp, compOf)
                if (status != RefineStatus.EQUITABLE) return status
            }
            commitChangedMaps()
        }
        if (profile != null && !profile.accept(PROFILE_ROUND_END)) return RefineStatus.MISMATCH
        return RefineStatus.EQUITABLE
    }

    private fun collectDirtyFactors(cancellation: ExecutionControl): Boolean {
        factorMarks.clear()
        dirtyFactors.clear()
        for (i in 0 until changedVertices.size) {
            if ((i and SYMMETRY_SCAN_POLL_MASK) == 0 && cancellation()) return false
            val u = changedVertices[i]
            val inc = incidence.incident[u]
            cancellation.charge(1L + inc.size.toLong())
            inc.forEach { fi ->
                if (factorMarks.add(fi)) dirtyFactors.add(fi)
            }
        }
        return true
    }

    private fun collectDirtyCells(cancellation: ExecutionControl): Boolean {
        vertexMarks.clear()
        cellMarks.clear()
        dirtyCells.clear()
        for (i in 0 until dirtyFactors.size) {
            if ((i and SYMMETRY_SCAN_POLL_MASK) == 0 && cancellation()) return false
            val factor = problem.factors[dirtyFactors[i]]
            cancellation.charge(1L + factor.symmetryDegree())
            incidence.forEachVertex(factor) { markDirtyVertex(it) }
        }
        return true
    }

    private fun markDirtyVertex(w: Int) {
        val cid = cellOf[w]
        if (cellLen[cid] <= 1 || !vertexMarks.add(w)) return
        if (cellMarks.add(cid)) {
            dirtyCells.add(cid)
            (dirtyCellMembers[cid] ?: IntArrayList().also { dirtyCellMembers[cid] = it }).clear()
        }
        dirtyCellMembers[cid]!!.add(w)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun splitDirtyCell(
        cid: Int,
        dirty: IntArrayList,
        cancellation: ExecutionControl,
        profile: SplitProfile? = null,
        onlyComp: Int = -1,
        compOf: IntArray? = null,
    ): RefineStatus {
        val oldStart = cellStart[cid]
        val len = cellLen[cid]
        val d = dirty.size
        val allDirty = d == len
        val dirtySigs = arrayOfNulls<RefineKey>(d)
        val cleanSig: RefineKey?
        try {
            for (i in 0 until d) {
                val w = dirty[i]
                dirtySigs[i] = portSignature(w, cid, cancellation) ?: return RefineStatus.CANCELLED
            }

            cleanSig = if (allDirty) {
                null
            } else {
                val sig = portSignature(findCleanVertex(oldStart, len), cid, cancellation)
                    ?: return RefineStatus.CANCELLED
                if ((0 until d).all { dirtySigs[it] == sig }) return RefineStatus.EQUITABLE
                sig
            }
        } finally {
            clearPortHashCache()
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
                if (g !in vertexMarks) cleanBucket.add(g)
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
        recordSplit(cid, oldStart, len, firstNew, m - 1)
        return RefineStatus.EQUITABLE
    }

    private fun findCleanVertex(start: Int, len: Int): Int {
        for (k in start until start + len) {
            val g = lab[k]
            if (g !in vertexMarks) return g
        }
        error("Expected at least one clean vertex in partially dirty cell")
    }

    private fun clearPortHashCache() {
        for (i in 0 until touchedCacheFactors.size) {
            portHashCache[touchedCacheFactors[i]]?.clear()
        }
        touchedCacheFactors.clear()
    }

    // `oldColour` plus the sorted incident factor-key hashes with `g` remapped to `WL_FOCAL`. One hash word per
    // port rather than the full `StructuralKey` keeps large keys (a table's tuples) cheap; a collision only
    // coarsens the partition, and every candidate is verified, so it never admits a false symmetry. Within one
    // `splitDirtyCell` call, every vertex shares `oldColour` and variable space, so a cacheable symmetric factor
    // produces the identical hash for every member with the same `portKey` (coefficient / literal polarity).
    private fun portSignature(g: Int, oldColour: Int, cancellation: ExecutionControl): RefineKey? {
        if (cancellation.stoppedAfter()) return null
        val incident = incidence.incident[g]
        val portKeys = incidence.incidentPortKey[g]
        // space | SIG_PORT | oldColour | port count | each port's key hash, in canonical order.
        val portStart = 4
        val words = LongArray(portStart + incident.size)
        val saved = colours[g]
        colours[g] = WL_FOCAL
        try {
            for (i in 0 until incident.size) {
                val fi = incident[i]
                val key = portKeys[i]
                val existing = portHashCache[fi]
                if (existing != null && existing.containsKey(key)) {
                    if (cancellation.stoppedAfter()) return null
                    words[portStart + i] = existing.getOrDefault(key, 0).toLong()
                    continue
                }
                if (cancellation.stoppedAfter(incidence.factorPortWork[fi])) return null
                val h = problem.factors[fi].remapStructuralHash(colours.remap)
                if (incidence.factorCacheable[fi]) {
                    val map = existing ?: MutableLongIntMap().also { portHashCache[fi] = it }
                    if (map.isEmpty()) touchedCacheFactors.add(fi)
                    map.put(key, h)
                }
                words[portStart + i] = h.toLong()
            }
        } finally {
            colours[g] = saved
        }
        words.sort(fromIndex = portStart)
        words[0] = when {
            g < incidence.nInt -> SPACE_INT
            g < incidence.discreteCount -> SPACE_BOOL
            else -> SPACE_REAL
        }
        words[1] = SIG_PORT
        words[2] = oldColour.toLong()
        words[3] = incident.size.toLong()
        return RefineKey(words)
    }

    private fun commitChangedMaps() {
        for (i in 0 until changedVertices.size) {
            val g = changedVertices[i]
            colours[g] = cellOf[g]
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

    companion object {
        // Weisfeiler-Leman refinement of the seeds to an equitable partition over every coordinate, or null when
        // stopped. Colours are assigned in canonical order.
        fun equitable(
            incidence: SymmetryIncidence,
            seeds: Array<RefineKey>,
            cancellation: ExecutionControl,
        ): RefinementPartition? {
            val partition = RefinementPartition(incidence, seeds)
            if (partition.totalVars == 0) return partition
            if (partition.numCells == partition.totalVars) {
                cancellation.charge(partition.totalVars.toLong())
                return if (cancellation()) null else partition
            }
            return if (partition.refineInitial(cancellation)) partition else null
        }
    }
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
