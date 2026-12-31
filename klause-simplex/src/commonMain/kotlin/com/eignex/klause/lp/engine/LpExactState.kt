package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

private val EMPTY_INT_ARRAY = intArrayOf()

@InternalKlauseApi
data class LpMatrixProjectionStatus(val underflows: Int, val overflows: Int)

@InternalKlauseApi
enum class LpProjectionDecline { WORK, ALLOCATION, CANCELLED }

@InternalKlauseApi
class LpProjectionStop : RuntimeException()

@InternalKlauseApi
inline fun <T : Any> unlessStopped(body: () -> T?): T? = try {
    body()
} catch (_: LpProjectionStop) {
    null
}

@InternalKlauseApi
class LpProjectionMeter(
    private var workLimit: Long = Long.MAX_VALUE,
    private val allocationLimit: Long = Long.MAX_VALUE,
    private val cancellation: ExecutionControl = ExecutionControl.Never,
) {
    var matrixWork: Long = 0L
        private set
    var vectorWork: Long = 0L
        private set
    var allocation: Long = 0L
        private set
    var decline: LpProjectionDecline? = null
        private set
    val work: Long get() = matrixWork + vectorWork

    init {
        require(workLimit >= 0L && allocationLimit >= 0L)
    }

    fun poll() {
        if (cancellation.pollStop()) stop(LpProjectionDecline.CANCELLED)
    }

    fun restrictWork(limit: Long) {
        setWorkLimit(minOf(workLimit, limit))
    }

    fun setWorkLimit(limit: Long) {
        require(limit >= 0L)
        workLimit = limit
        if (work > workLimit) throw LpProjectionStop()
    }

    fun reserveVectors(model: ExactLpModel, materialize: Boolean = true) {
        val vectors = model.m.toLong() + model.numVars + model.n
        reserve(vectors * 4L + 1L, if (materialize) vectors * 64L + 512L else 0L, matrix = false)
    }

    // Charges the leaf entries and spine references that an update of a persistent vector copies.
    fun vectorReserve(): (Int, Int) -> Unit = { leafEntries, spineRefs ->
        val entries = leafEntries.toLong() + spineRefs
        reserve(entries, entries * 8L, matrix = false)
    }

    fun reserve(work: Long, bytes: Long, matrix: Boolean) {
        if (cancellation.pollStop(work.coerceIn(1L, Int.MAX_VALUE.toLong()).toInt())) {
            stop(LpProjectionDecline.CANCELLED)
        }
        if (work < 0L || work > workLimit - this.work) stop(LpProjectionDecline.WORK)
        if (bytes < 0L || bytes > allocationLimit - allocation) stop(LpProjectionDecline.ALLOCATION)
        if (matrix) matrixWork += work else vectorWork += work
        allocation += bytes
    }

    private fun stop(reason: LpProjectionDecline): Nothing {
        decline = reason
        throw LpProjectionStop()
    }
}

@InternalKlauseApi
data class LpBoundAssertion(
    val column: Int,
    val upper: Boolean,
    val side: ExactLpSide,
    val witness: Long,
    val depth: Int,
)

@InternalKlauseApi
data class LpBoundConflict(val column: Int, val lower: LpBoundAssertion, val upper: LpBoundAssertion)

@InternalKlauseApi
data class LpExactCitedSide(val column: Int, val upper: Boolean, val side: ExactLpSide, val witness: Long?)

@InternalKlauseApi
class LpProjectedScalarChanges(val bounds: IntArray, val costs: IntArray)

@InternalKlauseApi
class LpExactState private constructor(
    val baseModel: ExactLpModel,
    private val activeAssertions: LpAssertionTrail,
    private val scopeMarks: LpScopeMarks,
    val matrixRevision: Long,
    val boundRevision: Long,
    val objectiveRevision: Long,
    val popRevision: Long,
    private val changed: IntArray,
    val rows: LpScopedRows,
    val rowRevision: Long,
    // The predecessor on the trail. When it shares the base model and rows, only columns whose assertions differ
    // are updated; rebuilding and rechecking every column per push costs more than the node on a large model.
    previous: LpExactState?,
    sharedPrefixHint: Int,
    validateScopeMarks: Boolean,
    validateChangedColumns: Boolean,
    hidingRows: ExecutionControl? = null,
) {
    constructor(
        baseModel: ExactLpModel,
        assertions: List<LpBoundAssertion> = emptyList(),
        scopes: List<Int> = emptyList(),
        matrixRevision: Long = 0L,
        boundRevision: Long = 0L,
        objectiveRevision: Long = 0L,
        popRevision: Long = 0L,
        changedColumns: List<Int> = emptyList(),
        rows: LpScopedRows = LpScopedRows.initial(baseModel.m),
        rowRevision: Long = 0L,
        previous: LpExactState? = null,
    ) : this(
        baseModel = baseModel,
        activeAssertions = if (previous != null && assertions === previous.activeAssertions) {
            previous.activeAssertions
        } else {
            LpAssertionTrail.of(assertions)
        },
        scopeMarks = LpScopeMarks.of(scopes),
        matrixRevision = matrixRevision,
        boundRevision = boundRevision,
        objectiveRevision = objectiveRevision,
        popRevision = popRevision,
        changed = if (changedColumns.isEmpty()) {
            EMPTY_INT_ARRAY
        } else {
            IntArray(changedColumns.size) { changedColumns[it] }
        },
        rows = rows,
        rowRevision = rowRevision,
        previous = previous,
        sharedPrefixHint = -1,
        validateScopeMarks = true,
        validateChangedColumns = true,
    )

    private val lower: LpColumnArray<LpBoundNode?>
    private val upper: LpColumnArray<LpBoundNode?>
    private val inconsistentColumns: IntArray
    private var cachedColumnTree: LpColumnArray<ExactLpColumn>? = null
    private var projection: LpMatrixProjection? = null
    private var projectionAttempted = false
    private var vectors: LpVectorProjection? = null
    private var ownerView: LpModel? = null
    private var inheritedVectors: LpVectorProjection? = null
    private var projectionColumns = EMPTY_INT_ARRAY
    private var projectionCosts = EMPTY_INT_ARRAY
    private var projectionObjective = false

    // Tokens identify adjacent scalar revisions without retaining a predecessor's state or cached vectors.
    private val scalarIdentity = Any()

    val boundSnapshotIdentity: Any get() = scalarIdentity
    private var scalarPredecessor: Any? = null
    private val boundPredecessor: Any?
    private val changedBounds: IntArray

    // Whether every right-hand side, cost, bound and origin projects to a finite double; null until checked.
    private var scalarsProjectable: Boolean? = null

    val assertions: List<LpBoundAssertion> get() = activeAssertions.toList()

    val assertionView: List<LpBoundAssertion> get() = activeAssertions

    internal val assertionTrail: LpAssertionTrail get() = activeAssertions
    val scopes: List<Int> get() = scopeMarks.toList()
    val changedColumns: List<Int> get() = List(changed.size) { changed[it] }
    val depth: Int get() = scopeMarks.size
    val model: ExactLpModel
    val conflict: LpBoundConflict?
    val trailStorageUnits: Long

    // Compatible descendants can retain an upper bound after popping, so only greater witnesses skip lookup.
    val assertionWitnessCeiling: Long get() = witnesses.ceiling
    private val witnesses: LpWitnessIndex

    fun containsWitness(witness: Long): Boolean =
        witness <= assertionWitnessCeiling && witnesses.contains(activeAssertions, witness)

    fun scopeMark(depth: Int): Int = scopeMarks[depth]

    internal fun scopeTrail(): LpScopeMarks = scopeMarks

    internal fun derive(
        baseModel: ExactLpModel = this.baseModel,
        assertions: LpAssertionTrail = this.activeAssertions,
        scopes: LpScopeMarks = this.scopeMarks,
        boundRevision: Long = this.boundRevision,
        objectiveRevision: Long = this.objectiveRevision,
        popRevision: Long = this.popRevision,
        changedColumns: IntArray = EMPTY_INT_ARRAY,
        matrixRevision: Long = this.matrixRevision,
        rows: LpScopedRows = this.rows,
        rowRevision: Long = this.rowRevision,
        sharedPrefixHint: Int = -1,
    ): LpExactState = LpExactState(
        baseModel = baseModel,
        activeAssertions = assertions,
        scopeMarks = scopes,
        matrixRevision = matrixRevision,
        boundRevision = boundRevision,
        objectiveRevision = objectiveRevision,
        popRevision = popRevision,
        changed = changedColumns,
        rows = rows,
        rowRevision = rowRevision,
        previous = this,
        sharedPrefixHint = sharedPrefixHint,
        validateScopeMarks = false,
        validateChangedColumns = false,
    ).also { if (matrixRevision == this.matrixRevision) it.inheritProjection(this) }

    fun withHiddenRows(rows: LpScopedRows, columns: IntArray, token: ExecutionControl): LpExactState =
        LpExactState(
            baseModel = baseModel,
            activeAssertions = activeAssertions,
            scopeMarks = scopeMarks,
            matrixRevision = matrixRevision,
            boundRevision = boundRevision + 1L,
            objectiveRevision = objectiveRevision,
            popRevision = popRevision,
            changed = columns,
            rows = rows,
            rowRevision = rowRevision + 1L,
            previous = this,
            sharedPrefixHint = activeAssertions.size,
            validateScopeMarks = false,
            validateChangedColumns = false,
            hidingRows = token,
        ).also { it.inheritProjection(this) }

    init {
        require(
            matrixRevision >= 0L && boundRevision >= 0L && objectiveRevision >= 0L &&
                popRevision >= 0L && rowRevision >= 0L,
        )
        require(rows.size == baseModel.m)
        if (validateScopeMarks) {
            require(scopeMarks.isMonotoneWithin(activeAssertions.size))
        }
        if (validateChangedColumns && changed.isNotEmpty()) {
            if (changed.size == 1) {
                require(changed[0] in 0 until baseModel.numVars)
            } else {
                val seen = IntHashSet(changed.size)
                for (column in changed) {
                    require(column in 0 until baseModel.numVars && seen.add(column))
                }
            }
        }
        val source = previous?.takeIf { it.baseModel.sharesRegion(baseModel) && it.rows === rows }
        boundPredecessor = source?.scalarIdentity
        if (hidingRows != null) {
            // The trail excludes priced and asserted logicals before hiding their rows. No surviving
            // assertion changes column or strength, and an unbounded logical cannot remain in conflict.
            val prior = requireNotNull(previous)
            changedBounds = EMPTY_INT_ARRAY
            trailStorageUnits = prior.trailStorageUnits
            witnesses = prior.witnesses.withLiveCeiling(activeAssertions)
            var lo = prior.lower
            var hi = prior.upper
            var tree = prior.cachedColumnTree ?: LpColumnArray.build(baseModel.numVars) {
                hidingRows.pollRowEdit()
                prior.model.column(it)
            }
            for (column in changed) {
                hidingRows.pollRowEdit()
                lo = lo.with(column, null)
                hi = hi.with(column, null)
                tree = tree.with(column, buildColumn(column, null, null))
            }
            lower = lo
            upper = hi
            cachedColumnTree = tree
            model = prior.model.withHiddenRows(tree, changed, hidingRows)
            inconsistentColumns = prior.remainingConflicts(rows, hidingRows)
        } else if (source == null) {
            changedBounds = EMPTY_INT_ARRAY
            var storage = scopeMarks.size.toLong()
            for (i in 0 until activeAssertions.size) storage += activeAssertions[i].storageUnits()
            trailStorageUnits = storage
            validateRows()
            witnesses = validateAssertions(0, null)
            val numVars = baseModel.numVars
            val lowerBuf = arrayOfNulls<LpBoundNode?>(numVars)
            val upperBuf = arrayOfNulls<LpBoundNode?>(numVars)
            for (j in 0 until numVars) seedDeclaredInto(j, previous, lowerBuf, upperBuf)
            for (index in 0 until activeAssertions.size) {
                val assertion = activeAssertions[index]
                if (assertion.upper) {
                    upperBuf[assertion.column] = upperBuf[assertion.column].tighten(assertion, index)
                } else {
                    lowerBuf[assertion.column] = lowerBuf[assertion.column].tighten(assertion, index)
                }
            }
            lower = LpColumnArray.build(numVars) { lowerBuf[it] }
            upper = LpColumnArray.build(numVars) { upperBuf[it] }
            val built = buildFullModel(lowerBuf, upperBuf)
            model = built.model
            cachedColumnTree = built.columnTree
            inconsistentColumns = built.inconsistent
        } else {
            if (source.baseModel.objective !== baseModel.objective) validateRowCosts()
            val shared = if (sharedPrefixHint >= 0) {
                sharedPrefixHint
            } else {
                activeAssertions.sharedPrefix(source.activeAssertions)
            }
            var storage = source.trailStorageUnits - source.scopeMarks.size + scopeMarks.size
            for (index in shared until source.activeAssertions.size) {
                storage -= source.activeAssertions[index].storageUnits()
            }
            for (index in shared until activeAssertions.size) storage += activeAssertions[index].storageUnits()
            trailStorageUnits = storage
            witnesses = validateAssertions(shared, source)
            val removedCount = source.activeAssertions.size - shared
            val addedCount = activeAssertions.size - shared
            if (removedCount == 0 && addedCount == 0) {
                changedBounds = EMPTY_INT_ARRAY
                lower = source.lower
                upper = source.upper
                cachedColumnTree = source.cachedColumnTree
                model = withBaseObjective(source.model)
                inconsistentColumns = source.inconsistentColumns
                deriveVectors(source, EMPTY_INT_ARRAY)
            } else if (removedCount == 0 && addedCount == 1) {
                val assertion = activeAssertions[shared]
                val col = assertion.column
                val oldNode = if (assertion.upper) source.upper[col] else source.lower[col]
                val newNode = oldNode.tighten(assertion, shared)
                if (newNode === oldNode) {
                    changedBounds = EMPTY_INT_ARRAY
                    lower = source.lower
                    upper = source.upper
                    cachedColumnTree = source.cachedColumnTree
                    model = withBaseObjective(source.model)
                    inconsistentColumns = source.inconsistentColumns
                    deriveVectors(source, EMPTY_INT_ARRAY)
                } else {
                    val touched = intArrayOf(col)
                    changedBounds = touched
                    lower = if (assertion.upper) source.lower else source.lower.with(col, newNode)
                    upper = if (assertion.upper) source.upper.with(col, newNode) else source.upper
                    val lowerSide = if (assertion.upper) source.lower[col]?.assertion?.side else newNode.assertion.side
                    val upperSide = if (assertion.upper) newNode.assertion.side else source.upper[col]?.assertion?.side
                    val nextColumn = buildColumn(col, lowerSide, upperSide)
                    val nextTree = source.ensureColumnTree().with(col, nextColumn)
                    cachedColumnTree = nextTree
                    model = withBaseObjective(source.model.withBoundColumns(nextTree))
                    inconsistentColumns = updateSingleInconsistent(
                        source.inconsistentColumns, col, !nextColumn.bounds.consistent,
                    )
                    deriveVectors(source, touched)
                }
            } else {
                val touched = distinctAscending(removedCount + addedCount) {
                    if (it < removedCount) {
                        source.activeAssertions[shared + it].column
                    } else {
                        activeAssertions[shared + it - removedCount].column
                    }
                }
                val count = touched.size
                val nextLower = arrayOfNulls<LpBoundNode?>(count)
                val nextUpper = arrayOfNulls<LpBoundNode?>(count)
                for (pos in 0 until count) {
                    val col = touched[pos]
                    var lo = source.lower[col]
                    var hi = source.upper[col]
                    if (removedCount > 0) {
                        lo = lo?.unwindTo(shared)
                        hi = hi?.unwindTo(shared)
                    }
                    nextLower[pos] = lo
                    nextUpper[pos] = hi
                }
                for (index in shared until activeAssertions.size) {
                    val assertion = activeAssertions[index]
                    val pos = touched.binarySearchInt(assertion.column)
                    if (assertion.upper) {
                        nextUpper[pos] = nextUpper[pos].tighten(assertion, index)
                    } else {
                        nextLower[pos] = nextLower[pos].tighten(assertion, index)
                    }
                }
                var lowerChanged = false
                var upperChanged = false
                var columnChanged = false
                val nextColumns = Array(count) { pos ->
                    val col = touched[pos]
                    val lo = nextLower[pos]
                    val hi = nextUpper[pos]
                    val sameLo = lo === source.lower[col]
                    val sameHi = hi === source.upper[col]
                    if (!sameLo) lowerChanged = true
                    if (!sameHi) upperChanged = true
                    if (sameLo && sameHi) {
                        source.model.column(col)
                    } else {
                        val updated = buildColumn(col, lo?.assertion?.side, hi?.assertion?.side)
                        if (updated !== source.model.column(col)) columnChanged = true
                        updated
                    }
                }
                lower = if (lowerChanged) source.lower.withSorted(touched, nextLower) else source.lower
                upper = if (upperChanged) source.upper.withSorted(touched, nextUpper) else source.upper
                val region = if (columnChanged) {
                    val nextTree = source.ensureColumnTree().withSorted(touched, nextColumns)
                    cachedColumnTree = nextTree
                    source.model.withBoundColumns(nextTree)
                } else {
                    cachedColumnTree = source.cachedColumnTree
                    source.model
                }
                model = withBaseObjective(region)
                inconsistentColumns = if (columnChanged) {
                    updateInconsistentColumns(source.inconsistentColumns, touched, nextColumns)
                } else {
                    source.inconsistentColumns
                }
                changedBounds = if (columnChanged) touched else EMPTY_INT_ARRAY
                deriveVectors(source, changedBounds)
            }
        }
        conflict = if (inconsistentColumns.isEmpty()) {
            null
        } else {
            val col = inconsistentColumns[0]
            LpBoundConflict(col, requireNotNull(lower[col]?.assertion), requireNotNull(upper[col]?.assertion))
        }
    }

    private fun remainingConflicts(rows: LpScopedRows, token: ExecutionControl): IntArray {
        if (inconsistentColumns.isEmpty()) return EMPTY_INT_ARRAY
        val remaining = IntArrayList()
        for (column in inconsistentColumns) {
            token.pollRowEdit()
            if (column < baseModel.n || rows.row(column - baseModel.n).active) remaining.add(column)
        }
        return remaining.toIntArray()
    }

    private fun withBaseObjective(region: ExactLpModel): ExactLpModel =
        if (region.objective === baseModel.objective) region else region.withObjective(baseModel.objective)

    private fun ensureColumnTree(): LpColumnArray<ExactLpColumn> =
        cachedColumnTree ?: LpColumnArray.build(model.numVars) { model.column(it) }.also { cachedColumnTree = it }

    private fun validateRows() {
        require(rows.fitsDepth(depth))
        validateRowCosts()
    }

    private fun validateRowCosts() {
        if (rows.activeCount == rows.size) return
        require(
            (0 until rows.size).all { rows.row(it).active || baseModel.objective.cost(baseModel.n + it).value.isZero },
        )
    }

    // Checks the assertions from `from` on; the ones before it were checked when the state that shares them was built.
    private fun validateAssertions(from: Int, source: LpExactState?): LpWitnessIndex {
        var index = source?.witnesses?.truncate(source.activeAssertions, from) ?: LpWitnessIndex.EMPTY
        for (position in from until activeAssertions.size) {
            val assertion = activeAssertions[position]
            validateAssertionEntry(assertion, position)
            index = index.append(activeAssertions, position, assertion.witness)
        }
        return index
    }

    private fun validateAssertionEntry(assertion: LpBoundAssertion, index: Int) {
        require(assertion.column in 0 until baseModel.numVars && assertion.witness >= 0L)
        require(assertion.column < baseModel.n || rows.row(assertion.column - baseModel.n).active)
        require(
            assertion.column < baseModel.n ||
                assertion.depth >= (rows.row(assertion.column - baseModel.n).depth ?: 0),
        )
        val assertionDepth = assertion.depth
        // Equal markers represent empty nested scopes, all of which count at the assertion index.
        require(
            assertionDepth in 0..scopeMarks.size &&
                (assertionDepth == 0 || scopeMarks[assertionDepth - 1] <= index) &&
                (assertionDepth == scopeMarks.size || index < scopeMarks[assertionDepth]),
        )
    }

    private fun seedDeclaredInto(
        j: Int,
        previous: LpExactState?,
        lowerBuf: Array<LpBoundNode?>,
        upperBuf: Array<LpBoundNode?>,
    ) {
        if (j >= baseModel.n && !rows.row(j - baseModel.n).active) return
        val bounds = baseModel.effectiveBounds(j)
        val prior = previous?.takeIf { j < it.lower.size }
        lowerBuf[j] = bounds.lower?.let { declaredNode(j, upper = false, it, prior?.lower?.get(j)) }
        upperBuf[j] = bounds.upper?.let { declaredNode(j, upper = true, it, prior?.upper?.get(j)) }
    }

    private fun declaredNode(j: Int, upper: Boolean, side: ExactLpSide, prior: LpBoundNode?): LpBoundNode {
        val witness = -2L * j - (if (upper) 2L else 1L)
        return prior?.takeIf { it.index == -1 && it.assertion.witness == witness && it.assertion.side == side }
            ?: LpBoundNode(LpBoundAssertion(j, upper, side, witness, 0), -1, null)
    }

    private fun buildColumn(j: Int, lowerSide: ExactLpSide?, upperSide: ExactLpSide?): ExactLpColumn {
        val original = baseModel.column(j)
        val integral = original.integral && (j < baseModel.n || rows.row(j - baseModel.n).active)
        return if (lowerSide == original.bounds.lower && upperSide == original.bounds.upper &&
            integral == original.integral
        ) {
            original
        } else {
            original.copy(bounds = ExactLpBounds(lowerSide, upperSide), integral = integral)
        }
    }

    private class BuiltFullModel(
        val model: ExactLpModel,
        val columnTree: LpColumnArray<ExactLpColumn>?,
        val inconsistent: IntArray,
    )

    private fun buildFullModel(
        lowerBuf: Array<LpBoundNode?>,
        upperBuf: Array<LpBoundNode?>,
    ): BuiltFullModel {
        val numVars = baseModel.numVars
        var columns: Array<ExactLpColumn>? = null
        var inconsistent: IntArrayList? = null
        for (j in 0 until numVars) {
            val next = buildColumn(j, lowerBuf[j]?.assertion?.side, upperBuf[j]?.assertion?.side)
            if (!next.bounds.consistent) {
                val list = inconsistent ?: IntArrayList().also { inconsistent = it }
                list.add(j)
            }
            if (next !== baseModel.column(j)) {
                val target = columns ?: Array(numVars) { baseModel.column(it) }.also { columns = it }
                target[j] = next
            }
        }
        val columnTree = columns?.let { array -> LpColumnArray.build(numVars) { array[it] } }
        val bounded = columnTree?.let { baseModel.withBoundColumns(it) } ?: baseModel
        val finalModel = if (rows.activeCount == rows.size) {
            bounded
        } else {
            var metadata: MutableList<ExactLpRow>? = null
            for (i in 0 until baseModel.m) {
                val row = baseModel.row(i)
                if (rows.row(i).active || !row.strict) continue
                if (metadata == null) metadata = MutableList(baseModel.m) { baseModel.row(it) }
                metadata[i] = row.copy(strict = false)
            }
            metadata?.let { bounded.copy(rows = it) } ?: bounded
        }
        return BuiltFullModel(
            finalModel,
            columnTree,
            inconsistent?.toIntArray() ?: EMPTY_INT_ARRAY,
        )
    }

    private fun boundsProject(j: Int): Boolean {
        val bounds = model.column(j).bounds
        return (bounds.lower == null || !bounds.lower.number.project().isNaN()) &&
            (bounds.upper == null || !bounds.upper.number.project().isNaN())
    }

    private fun objectiveProjects(): Boolean = !model.objective.constant.project().isNaN() &&
        !model.objective.scale.project(nonzeroRequired = true).isNaN() &&
        !model.objective.externalConstant.project().isNaN()

    fun activeSide(column: Int, upper: Boolean): LpBoundAssertion? =
        (if (upper) this.upper[column] else lower[column])?.assertion

    // Carries the witness of the active assertion only when that assertion states `side`.
    fun cite(column: Int, upper: Boolean, side: ExactLpSide): LpExactCitedSide =
        LpExactCitedSide(column, upper, side, activeSide(column, upper)?.takeIf { it.side == side }?.witness)

    fun sameMatrix(other: LpExactState): Boolean = matrixRevision == other.matrixRevision &&
        baseModel.sameMatrix(other.baseModel) && rows.sameIdentities(other.rows)

    fun fullAuthorityEquals(other: LpExactState): Boolean = baseModel.sameAuthority(other.baseModel) &&
        model.sameAuthority(other.model) && activeAssertions == other.activeAssertions &&
        scopeMarks == other.scopeMarks &&
        matrixRevision == other.matrixRevision && boundRevision == other.boundRevision &&
        objectiveRevision == other.objectiveRevision && popRevision == other.popRevision &&
        rowRevision == other.rowRevision && rows.sameAuthority(other.rows)

    fun checkChangedBounds(previous: LpExactState, check: (Int) -> Boolean): Boolean? {
        if (this === previous || model === previous.model) return true
        if (boundPredecessor === previous.scalarIdentity) {
            for (column in changedBounds) if (!check(column)) return false
            return true
        }
        if (baseModel.sharesRegion(previous.baseModel) && rows === previous.rows) {
            if (lower === previous.lower && upper === previous.upper) return true
            return checkSameRegionBounds(previous, check)
        }
        if (baseModel.isRowAppendDescendantOf(previous.baseModel) && rows.isAppendDescendantOf(previous.rows)) {
            return checkAppendedRegionBounds(previous, check)
        }
        return null
    }

    private fun checkSameRegionBounds(previous: LpExactState, check: (Int) -> Boolean): Boolean {
        val shared = activeAssertions.sharedPrefix(previous.activeAssertions)
        val delta = assertionsPast(shared, previous)
        if (delta == 0L) return true
        if (delta <= 2L) {
            val first = changedColumn(previous, shared, 0)
            val second = changedColumn(previous, shared, delta.toInt() - 1)
            return check(first) && (second == first || check(second))
        }
        return LpColumnArray.forEachDiffPair(lower, previous.lower, upper, previous.upper, check)
    }

    private fun checkAppendedRegionBounds(previous: LpExactState, check: (Int) -> Boolean): Boolean? {
        val prevNumVars = previous.model.numVars
        val currNumVars = model.numVars
        val shared = activeAssertions.sharedPrefix(previous.activeAssertions)
        val delta = assertionsPast(shared, previous)
        if (delta + (currNumVars - prevNumVars) >= currNumVars.toLong()) return null
        if (delta == 1L || delta == 2L) {
            val first = changedColumn(previous, shared, 0)
            val second = changedColumn(previous, shared, delta.toInt() - 1)
            if (!check(first) || (second != first && !check(second))) return false
            for (col in prevNumVars until currNumVars) {
                if (col != first && col != second && !check(col)) return false
            }
            return true
        }
        val seen = if (delta > 0L) IntHashSet(delta.toInt()) else null
        if (seen != null) {
            for (index in 0 until delta.toInt()) {
                val column = changedColumn(previous, shared, index)
                if (seen.add(column) && !check(column)) return false
            }
        }
        for (col in prevNumVars until currNumVars) {
            if ((seen == null || col !in seen) && !check(col)) return false
        }
        return true
    }

    private fun assertionsPast(shared: Int, previous: LpExactState): Long =
        (activeAssertions.size - shared).toLong() + (previous.activeAssertions.size - shared).toLong()

    // Column of an assertion past the shared prefix, counting this state's before those of `previous`.
    private fun changedColumn(previous: LpExactState, shared: Int, index: Int): Int {
        val added = activeAssertions.size - shared
        val assertion = if (index < added) {
            activeAssertions[shared + index]
        } else {
            previous.activeAssertions[shared + index - added]
        }
        return assertion.column
    }

    fun inheritProjection(previous: LpExactState) {
        projection = previous.projection
        projectionAttempted = previous.projectionAttempted
    }

    fun inheritScalars(previous: LpExactState) {
        if (vectors != null || inheritedVectors != null || model.n != previous.model.n || model.m != previous.model.m) {
            return
        }
        for (i in 0 until model.m) {
            if (model.rhs(i) != previous.model.rhs(i) || model.row(i) != previous.model.row(i)) return
        }
        for (j in 0 until model.numVars) {
            val column = model.column(j)
            val old = previous.model.column(j)
            if (column.origin != old.origin || column.tag != old.tag || column.integral != old.integral) return
        }
        deriveVectors(previous, (0 until model.numVars).filter {
            model.column(it).bounds != previous.model.column(it).bounds
        }.toIntArray())
    }

    private fun deriveVectors(previous: LpExactState, columns: IntArray) {
        scalarPredecessor = previous.scalarIdentity
        projectionColumns = columns
        projectionObjective = previous.model.objective !== model.objective
        projectionCosts = if (projectionObjective) {
            (0 until model.numVars).filter {
                previous.model.objective.cost(it) != model.objective.cost(it)
            }.toIntArray()
        } else {
            EMPTY_INT_ARRAY
        }
        if (columns.isEmpty() && !projectionObjective) {
            vectors = previous.vectors
        } else {
            inheritedVectors = previous.vectors
        }
        if (previous.scalarsProjectable == true) {
            scalarsProjectable = columns.all { boundsProject(it) } &&
                projectionCosts.all { !model.objective.cost(it).project(nonzeroRequired = true).isNaN() } &&
                (!projectionObjective || objectiveProjects())
        }
    }

    val matrixProjectionStatus: LpMatrixProjectionStatus? get() = projection?.status
    val projectedMatrixNonzeros: Int? get() = projection?.nonzeros
    fun projectionLostNonzero(working: LpModel): Boolean? = vectors?.lostNonzero(working)

    fun projectedScalarChanges(previous: LpModel, working: LpModel): LpProjectedScalarChanges? {
        val before = previous.exactState ?: return null
        if (ownerView !== working || before.ownerView !== previous) return null
        if (before === this) return LpProjectedScalarChanges(EMPTY_INT_ARRAY, EMPTY_INT_ARRAY)
        if (scalarPredecessor !== before.scalarIdentity || projection !== before.projection) return null
        return LpProjectedScalarChanges(projectionColumns, projectionCosts)
    }

    fun toWorkingModel(meter: LpProjectionMeter = LpProjectionMeter()): LpModel? = try {
        projectWorkingModel(meter, copyVectors = true)
    } catch (_: LpProjectionStop) {
        null
    }

    // Numerical owners only read projected inputs. Caller-owned views copy the vectors because their arrays
    // may be edited independently of source authority and of any retained owner.
    fun ownerWorkingModel(meter: LpProjectionMeter = LpProjectionMeter()): LpModel? = try {
        ownerView?.let {
            meter.reserve(1L, 0L, matrix = false)
            it
        } ?: projectWorkingModel(meter, copyVectors = false)?.also { ownerView = it }
    } catch (_: LpProjectionStop) {
        null
    }

    fun canProjectWorkingModel(cancellation: ExecutionControl = ExecutionControl.Never): Boolean = try {
        val meter = LpProjectionMeter(cancellation = cancellation)
        ensureMatrixProjection(meter) && run {
            meter.reserveVectors(model, materialize = false)
            scalarsProjectable ?: (projectScalars(meter) != null).also { scalarsProjectable = it }
        }
    } catch (_: LpProjectionStop) {
        false
    }

    private fun projectWorkingModel(meter: LpProjectionMeter, copyVectors: Boolean): LpModel? {
        if (!ensureMatrixProjection(meter)) return null
        val matrix = projection ?: return null
        val projected = projectVectors(meter) ?: return null
        if (copyVectors) meter.reserveVectors(model)
        val layout = if (copyVectors) LpProjectionLayout(model) else projected.layout
        val hasUpper = if (copyVectors) projected.hasUpper.toBooleanArray() else layout.hasUpper
        val hasLower = if (copyVectors) projected.hasLower.toBooleanArray() else layout.hasLower
        meter.reserve(1L, 512L, matrix = false)
        return LpModel(
            n = model.n,
            m = model.m,
            csc = matrix.csc,
            rhs = layout.rhs,
            cost = layout.cost,
            upper = layout.upper,
            hasUpper = hasUpper,
            loShift = layout.origins,
            objConstant = 0L,
            sense = model.objective.sense,
            tag = layout.tag,
            lower = layout.lower,
            hasLower = hasLower,
            rowGlobal = layout.rowGlobal,
            rowStrict = layout.rowStrict,
            rowPremises = layout.rowPremises,
            colContinuous = layout.continuous,
            doubleView = if (copyVectors) {
                LpDoubleView(
                    matrix.colPtr,
                    matrix.rowIdx,
                    matrix.values,
                    projected.rhs.copyOf(),
                    projected.cost.toDoubleArray(),
                    projected.upper.toDoubleArray(),
                    hasUpper,
                    projected.constant,
                    projected.origins.copyOf(),
                    lower = projected.lower.toDoubleArray(),
                    hasLower = hasLower,
                )
            } else {
                LpDoubleView.shared(
                    colPtr = matrix.colPtr,
                    rowIdx = matrix.rowIdx,
                    colVal = matrix.values,
                    rhs = projected.rhs,
                    cost = projected.cost,
                    lower = projected.lower,
                    hasLower = projected.hasLower,
                    upper = projected.upper,
                    hasUpper = projected.hasUpper,
                    objConstant = projected.constant,
                    loShift = projected.origins,
                )
            },
            exactState = this,
        )
    }

    private fun projectVectors(meter: LpProjectionMeter): LpVectorProjection? {
        meter.poll()
        vectors?.let { return it }
        inheritedVectors?.let { previous ->
            val bounded = if (projectionColumns.isEmpty()) previous else {
                previous.withBounds(model, projectionColumns, meter) ?: return null
            }
            val next = if (projectionObjective) bounded.withObjective(model, projectionCosts, meter) ?: return null
            else bounded
            meter.poll()
            vectors = next
            scalarsProjectable = true
            inheritedVectors = null
            return next
        }
        meter.reserveVectors(model)
        val rhs = DoubleArray(model.m)
        val costs = DoubleArray(model.numVars)
        val lowers = DoubleArray(model.numVars)
        val hasLower = BooleanArray(model.numVars)
        val uppers = DoubleArray(model.numVars)
        val hasUpper = BooleanArray(model.numVars)
        val origins = DoubleArray(model.n)
        val constant = projectScalars(meter, rhs, costs, lowers, hasLower, uppers, hasUpper, origins) ?: return null
        val nonzero = LpProjectionNonzero(model)
        meter.poll()
        return LpVectorProjection(
            rhs,
            LpDoubleVector.fromOwned(costs),
            LpDoubleVector.fromOwned(lowers),
            LpBitVector.of(hasLower),
            LpDoubleVector.fromOwned(uppers),
            LpBitVector.of(hasUpper),
            constant,
            origins,
            LpProjectionLayout(model),
            nonzero,
        ).also {
            vectors = it
            scalarsProjectable = true
        }
    }

    private fun ensureMatrixProjection(meter: LpProjectionMeter): Boolean {
        meter.poll()
        if (!projectionAttempted) {
            val completed = LpMatrixProjection.create(model, meter)
            meter.poll()
            projection = completed
            projectionAttempted = true
        }
        return projection != null
    }

    private fun projectScalars(
        meter: LpProjectionMeter,
        rhs: DoubleArray? = null,
        costs: DoubleArray? = null,
        lowers: DoubleArray? = null,
        hasLower: BooleanArray? = null,
        uppers: DoubleArray? = null,
        hasUpper: BooleanArray? = null,
        origins: DoubleArray? = null,
    ): Double? {
        for (i in 0 until model.m) {
            meter.poll()
            val value = model.rhs(i).project()
            if (value.isNaN()) return null
            if (rhs != null) rhs[i] = value
        }
        for (j in 0 until model.numVars) {
            meter.poll()
            val cost = model.objective.cost(j).project(nonzeroRequired = true)
            if (cost.isNaN()) return null
            if (costs != null) costs[j] = cost
            model.column(j).bounds.lower?.let {
                val lower = it.number.project()
                if (lower.isNaN()) return null
                if (lowers != null) lowers[j] = lower
                if (hasLower != null) hasLower[j] = true
            }
            model.column(j).bounds.upper?.let {
                val upper = it.number.project()
                if (upper.isNaN()) return null
                if (uppers != null) uppers[j] = upper
                if (hasUpper != null) hasUpper[j] = true
            }
            if (j < model.n) {
                val origin = model.column(j).origin.project()
                if (origin.isNaN()) return null
                if (origins != null) origins[j] = origin
            }
        }
        val constant = model.objective.projectConstant() ?: return null
        meter.poll()
        return constant
    }
}

// Increasing IDs are already indexed by the trail. Only the suffix starting at the first inversion
// needs separate storage. Both parts include weaker assertions that never reached a bound stack.
private class LpWitnessIndex(
    val ceiling: Long,
    private val ordered: Int,
    private val suffix: WitnessBranch?,
) {
    fun contains(trail: LpAssertionTrail, id: Long): Boolean {
        var low = 0
        var high = ordered
        while (low < high) {
            val mid = (low + high) ushr 1
            val current = trail[mid].witness
            if (id == current) return true
            if (id < current) high = mid else low = mid + 1
        }
        return suffix?.contains(id) == true
    }

    fun append(trail: LpAssertionTrail, position: Int, id: Long): LpWitnessIndex {
        if (position == ordered && (ordered == 0 || id > trail[ordered - 1].witness)) {
            return LpWitnessIndex(maxOf(ceiling, id), ordered + 1, null)
        }
        require(id > ceiling || !contains(trail, id))
        return LpWitnessIndex(maxOf(ceiling, id), ordered, suffix?.add(id) ?: WitnessBranch(id))
    }

    fun truncate(trail: LpAssertionTrail, retained: Int): LpWitnessIndex {
        if (retained == trail.size) return this
        if (retained == 0) return EMPTY
        if (retained <= ordered) return LpWitnessIndex(ceiling, retained, null)
        var remaining = suffix
        for (i in retained until trail.size) remaining = checkNotNull(remaining).remove(trail[i].witness)
        return LpWitnessIndex(ceiling, ordered, remaining)
    }

    fun withLiveCeiling(trail: LpAssertionTrail): LpWitnessIndex {
        if (ordered == 0) return EMPTY
        val maximum = maxOf(trail[ordered - 1].witness, suffix?.maximum() ?: -1L)
        return if (maximum == ceiling) this else LpWitnessIndex(maximum, ordered, suffix)
    }

    companion object {
        val EMPTY = LpWitnessIndex(-1L, 0, null)
    }
}

// A persistent binary radix tree branches only at differing bits, so even adversarial Long IDs
// copy at most one path of decreasing bit positions. Retained replay snapshots share the rest.
private class WitnessBranch private constructor(
    private val key: Long,
    private val bit: Long,
    private val zero: WitnessBranch?,
    private val one: WitnessBranch?,
) {
    constructor(id: Long) : this(id, 0L, null, null)

    private constructor(bit: Long, zero: WitnessBranch, one: WitnessBranch) : this(zero.key, bit, zero, one)

    fun maximum(): Long = one?.maximum() ?: key

    fun contains(id: Long): Boolean = when {
        bit == 0L -> key == id
        id and bit == 0L -> checkNotNull(zero).contains(id)
        else -> checkNotNull(one).contains(id)
    }

    fun add(id: Long): WitnessBranch {
        val split = (key xor id).takeHighestOneBit()
        if (split > bit) {
            return if (id and split == 0L) {
                WitnessBranch(split, WitnessBranch(id), this)
            } else {
                WitnessBranch(split, this, WitnessBranch(id))
            }
        }
        val left = checkNotNull(zero)
        val right = checkNotNull(one)
        return if (id and bit == 0L) {
            WitnessBranch(bit, left.add(id), right)
        } else {
            WitnessBranch(bit, left, right.add(id))
        }
    }

    fun remove(id: Long): WitnessBranch? {
        if (bit == 0L) {
            check(key == id)
            return null
        }
        val left = checkNotNull(zero)
        val right = checkNotNull(one)
        return if (id and bit == 0L) {
            WitnessBranch(bit, left.remove(id) ?: return right, right)
        } else {
            WitnessBranch(bit, left, right.remove(id) ?: return left)
        }
    }
}

private fun LpBoundAssertion.storageUnits(): Long = 5L + (side.premises?.size ?: 0L)

private fun updateSingleInconsistent(previous: IntArray, column: Int, invalid: Boolean): IntArray {
    if (previous.isEmpty()) return if (invalid) intArrayOf(column) else EMPTY_INT_ARRAY
    val pos = previous.binarySearchInt(column)
    if (invalid) {
        if (pos >= 0) return previous
        val insert = -pos - 1
        val next = IntArray(previous.size + 1)
        previous.copyInto(next, 0, 0, insert)
        next[insert] = column
        previous.copyInto(next, insert + 1, insert, previous.size)
        return next
    }
    if (pos < 0) return previous
    if (previous.size == 1) return EMPTY_INT_ARRAY
    val next = IntArray(previous.size - 1)
    previous.copyInto(next, 0, 0, pos)
    previous.copyInto(next, pos, pos + 1, previous.size)
    return next
}

private fun updateInconsistentColumns(
    previous: IntArray,
    touched: IntArray,
    columns: Array<ExactLpColumn>,
): IntArray {
    if (previous.isEmpty()) {
        var count = 0
        var first = -1
        for (pos in touched.indices) {
            if (!columns[pos].bounds.consistent) {
                if (count == 0) first = touched[pos]
                count++
            }
        }
        return when (count) {
            0 -> EMPTY_INT_ARRAY
            1 -> intArrayOf(first)
            else -> IntArray(count).also { out ->
                var write = 0
                for (pos in touched.indices) {
                    if (!columns[pos].bounds.consistent) out[write++] = touched[pos]
                }
            }
        }
    }
    val merged = IntArrayList(previous.size + touched.size)
    var i = 0
    var p = 0
    while (i < previous.size || p < touched.size) {
        if (p == touched.size || (i < previous.size && previous[i] < touched[p])) {
            merged.add(previous[i++])
        } else if (i < previous.size && previous[i] == touched[p]) {
            if (!columns[p].bounds.consistent) merged.add(touched[p])
            i++
            p++
        } else {
            if (!columns[p].bounds.consistent) merged.add(touched[p])
            p++
        }
    }
    return if (merged.isEmpty()) EMPTY_INT_ARRAY else merged.toIntArray()
}

@InternalKlauseApi
fun ExactLpSide.strongerThan(other: ExactLpSide, upper: Boolean): Boolean =
    compareStrength(other, upper) > 0

@InternalKlauseApi
fun ExactLpSide.compareStrength(other: ExactLpSide, upper: Boolean): Int {
    val comparison = if (upper) {
        other.number.value.compareTo(number.value)
    } else {
        number.value.compareTo(other.number.value)
    }
    return if (comparison == 0) strict.compareTo(other.strict) else comparison
}

// Successful scalar projections are finite; NaN keeps failure out of the boxed numeric path.
private fun ExactLpNumber.project(nonzeroRequired: Boolean = false): Double {
    val result = approximation
    return if (result.isFinite() && (!nonzeroRequired || result != 0.0 || value.isZero)) result else Double.NaN
}

private class LpProjectionLayout(model: ExactLpModel) {
    val rhs = LongArray(model.m)
    val cost = LongArray(model.numVars)
    val lower = LongArray(model.numVars)
    val hasLower = BooleanArray(model.numVars)
    val upper = LongArray(model.numVars)
    val hasUpper = BooleanArray(model.numVars)
    val origins = LongArray(model.n)
    val tag = IntArray(model.n) { model.column(it).tag }
    val rowGlobal = BooleanArray(model.m) { model.row(it).global }
    val rowStrict = BooleanArray(model.m) { model.row(it).strict }
    val rowPremises = arrayOfNulls<LpRowPremises>(model.m)
    val continuous = BooleanArray(model.n) { !model.column(it).integral }
}

private class LpProjectionNonzero(
    val rhs: IntArray,
    val costs: IntArray,
    val origins: IntArray,
    val lowerBounds: LpBitVector,
    val upperBounds: LpBitVector,
) {
    constructor(model: ExactLpModel) : this(
        (0 until model.m).filter { !model.rhs(it).value.isZero }.toIntArray(),
        (0 until model.numVars).filter { !model.objective.cost(it).value.isZero }.toIntArray(),
        (0 until model.n).filter { !model.column(it).origin.value.isZero }.toIntArray(),
        LpBitVector.build(model.numVars) { model.column(it).bounds.lower?.number?.value?.isZero == false },
        LpBitVector.build(model.numVars) { model.column(it).bounds.upper?.number?.value?.isZero == false },
    )

    fun withBounds(model: ExactLpModel, columns: IntArray, meter: LpProjectionMeter): LpProjectionNonzero {
        if (columns.isEmpty()) return this
        val reserve = meter.vectorReserve()
        val nextLower: LpBitVector
        val nextUpper: LpBitVector
        if (columns.size == 1) {
            meter.poll()
            val column = columns[0]
            val bounds = model.column(column).bounds
            nextLower = lowerBounds.with(column, bounds.lower?.number?.value?.isZero == false, reserve)
            nextUpper = upperBounds.with(column, bounds.upper?.number?.value?.isZero == false, reserve)
        } else {
            val count = columns.size
            val lowers = BooleanArray(count)
            val uppers = BooleanArray(count)
            for (pos in 0 until count) {
                meter.poll()
                val bounds = model.column(columns[pos]).bounds
                lowers[pos] = bounds.lower?.number?.value?.isZero == false
                uppers[pos] = bounds.upper?.number?.value?.isZero == false
            }
            nextLower = lowerBounds.withSorted(columns, lowers, reserve)
            nextUpper = upperBounds.withSorted(columns, uppers, reserve)
        }
        if (nextLower === lowerBounds && nextUpper === upperBounds) return this
        return LpProjectionNonzero(rhs, costs, origins, nextLower, nextUpper)
    }

    fun withCosts(model: ExactLpModel, columns: IntArray, meter: LpProjectionMeter): LpProjectionNonzero {
        var size = costs.size
        var changed = false
        for (column in columns) {
            meter.poll()
            val present = costs.binarySearchInt(column) >= 0
            val required = !model.objective.cost(column).value.isZero
            if (present != required) {
                changed = true
                size += if (required) 1 else -1
            }
        }
        if (!changed) return this
        meter.reserve(costs.size.toLong() + columns.size, size * 4L, matrix = false)
        val next = IntArray(size)
        var old = 0
        var change = 0
        var position = 0
        while (old < costs.size || change < columns.size) {
            meter.poll()
            if (change < columns.size && (old == costs.size || columns[change] <= costs[old])) {
                val column = columns[change++]
                if (old < costs.size && costs[old] == column) old++
                if (!model.objective.cost(column).value.isZero) next[position++] = column
            } else {
                next[position++] = costs[old++]
            }
        }
        return LpProjectionNonzero(rhs, next, origins, lowerBounds, upperBounds)
    }
}

// Snapshots share immutable persistent projected vectors, copying only touched chunks. No projection retains
// its predecessor's exact state, so the numerical cache cannot keep the search trail alive.
private class LpVectorProjection(
    val rhs: DoubleArray,
    val cost: LpDoubleVector,
    val lower: LpDoubleVector,
    val hasLower: LpBitVector,
    val upper: LpDoubleVector,
    val hasUpper: LpBitVector,
    val constant: Double,
    val origins: DoubleArray,
    val layout: LpProjectionLayout,
    private val nonzero: LpProjectionNonzero,
) {
    fun lostNonzero(model: LpModel): Boolean {
        for (i in nonzero.rhs) if (model.rhsD(i) == 0.0) return true
        for (j in nonzero.costs) if (model.costD(j) == 0.0) return true
        for (j in nonzero.origins) if (model.loShiftD(j) == 0.0) return true
        if (!nonzero.lowerBounds.forEachSetBit { j -> model.lowerD(j) != 0.0 }) return true
        if (!nonzero.upperBounds.forEachSetBit { j -> model.upperD(j) != 0.0 }) return true
        return false
    }

    fun withBounds(model: ExactLpModel, columns: IntArray, meter: LpProjectionMeter): LpVectorProjection? {
        meter.reserve(columns.size * 4L + 1L, 0L, matrix = false)
        if (columns.isEmpty()) return this
        val updated = if (columns.size == 1) {
            withSingleBound(model, columns[0], meter)
        } else {
            withMultipleBounds(model, columns, meter)
        } ?: return null
        val nextNonzero = nonzero.withBounds(model, columns, meter)
        meter.poll()
        if (updated.lower === lower && updated.hasLower === hasLower &&
            updated.upper === upper && updated.hasUpper === hasUpper && nextNonzero === nonzero
        ) {
            return this
        }
        return LpVectorProjection(
            rhs,
            cost,
            updated.lower,
            updated.hasLower,
            updated.upper,
            updated.hasUpper,
            constant,
            origins,
            layout,
            nextNonzero,
        )
    }

    private fun withSingleBound(
        model: ExactLpModel,
        column: Int,
        meter: LpProjectionMeter,
    ): ProjectedBounds? {
        meter.poll()
        val bounds = model.column(column).bounds
        val lowerBound = bounds.lower
        val lowerValue = if (lowerBound == null) 0.0 else lowerBound.number.project()
        val upperBound = bounds.upper
        val upperValue = if (upperBound == null) 0.0 else upperBound.number.project()
        if (lowerValue.isNaN() || upperValue.isNaN()) return null
        val reserve = meter.vectorReserve()
        return ProjectedBounds(
            lower.with(column, lowerValue, reserve),
            hasLower.with(column, lowerBound != null, reserve),
            upper.with(column, upperValue, reserve),
            hasUpper.with(column, upperBound != null, reserve),
        )
    }

    private fun withMultipleBounds(
        model: ExactLpModel,
        columns: IntArray,
        meter: LpProjectionMeter,
    ): ProjectedBounds? {
        val count = columns.size
        val lowerValues = DoubleArray(count)
        val hasLowerValues = BooleanArray(count)
        val upperValues = DoubleArray(count)
        val hasUpperValues = BooleanArray(count)
        for (pos in 0 until count) {
            meter.poll()
            val bounds = model.column(columns[pos]).bounds
            val lowerBound = bounds.lower
            val lowerValue = if (lowerBound == null) 0.0 else lowerBound.number.project()
            val upperBound = bounds.upper
            val upperValue = if (upperBound == null) 0.0 else upperBound.number.project()
            if (lowerValue.isNaN() || upperValue.isNaN()) return null
            lowerValues[pos] = lowerValue
            hasLowerValues[pos] = lowerBound != null
            upperValues[pos] = upperValue
            hasUpperValues[pos] = upperBound != null
        }
        val reserve = meter.vectorReserve()
        return ProjectedBounds(
            lower.withSorted(columns, lowerValues, reserve),
            hasLower.withSorted(columns, hasLowerValues, reserve),
            upper.withSorted(columns, upperValues, reserve),
            hasUpper.withSorted(columns, hasUpperValues, reserve),
        )
    }

    private class ProjectedBounds(
        val lower: LpDoubleVector,
        val hasLower: LpBitVector,
        val upper: LpDoubleVector,
        val hasUpper: LpBitVector,
    )

    fun withObjective(model: ExactLpModel, columns: IntArray, meter: LpProjectionMeter): LpVectorProjection? {
        meter.reserve(columns.size * 2L + 4L, 0L, matrix = false)
        val reserve = meter.vectorReserve()
        val nextCost = if (columns.isEmpty()) {
            cost
        } else if (columns.size == 1) {
            meter.poll()
            val column = columns[0]
            val value = model.objective.cost(column).project(nonzeroRequired = true)
            if (value.isNaN()) return null
            cost.with(column, value, reserve)
        } else {
            val count = columns.size
            val values = DoubleArray(count)
            for (pos in 0 until count) {
                meter.poll()
                val value = model.objective.cost(columns[pos]).project(nonzeroRequired = true)
                if (value.isNaN()) return null
                values[pos] = value
            }
            cost.withSorted(columns, values, reserve)
        }
        val nextConstant = model.objective.projectConstant() ?: return null
        meter.poll()
        return LpVectorProjection(rhs, nextCost, lower, hasLower, upper, hasUpper, nextConstant, origins, layout,
            nonzero.withCosts(model, columns, meter))
    }
}

private class LpMatrixProjection(
    val colPtr: IntArray,
    val rowIdx: IntArray,
    val values: DoubleArray,
    val nonzeros: Int,
    val status: LpMatrixProjectionStatus,
) {
    val csc = Csc(colPtr, rowIdx, LongArray(values.size))

    companion object {
        fun create(model: ExactLpModel, meter: LpProjectionMeter): LpMatrixProjection? {
            meter.reserve(model.n.toLong() + model.m + 1L, 0L, matrix = true)
            val size = model.keySize
            if (size < 0L || size > (Long.MAX_VALUE - 64L) / 32L) return null
            meter.reserve(size, size * 32L + 64L, matrix = true)
            var underflows = 0
            var overflows = 0
            var zeros = 0
            val pointers = IntArray(model.n + 1)
            for (j in 0 until model.n) {
                meter.poll()
                val count = pointers[j].toLong() + model.columnEntries(j).size
                if (count > Int.MAX_VALUE) return null
                pointers[j + 1] = count.toInt()
            }
            val indices = IntArray(pointers.last())
            val values = DoubleArray(indices.size)
            for (j in 0 until model.n) {
                for ((k, entry) in model.columnEntries(j).withIndex()) {
                    indices[pointers[j] + k] = entry.row
                    meter.poll()
                    val approximation = entry.number.approximation
                    if (approximation.isNaN()) return null
                    values[pointers[j] + k] = when {
                        !approximation.isFinite() -> {
                            overflows++
                            if (entry.number.value.signum() < 0) -Double.MAX_VALUE else Double.MAX_VALUE
                        }

                        approximation == 0.0 && entry.number.value.isZero -> {
                            zeros++
                            approximation
                        }

                        approximation == 0.0 -> {
                            underflows++
                            if (entry.number.value.signum() < 0) -0.0 else 0.0
                        }

                        else -> approximation
                    }
                }
            }
            meter.poll()
            return LpMatrixProjection(
                pointers, indices, values, values.size - zeros, LpMatrixProjectionStatus(underflows, overflows),
            )
        }
    }
}

// The objective constant, or null when it or one of the scalars that map it to source units does not project.
private fun ExactLpObjective.projectConstant(): Double? {
    val projected = constant.project()
    return projected.takeUnless {
        it.isNaN() || scale.project(nonzeroRequired = true).isNaN() || externalConstant.project().isNaN()
    }
}
