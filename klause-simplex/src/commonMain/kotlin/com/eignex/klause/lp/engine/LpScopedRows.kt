package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop

internal class LpRowEditStop : RuntimeException()

@InternalKlauseApi
fun interface LpRowSelection {
    fun selected(index: Int): Boolean
}

internal fun ExecutionControl.pollRowEdit() {
    if (pollStop() || admission?.exhausted == true) throw LpRowEditStop()
}

@InternalKlauseApi
data class LpRowIdentity(
    val id: Long,
    val depth: Int?,
    val active: Boolean = true,
    val suspendedAt: Int? = null,
)

// Identifies a structural row-append lineage without retaining earlier models, rows, or states.
internal class RowAppendToken(
    private val parent: RowAppendToken?,
    private val depth: Int,
    root: RowAppendToken? = null,
) {
    private val root: RowAppendToken = root ?: this

    fun child(): RowAppendToken = RowAppendToken(this, depth + 1, root)

    fun isDescendantOf(ancestor: RowAppendToken): Boolean {
        if (root !== ancestor.root || depth <= ancestor.depth) return false
        var cursor = parent
        while (cursor != null && cursor.depth > ancestor.depth) {
            cursor = cursor.parent
        }
        return cursor === ancestor
    }
}

@InternalKlauseApi
class LpScopedRows private constructor(
    private val identities: List<LpRowIdentity>,
    val lastId: Long,
    private val appendLineage: RowAppendToken,
    token: ExecutionControl = ExecutionControl.Never,
) {
    constructor(entries: List<LpRowIdentity>, lastId: Long) : this(entries.toList(), lastId, RowAppendToken(null, 0))
    private val deepestRetraction: Int
    private var weightedStorage: LpLayoutStorage? = null
    private var layoutWeight: LpLayoutWeight? = null
    val size: Int get() = identities.size
    val activeCount: Int
    val retainedCount: Int
    val retiredCount: Int get() = size - retainedCount
    fun fitsDepth(depth: Int): Boolean = deepestRetraction <= depth
    fun hasStableActivityAt(depth: Int): Boolean = retiredCount == 0 && fitsDepth(depth)

    init {
        require(lastId >= -1L)
        var previousId = -1L
        var deepest = 0
        var active = 0
        var retained = 0
        for (row in identities) {
            token.pollRowEdit()
            val depth = row.depth ?: 0
            val suspendedAt = row.suspendedAt
            require(row.id > previousId && row.id <= lastId && depth >= 0)
            require(suspendedAt == null || (!row.active && suspendedAt > 0 && suspendedAt >= depth))
            if (row.active) {
                active++
                retained++
                deepest = maxOf(deepest, depth)
            } else if (suspendedAt != null) {
                retained++
                deepest = maxOf(deepest, suspendedAt)
            }
            previousId = row.id
        }
        deepestRetraction = deepest
        activeCount = active
        retainedCount = retained
    }

    fun row(index: Int): LpRowIdentity = identities[index]
    fun index(id: Long): Int {
        var low = 0
        var high = size
        while (low < high) {
            val mid = (low + high) ushr 1
            val current = identities[mid].id
            if (id == current) return mid
            if (id < current) high = mid else low = mid + 1
        }
        return -1
    }

    fun entries(): List<LpRowIdentity> = identities.toList()
    fun sameIdentities(other: LpScopedRows): Boolean {
        if (this === other) return true
        if (identities.size != other.identities.size) return false
        return identities.indices.all { identities[it].id == other.identities[it].id }
    }
    fun sameAuthority(other: LpScopedRows): Boolean = lastId == other.lastId && identities == other.identities

    fun storageWeight(storage: LpLayoutStorage): LpLayoutWeight {
        if (storage === weightedStorage) return requireNotNull(layoutWeight)
        return storage.weights(this).also {
            weightedStorage = storage
            layoutWeight = it
        }
    }

    fun append(id: Long, depth: Int?): LpScopedRows = append(listOf(id), depth)

    fun append(ids: List<Long>, depth: Int?, permanent: Set<Long> = emptySet()): LpScopedRows = if (ids.isEmpty()) {
        this
    } else {
        LpScopedRows(
            identities + ids.map { id -> LpRowIdentity(id, if (id in permanent) null else depth) },
            ids.last(),
            appendLineage.child(),
        )
    }

    fun isAppendDescendantOf(other: LpScopedRows): Boolean =
        appendLineage.isDescendantOf(other.appendLineage)

    fun deactivate(indices: Set<Int>): LpScopedRows = hide(null, ExecutionControl.Never) { it in indices }

    fun suspend(indices: Set<Int>, depth: Int): LpScopedRows = hide(depth, ExecutionControl.Never) { it in indices }

    fun hide(depth: Int?, token: ExecutionControl, selection: LpRowSelection): LpScopedRows {
        val next = identities.mapIndexed { index, row ->
            token.pollRowEdit()
            if (!selection.selected(index) || (depth != null && !row.active)) return@mapIndexed row
            // A row created in this scope cannot reappear after the scope ends.
            row.copy(active = false, suspendedAt = depth?.takeUnless { row.depth == it })
        }
        return LpScopedRows(next, lastId, RowAppendToken(null, 0), token)
    }

    fun popped(targetDepth: Int): LpScopedRows {
        if (targetDepth >= deepestRetraction) return this
        val next = identities.map { row ->
            when {
                row.depth != null && row.depth > targetDepth -> row.copy(active = false, suspendedAt = null)
                row.suspendedAt != null && row.suspendedAt > targetDepth -> row.copy(active = true, suspendedAt = null)
                else -> row
            }
        }
        return if (next == identities) this else LpScopedRows(next, lastId)
    }

    fun compact(): LpScopedRows = LpScopedRows(identities.filter { it.active || it.suspendedAt != null }, lastId)

    @InternalKlauseApi
    companion object {
        fun initial(size: Int): LpScopedRows = LpScopedRows(List(size) { LpRowIdentity(it.toLong(), null) }, size - 1L)
    }
}

@InternalKlauseApi
class LpScopedRow(
    val id: Long,
    val terms: ExactLpRowTerms,
    val rhs: ExactLpNumber,
    val logical: ExactLpColumn,
    val metadata: ExactLpRow = ExactLpRow(),
    val cost: ExactLpNumber = ExactLpNumber.of(0L),
) {
    constructor(
        id: Long,
        coefficients: List<Pair<Int, ExactLpNumber>>,
        rhs: ExactLpNumber,
        logical: ExactLpColumn,
        metadata: ExactLpRow = ExactLpRow(),
        cost: ExactLpNumber = ExactLpNumber.of(0L),
    ) : this(id, captureTerms(coefficients), rhs, logical, metadata, cost)

    val coefficientCount: Int get() = terms.size

    fun withId(id: Long): LpScopedRow = LpScopedRow(id, terms, rhs, logical, metadata, cost)

    fun validFor(model: ExactLpModel): Boolean = validFor(model.n)

    fun validFor(structuralColumns: Int): Boolean = id >= 0L && logical.origin.value.isZero &&
        terms.validColumns(structuralColumns) &&
        (!metadata.strict || logical.bounds.lower?.number?.value?.isZero == true)

    @InternalKlauseApi
    companion object {
        private fun captureTerms(coefficients: List<Pair<Int, ExactLpNumber>>): ExactLpRowTerms {
            val terms = ExactLpRowTerms.Builder()
            for ((column, number) in coefficients) terms.add(column, number)
            return terms.build()
        }
    }
}

@InternalKlauseApi
data class LpStructuralColumn(val column: ExactLpColumn, val cost: ExactLpNumber = ExactLpNumber.of(0L))

@InternalKlauseApi
class LpLayoutRemap(
    private val n: Int,
    private val rows: LpScopedRows,
    retainedColumns: List<Int> = List(n) { it },
) {
    private val rowMap = IntArray(rows.size) { -1 }
    private val columnMap = IntArray(n + rows.size) { -1 }
    val retainedColumns: List<Int> = retainedColumns.toList()
    val retainedRows: List<Int> = (0 until rows.size).filter { rows.row(it).active || rows.row(it).suspendedAt != null }
    val unchanged: Boolean get() = retainedColumns.size == n && retainedRows.size == rows.size

    init {
        require(this.retainedColumns.all { it in 0 until n })
        require(this.retainedColumns.zipWithNext().all { (a, b) -> a < b })
        this.retainedColumns.forEachIndexed { next, previous -> columnMap[previous] = next }
        retainedRows.forEachIndexed { next, previous ->
            rowMap[previous] = next
            columnMap[n + previous] = this.retainedColumns.size + next
        }
    }

    fun matches(model: ExactLpModel, identities: LpScopedRows): Boolean =
        n == model.n && rows.sameAuthority(identities)

    fun row(previous: Int): Int = rowMap[previous]
    fun column(previous: Int): Int = columnMap[previous]
}

internal fun ExactLpModel.compactLayout(remap: LpLayoutRemap): ExactLpModel = ExactLpModel(
    remap.retainedColumns.map { column ->
        columnEntries(column).mapNotNull { entry ->
            val next = remap.row(entry.row)
            if (next < 0) null else ExactLpEntry(next, entry.number)
        }
    },
    remap.retainedRows.map { rhs(it) },
    remap.retainedColumns.map { column(it) } + remap.retainedRows.map { column(n + it) },
    remap.retainedRows.map { row(it) },
    objective.withCosts(
        remap.retainedColumns.map { objective.cost(it) } + remap.retainedRows.map { objective.cost(n + it) },
    ),
)
