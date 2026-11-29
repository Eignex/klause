package com.eignex.klause.lp.engine

internal data class LpGuardActivity(val depth: Int, val active: Boolean)

internal data class LpRowIdentity(
    val id: Long,
    val depth: Int?,
    val active: Boolean = true,
    val suspendedAt: Int? = null,
    val guardHistory: List<LpGuardActivity>? = null,
) {
    val retained: Boolean get() = active || suspendedAt != null || guardHistory != null
}

internal class LpScopedRows(entries: List<LpRowIdentity>, val lastId: Long) {
    private val identities = entries.toList()
    private val indices by lazy { identities.withIndex().associate { it.value.id to it.index } }
    private val deepestRetraction = identities.maxOfOrNull { row ->
        row.guardHistory?.lastOrNull()?.depth ?: if (row.active) row.depth ?: 0 else row.suspendedAt ?: 0
    } ?: 0
    private var weightedStorage: LpLayoutStorage? = null
    private var layoutWeight: LpLayoutWeight? = null
    val size: Int get() = identities.size
    val activeCount: Int = identities.count { it.active }
    val retainedCount: Int = identities.count { it.retained }
    val retiredCount: Int get() = size - retainedCount
    val hasGuards: Boolean = identities.any { it.guardHistory != null }
    val guardTrailUnits: Long = identities.sumOf { 2L * (it.guardHistory?.size ?: 0) }
    fun hasStableActivityAt(depth: Int): Boolean = retiredCount == 0 && deepestRetraction <= depth

    init {
        require(lastId >= -1L)
        require(identities.all { it.id in 0..lastId && (it.depth == null || it.depth >= 0) })
        require(
            identities.all {
                it.suspendedAt == null ||
                    (!it.active && it.suspendedAt > 0 && it.suspendedAt >= (it.depth ?: 0))
            },
        )
        require(identities.all { row ->
            val history = row.guardHistory
            history == null || (row.depth == null && row.suspendedAt == null &&
                row.active == (history.lastOrNull()?.active ?: false) &&
                history.all { it.depth >= 0 } && history.zipWithNext().all { (a, b) -> a.depth < b.depth })
        })
        require(identities.zipWithNext().all { (a, b) -> a.id < b.id })
    }

    fun row(index: Int): LpRowIdentity = identities[index]
    fun index(id: Long): Int = indices[id] ?: -1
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

    fun append(
        ids: List<Long>,
        depth: Int?,
        permanent: Set<Long> = emptySet(),
        guarded: Set<Long> = emptySet(),
    ): LpScopedRows = if (ids.isEmpty()) {
        this
    } else {
        LpScopedRows(identities + ids.map { id ->
            if (id in guarded) LpRowIdentity(id, null, guardHistory = listOf(LpGuardActivity(depth ?: 0, true)))
            else LpRowIdentity(id, if (id in permanent) null else depth)
        }, ids.last())
    }

    fun changeGuards(updates: Map<Int, Boolean>, depth: Int): LpScopedRows = LpScopedRows(
        identities.mapIndexed { index, row ->
            val desired = updates[index]
            if (desired == null || desired == row.active) row else {
                val history = requireNotNull(row.guardHistory)
                val inherited = if (history.lastOrNull()?.depth == depth) history.dropLast(1) else history
                val next = if (desired == (inherited.lastOrNull()?.active ?: false)) inherited
                else inherited + LpGuardActivity(depth, desired)
                row.copy(active = desired, guardHistory = next)
            }
        },
        lastId,
    )

    fun deactivate(indices: Set<Int>): LpScopedRows = LpScopedRows(
        identities.mapIndexed { index, row ->
            if (index in indices) row.copy(active = false, suspendedAt = null) else row
        },
        lastId,
    )

    fun suspend(indices: Set<Int>, depth: Int): LpScopedRows = LpScopedRows(
        identities.mapIndexed { index, row ->
            if (index in indices && row.active) {
                // A row created in this scope cannot reappear after the scope ends.
                row.copy(active = false, suspendedAt = depth.takeUnless { row.depth == it })
            } else {
                row
            }
        },
        lastId,
    )

    fun popped(targetDepth: Int): LpScopedRows {
        if (targetDepth >= deepestRetraction) return this
        val next = identities.map { row ->
            val guard = row.guardHistory
            when {
                guard != null && (guard.lastOrNull()?.depth ?: 0) > targetDepth -> {
                    val history = guard.takeWhile { it.depth <= targetDepth }
                    row.copy(active = history.lastOrNull()?.active ?: false, guardHistory = history)
                }
                row.depth != null && row.depth > targetDepth -> row.copy(active = false, suspendedAt = null)
                row.suspendedAt != null && row.suspendedAt > targetDepth -> row.copy(active = true, suspendedAt = null)
                else -> row
            }
        }
        return if (next == identities) this else LpScopedRows(next, lastId)
    }

    fun compact(): LpScopedRows = LpScopedRows(identities.filter { it.retained }, lastId)

    companion object {
        fun initial(size: Int): LpScopedRows = LpScopedRows(List(size) { LpRowIdentity(it.toLong(), null) }, size - 1L)
    }
}

internal class LpScopedRow(
    val id: Long,
    coefficients: List<Pair<Int, ExactLpNumber>>,
    val rhs: ExactLpNumber,
    val logical: ExactLpColumn,
    val metadata: ExactLpRow = ExactLpRow(),
    val cost: ExactLpNumber = ExactLpNumber.of(0L),
) {
    private val terms = coefficients.toList()
    val coefficientCount: Int get() = terms.size
    fun coefficients(): List<Pair<Int, ExactLpNumber>> = terms.toList()

    fun validFor(model: ExactLpModel): Boolean = validFor(model.n)

    fun validFor(structuralColumns: Int): Boolean = id >= 0L && logical.origin.value.isZero &&
        terms.all { it.first in 0 until structuralColumns } &&
        terms.zipWithNext().all { (a, b) -> a.first < b.first } &&
        (!metadata.strict || logical.bounds.lower?.number?.value?.isZero == true)
}

internal data class LpStructuralColumn(val column: ExactLpColumn, val cost: ExactLpNumber = ExactLpNumber.of(0L))

internal class LpLayoutRemap(
    private val n: Int,
    private val rows: LpScopedRows,
    retainedColumns: List<Int> = List(n) { it },
) {
    private val rowMap = IntArray(rows.size) { -1 }
    private val columnMap = IntArray(n + rows.size) { -1 }
    val retainedColumns: List<Int> = retainedColumns.toList()
    val retainedRows: List<Int> = (0 until rows.size).filter { rows.row(it).retained }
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

internal fun ExactLpModel.appendScopedRow(row: LpScopedRow): ExactLpModel = appendScopedRows(emptyList(), listOf(row))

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
