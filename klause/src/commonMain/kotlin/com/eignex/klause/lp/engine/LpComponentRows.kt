package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet

internal class LpComponentRowPlan(
    val model: LpModel,
    val parts: List<LpNeighborhood>,
    val ancestors: List<IntArray>,
    val columnMap: IntArray,
    val rowMap: IntArray,
)

internal class LpComponentRows(
    private val model: LpModel,
    private val parts: List<LpNeighborhood>,
    private val state: LpExactState,
    private val token: ExecutionControl,
    private val projection: LpProjectionMeter,
) {
    private class Group(val ancestors: IntArray, val added: IntArray, val columns: Int, val rows: Int)

    var decline = LpComponentEditDecline.UNAVAILABLE
        private set

    fun plan(admission: LpComponentAdmission?): LpComponentRowPlan? {
        if (!compatible()) return null
        val source = state.model
        val working = state.ownerWorkingModel(projection) ?: return null
        val groups = groups(appendedSupport(source)) ?: return null
        val blocks = groups.count { it.columns > 0 }
        if (blocks < 2) return declined(LpComponentEditDecline.CROSS_BLOCK)
        if (admission != null) {
            projection.reserve(groups.size.toLong() + 1L, 64L, matrix = false)
            val shape = LpComponentShape(
                blocks,
                source.m.toLong() * (source.n.toLong() + source.m + 1L),
                groups.sumOf { it.rows.toLong() * (it.columns.toLong() + it.rows + 1L) },
                128L * (checkNotNull(state.projectedMatrixNonzeros).toLong() + source.n + source.m + groups.size) +
                    4L * source.m,
            )
            if (!admission.accepts(shape)) return declined(LpComponentEditDecline.ADMISSION)
        }
        projection.reserve(source.n.toLong() + source.m, 4L * (source.n.toLong() + source.m), matrix = true)
        val columnMap = IntArray(source.n)
        val rowMap = IntArray(source.m) { -1 }
        val nextParts = ArrayList<LpNeighborhood>(groups.size)
        for (group in groups) {
            projection.poll()
            val part = restrict(working, group, rowMap) ?: return null
            nextParts += part
        }
        projection.reserve(groups.size * 16L * (32 - groups.size.countLeadingZeroBits()),
            groups.size * 128L, matrix = false)
        return LpComponentRowPlan(working, nextParts, groups.map { it.ancestors }, columnMap, rowMap)
    }

    private fun compatible(): Boolean {
        val previous = model.exactState ?: return false
        val source = state.model
        if (token()) return reject(LpComponentEditDecline.STOPPED)
        if (source.n != model.n) return reject(LpComponentEditDecline.COLUMNS)
        if (source.m <= model.m) return reject(LpComponentEditDecline.ROW_COUNT)
        for (column in 0 until model.n) {
            val values = source.columnEntries(column)
            val prefix = previous.model.columnEntries(column)
            if (values === prefix) {
                projection.reserve(1L, 0L, matrix = true)
                continue
            }
            projection.reserve(minOf(values.size.toLong(), prefix.size.toLong() + 1L) + 1L, 0L, matrix = true)
            if (values.size < prefix.size || prefix.indices.any { values[it] != prefix[it] } ||
                (values.size > prefix.size && values[prefix.size].row < model.m)
            ) {
                return reject(LpComponentEditDecline.MATRIX)
            }
        }
        projection.reserve(source.m.toLong() + source.n, (source.m.toLong() + source.n) * 16L, matrix = true)
        if ((0 until model.m).any { previous.rows.row(it).id != state.rows.row(it).id }) {
            return reject(LpComponentEditDecline.ROW_IDENTITY)
        }
        return true
    }

    private fun appendedSupport(source: ExactLpModel): Array<IntArrayList> {
        val count = source.m - model.m
        projection.reserve(count.toLong(), count * 64L, matrix = true)
        val support = Array(count) { IntArrayList(initialCapacity = 1) }
        for (column in 0 until source.n) {
            projection.reserve(1L, 0L, matrix = true)
            val entries = source.columnEntries(column)
            for (k in entries.indices.reversed()) {
                val entry = entries[k]
                if (entry.row < model.m) break
                projection.reserve(1L, 32L, matrix = true)
                if (!entry.number.value.isZero) support[entry.row - model.m].add(column)
            }
        }
        return support
    }

    private fun groups(support: Array<IntArrayList>): List<Group>? {
        val source = state.model
        projection.reserve(parts.size * 8L + source.n + source.m, parts.size * 256L + 16L * source.n + 16L * source.m,
            matrix = true)
        val owner = IntArray(source.n) { -1 }
        for (index in parts.indices) for (column in parts[index].cols) owner[column] = index
        val partition = IntDisjointSet(parts.size)
        val added = Array(parts.size) { IntArrayList() }
        for (index in support.indices) {
            projection.poll()
            val columns = support[index]
            if (columns.isEmpty()) return declined(LpComponentEditDecline.ROW_ONLY)
            val first = owner[columns[0]]
            if (first < 0) return declined(LpComponentEditDecline.CROSS_BLOCK)
            for (entry in 0 until columns.size) {
                projection.reserve(1L, 0L, matrix = true)
                val other = owner[columns[entry]]
                if (other < 0) return declined(LpComponentEditDecline.CROSS_BLOCK)
                partition.union(first, other)
            }
            added[first].add(model.m + index)
        }
        val byRoot = LinkedHashMap<Int, IntArrayList>()
        for (index in parts.indices) byRoot.getOrPut(partition.find(index)) { IntArrayList() }.add(index)
        return byRoot.values.map { ancestors ->
            val appended = IntArrayList()
            ancestors.forEach { ancestor -> added[ancestor].forEach { appended.add(it) } }
            val members = ancestors.toIntArray()
            Group(members, appended.toIntArray().sortedArray(),
                members.sumOf { parts[it].cols.size }, members.sumOf { parts[it].rows.size } + appended.size)
        }
    }

    private fun restrict(working: LpModel, group: Group, scratch: IntArray): LpNeighborhood? {
        val singleton = group.ancestors.singleOrNull()
        if (singleton != null && group.added.isEmpty()) {
            val previous = parts[singleton]
            val rebound = previous.rebindExact(state, token, projection) ?: return declined(
                if (token() || token.admission?.exhausted == true) LpComponentEditDecline.STOPPED
                else LpComponentEditDecline.REBIND_UNAVAILABLE,
            )
            return rebound
        }
        val sortWork = group.columns.toLong() * (32 - group.columns.countLeadingZeroBits()) +
            group.rows.toLong() * (32 - group.rows.countLeadingZeroBits())
        projection.reserve(sortWork + group.columns + group.rows,
            16L * (group.columns.toLong() + group.rows), matrix = true)
        val columns = IntArrayList()
        val selected = IntArrayList()
        for (ancestor in group.ancestors) {
            columns.addAll(parts[ancestor].cols)
            selected.addAll(parts[ancestor].rows)
        }
        selected.addAll(group.added)
        val sortedColumns = IntArrayList().apply { addAll(columns.toIntArray().sortedArray()) }
        val sortedRows = IntArrayList().apply { addAll(selected.toIntArray().sortedArray()) }
        var nonzeros = 0L
        sortedColumns.forEach { nonzeros += state.model.columnEntries(it).size.toLong() }
        projection.reserve(nonzeros * 8L + group.columns + group.rows,
            nonzeros * 128L + (group.columns.toLong() + group.rows) * 128L, matrix = true)
        if (singleton != null && group.added.isNotEmpty()) {
            extendLocal(parts[singleton], group.added)?.let { return it }
        }
        return working.restrictTo(sortedColumns, sortedRows, null, copyCosts = true, scratch)
    }

    private fun extendLocal(part: LpNeighborhood, added: IntArray): LpNeighborhood? {
        val before = part.model.exactState?.baseModel ?: return null
        val source = state.model
        val existingColumns = part.cols + IntArray(part.rows.size) { source.n + part.rows[it] }
        if (existingColumns.indices.any { before.column(it).origin != source.column(existingColumns[it]).origin }) {
            return null
        }
        val prefix = before.copy(
            rhs = part.rows.map { source.rhs(it) },
            columns = existingColumns.map { source.column(it) },
            rows = part.rows.map { source.row(it) },
            objective = ExactLpObjective(existingColumns.map { source.objective.cost(it) }),
        )
        val coefficients = Array(added.size) { ArrayList<Pair<Int, ExactLpNumber>>() }
        for (local in part.cols.indices) {
            if (local % 64 == 0) projection.poll()
            val entries = source.columnEntries(part.cols[local])
            for (index in entries.indices.reversed()) {
                val entry = entries[index]
                if (entry.row < model.m) break
                val appended = added.binarySearchInt(entry.row)
                if (appended >= 0) coefficients[appended].add(local to entry.number)
            }
        }
        val appended = added.mapIndexed { index, row ->
            LpScopedRow((prefix.m + index).toLong(), coefficients[index], source.rhs(row),
                source.column(source.n + row), source.row(row), source.objective.cost(source.n + row))
        }
        val child = prefix.appendScopedRows(emptyList(), appended)
        val rows = part.rows + added
        val rowIdentities = LpScopedRows(
            List(rows.size) { LpRowIdentity(it.toLong(), null, active = state.rows.row(rows[it]).active) },
            rows.size - 1L,
        )
        val childState = LpExactState(child, rows = rowIdentities)
        val working = childState.ownerWorkingModel() ?: return null
        return LpNeighborhood(working, part.colMap, rows, part.cols)
    }

    private fun reject(reason: LpComponentEditDecline): Boolean {
        decline = reason
        return false
    }

    private fun declined(reason: LpComponentEditDecline): Nothing? {
        reject(reason)
        return null
    }
}
