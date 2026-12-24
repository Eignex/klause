package com.eignex.klause.lp.engine

internal fun separateRows(
    count: Int,
    coefficient: Long,
    relation: Relation,
    rhs: Long,
    extend: LpBuilder.() -> Unit = {},
    column: LpBuilder.() -> Int,
): LpModel = LpBuilder().apply {
    repeat(count) { addRow(intArrayOf(column()), longArrayOf(coefficient), relation, rhs) }
    extend()
}.build(Sense.MINIMIZE)

internal fun separateRealRows(
    count: Int,
    relation: Relation,
    rhs: Double,
    extend: LpBuilder.() -> Unit = {},
    column: LpBuilder.() -> Int,
): LpModel = LpBuilder().apply {
    repeat(count) { addRealRow(intArrayOf(column()), doubleArrayOf(1.0), relation, rhs) }
    extend()
}.build(Sense.MINIMIZE)

// The first block has two rows, every other block one.
internal fun unevenComponents(blocks: Int = 3): LpModel = LpBuilder().apply {
    repeat(blocks) { addVar(0L, 5L, cost = 1L) }
    addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 1L)
    addRow(intArrayOf(0), longArrayOf(1L), Relation.GE, 2L)
    for (column in 1 until blocks) addRow(intArrayOf(column), longArrayOf(2L), Relation.GE, 1L)
}.build(Sense.MINIMIZE)
