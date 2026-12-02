package com.eignex.klause.bench.profile

import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class ProjectedBinarySearch(
    private val center: String,
    private val radius: Int,
    rows: List<SourceInequality>,
    estimates: List<SourceInequality>,
    private val refutedFlips: IntArray,
    private val stop: ExecutionControl,
    private val charge: (Long, Long) -> Boolean,
    excludeRedundantRows: Boolean = false,
) {
    private data class ScoringRow(val initial: Double, val changes: DoubleArray, val estimate: Boolean)
    private data class Pose(val flips: Long, val values: DoubleArray, val violations: Int,
        val loss: Double, val previousFailures: Int, val objective: Double)
    private val ordering = compareBy<Pose>(
        { it.violations }, { it.loss }, { it.previousFailures }, { it.objective }, { it.flips },
    )
    private val exactRows = if (excludeRedundantRows) rows.filterNot(::redundantAtRadius) else rows
    val redundantRows: Int = rows.size - exactRows.size
    private val scoring = exactRows.map { scoring(it, false) } + estimates.map { scoring(it, true) }
    private val fixed = exactRows.fold(0L) { mask, row -> mask or fixedBit(row) }

    init {
        require(center.length in 1..63 && radius in 1..center.length && refutedFlips.size == center.length)
    }

    fun next(preferredDistance: Int, excluded: Set<String>): String? {
        if (scoring.any { !it.initial.isFinite() || it.changes.any { value -> !value.isFinite() } }) return null
        val initial = score(0L, scoring.map { it.initial }.toDoubleArray(), 0)
        var retained = listOf(initial)
        var backup: Pose? = null
        for (distance in 1..radius) {
            val seen = hashSetOf<Long>()
            val candidates = mutableListOf<Pose>()
            for (base in retained) {
                for (id in center.indices) {
                    if (stop()) return null
                    val bit = 1L shl id
                    if ((base.flips or fixed) and bit != 0L || !seen.add(base.flips or bit)) continue
                    if (!charge(8L * (scoring.size + 1), 96L + 8L * scoring.size)) return null
                    val values = DoubleArray(scoring.size) { i -> base.values[i] + scoring[i].changes[id] }
                    candidates += score(base.flips or bit, values, base.previousFailures + refutedFlips[id])
                }
            }
            retained = candidates.sortedWith(ordering).take(24)
            for (pose in retained) {
                if (stop()) return null
                if (pose.violations != 0) break
                val bits = bits(pose.flips)
                if (bits in excluded || !satisfies(bits)) continue
                if (distance == preferredDistance) return bits
                if (backup == null || ordering.compare(pose, backup) < 0) backup = pose
                break
            }
        }
        return backup?.let { bits(it.flips) }
    }

    private fun redundantAtRadius(row: SourceInequality): Boolean {
        val coefficients = row.coefficients
        val entries = coefficients.size.toLong() + 1L
        if (row.strict || stop() || !charge(16L * entries * (1L + radius), 32L * entries)) return false
        var maximum = BigFraction.ZERO
        val increasing = mutableListOf<BigFraction>()
        for ((coordinate, value) in coefficients) {
            if (coordinate.kind != SourceCoordinate.Kind.Integer || coordinate.id !in center.indices) return false
            val active = center[coordinate.id] == '1'
            if (active) maximum += value
            val change = if (active) value.negated() else value
            if (change > BigFraction.ZERO) increasing += change
        }
        increasing.sortWith { left, right -> right.compareTo(left) }
        for (increase in increasing.take(radius)) maximum += increase
        return maximum <= row.rhs
    }

    private fun fixedBit(row: SourceInequality): Long {
        val term = row.coefficients.entries.singleOrNull() ?: return 0L
        if (term.key.kind != SourceCoordinate.Kind.Integer) return 0L
        val id = term.key.id
        val flipped = if (center[id] == '1') BigFraction.ZERO else term.value
        return if (flipped > row.rhs) 1L shl id else 0L
    }

    private fun scoring(row: SourceInequality, estimate: Boolean): ScoringRow {
        val changes = DoubleArray(center.length)
        var initial = -row.rhs.toDouble()
        val coefficients = row.coefficients
        for ((coordinate, value) in coefficients) {
            if (coordinate.kind != SourceCoordinate.Kind.Integer) continue
            val signed = value.toDouble()
            if (center[coordinate.id] == '1') {
                initial += signed
                changes[coordinate.id] = -signed
            } else changes[coordinate.id] = signed
        }
        if (estimate) return ScoringRow(initial, changes, true)
        val scale = changes.fold(1.0) { largest, value -> maxOf(largest, kotlin.math.abs(value)) }
        for (id in changes.indices) changes[id] /= scale
        return ScoringRow(initial / scale, changes, false)
    }

    private fun score(flips: Long, values: DoubleArray, previousFailures: Int): Pose {
        var violations = 0
        var loss = 0.0
        var objective = Double.NEGATIVE_INFINITY
        for (index in values.indices) {
            val value = values[index]
            if (scoring[index].estimate) objective = maxOf(objective, value)
            else if (value > 1e-10) {
                violations++
                loss += value
            }
        }
        return Pose(flips, values, violations, loss, previousFailures, objective)
    }

    private fun bits(flips: Long): String = buildString(center.length) {
        for ((id, bit) in center.withIndex()) {
            append(if (flips and (1L shl id) == 0L) bit else if (bit == '1') '0' else '1')
        }
    }

    private fun satisfies(bits: String): Boolean = exactRows.all { row ->
        val coefficients = row.coefficients
        if (stop() || !charge(16L * (coefficients.size + 1), 0)) return false
        val activity = coefficients.entries.fold(BigFraction.ZERO) { sum, (coordinate, coefficient) ->
            if (bits[coordinate.id] == '1') sum + coefficient else sum
        }
        activity <= row.rhs
    }
}
