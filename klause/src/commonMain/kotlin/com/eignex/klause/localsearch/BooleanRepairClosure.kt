package com.eignex.klause.localsearch

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList

internal class PreparedBooleanRepairs(val closure: BooleanRepairClosure?)

internal class BooleanRepairClosure private constructor(
    private val edgeStarts: IntArray,
    private val edgeTargets: IntArray,
    private val units: IntArray,
    private val clauseStarts: IntArray,
    private val clauseLiterals: IntArray,
    private val occurrenceStarts: IntArray,
    private val occurrenceClauses: IntArray,
    private val frozen: ByteArray,
    private val stamps: IntArray,
    private val values: BooleanArray,
    private val queue: IntArray,
    private val seedStamps: IntArray,
    private val seedParity: BooleanArray,
    private val seeds: IntArray,
    private val inconsistent: Boolean,
    private val support: BooleanSupportRepairs?,
    private val repairWork: WorkMeter?,
) {
    private var epoch = 0
    private var end = 0
    private var unitHead = 0
    private var unitTail = 0
    private var supportHead = 0
    private var supportTail = 0
    private var operationsBeforePoll = 0

    companion object {
        private const val CANCELLATION_BATCH = 256

        fun preparation(state: LocalSearchState): Sequence<PreparedBooleanRepairs?> = sequence {
            val problem = state.problem
            if (problem.numIntVars != 0 || problem.numRealVars != 0 ||
                state.invariants?.hasBooleanLiterals != true || problem.numBoolVars > Int.MAX_VALUE / 2
            ) {
                yield(PreparedBooleanRepairs(null))
                return@sequence
            }
            for ((index, factor) in problem.factors.withIndex()) {
                if (factor !is Clause) {
                    yield(PreparedBooleanRepairs(null))
                    return@sequence
                }
                if ((index + 1) % 256 == 0) yield(null)
            }
            val size = problem.numBoolVars
            val frozen = ByteArray(size)
            yield(null)
            for (variable in 0 until size) {
                state.assumptions.boolValueOrNull(variable)?.let {
                    frozen[variable] = (if (it) 2 else 1).toByte()
                }
                if ((variable + 1) % 256 == 0) yield(null)
            }
            val literalCount = size * 2
            val edgeCounts = IntArray(literalCount)
            yield(null)
            val occurrenceCounts = IntArray(literalCount)
            yield(null)
            val units = IntArrayList()
            val binaryPairs = IntArrayList()
            val clauseStartsList = IntArrayList()
            val clauseLiteralsList = IntArrayList()
            val residual = IntArrayList()
            var inconsistent = false
            var visits = 0
            for ((index, factor) in problem.factors.withIndex()) {
                residual.clear()
                var satisfied = false
                for (literal in (factor as Clause).literals) {
                    val pinned = frozen[Lit.variable(literal)].toInt()
                    if (pinned == 0) residual.add(literal) else if (Lit.evaluate(literal, pinned == 2)) {
                        satisfied = true
                        break
                    }
                    if (++visits % 256 == 0) yield(null)
                }
                if (!satisfied) when (residual.size) {
                    0 -> inconsistent = true
                    1 -> units.add(residual[0])
                    2 -> {
                        val a = residual[0]
                        val b = residual[1]
                        edgeCounts[Lit.negate(a)]++
                        edgeCounts[Lit.negate(b)]++
                        binaryPairs.add(a)
                        binaryPairs.add(b)
                    }
                    else -> {
                        clauseStartsList.add(clauseLiteralsList.size)
                        for (position in 0 until residual.size) {
                            val literal = residual[position]
                            clauseLiteralsList.add(literal)
                            occurrenceCounts[Lit.negate(literal)]++
                            if (++visits % 256 == 0) yield(null)
                        }
                    }
                }
                if ((index + 1) % 256 == 0) yield(null)
            }
            val clauseCount = clauseStartsList.size
            clauseStartsList.add(clauseLiteralsList.size)
            val clauseStarts = clauseStartsList.toIntArray()
            yield(null)
            val clauseLiterals = clauseLiteralsList.toIntArray()
            yield(null)
            val edgeStarts = IntArray(literalCount + 1)
            yield(null)
            var edgeTotal = 0
            for (literal in 0 until literalCount) {
                edgeStarts[literal] = edgeTotal
                edgeTotal += edgeCounts[literal]
                edgeCounts[literal] = edgeStarts[literal]
                if ((literal + 1) % 256 == 0) yield(null)
            }
            edgeStarts[literalCount] = edgeTotal
            val edgeTargets = IntArray(edgeTotal)
            yield(null)
            var pairCursor = 0
            while (pairCursor < binaryPairs.size) {
                val a = binaryPairs[pairCursor]
                val b = binaryPairs[pairCursor + 1]
                edgeTargets[edgeCounts[Lit.negate(a)]++] = b
                edgeTargets[edgeCounts[Lit.negate(b)]++] = a
                pairCursor += 2
                if (pairCursor % 512 == 0) yield(null)
            }
            val occurrenceStarts = IntArray(literalCount + 1)
            yield(null)
            var occurrenceTotal = 0
            for (literal in 0 until literalCount) {
                occurrenceStarts[literal] = occurrenceTotal
                occurrenceTotal += occurrenceCounts[literal]
                occurrenceCounts[literal] = occurrenceStarts[literal]
                if ((literal + 1) % 256 == 0) yield(null)
            }
            occurrenceStarts[literalCount] = occurrenceTotal
            val occurrenceClauses = IntArray(occurrenceTotal)
            yield(null)
            for (row in 0 until clauseCount) {
                val from = clauseStarts[row]
                val to = clauseStarts[row + 1]
                for (pos in from until to) {
                    val literal = clauseLiterals[pos]
                    occurrenceClauses[occurrenceCounts[Lit.negate(literal)]++] = row
                    if (++visits % 256 == 0) yield(null)
                }
            }
            val stamps = IntArray(size)
            yield(null)
            val values = BooleanArray(size)
            yield(null)
            val queue = IntArray(size)
            yield(null)
            val seedStamps = IntArray(size)
            yield(null)
            val seedParity = BooleanArray(size)
            yield(null)
            val seeds = IntArray(size)
            yield(null)
            val support = if (clauseCount > 0) {
                val rows = IntArray(clauseCount + 1)
                yield(null)
                val clauseStamps = IntArray(clauseCount)
                yield(null)
                val unitRows = IntArray(clauseCount + 1)
                yield(null)
                val unitStamps = IntArray(clauseCount)
                yield(null)
                val breakStamps = IntArray(size)
                yield(null)
                val breakScores = IntArray(size)
                yield(null)
                val objectiveStamps = IntArray(size)
                yield(null)
                val objectiveScores = DoubleArray(size)
                yield(null)
                BooleanSupportRepairs(rows, clauseStamps, unitRows, unitStamps,
                    breakStamps, breakScores, objectiveStamps, objectiveScores)
            } else null
            yield(PreparedBooleanRepairs(BooleanRepairClosure(
                edgeStarts, edgeTargets, units.toIntArray(), clauseStarts, clauseLiterals,
                occurrenceStarts, occurrenceClauses, frozen, stamps, values, queue,
                seedStamps, seedParity, seeds, inconsistent, support,
                state.repairWork,
            )))
        }
    }

    fun beginScoringBatch() {
        support?.beginBatch()
    }

    fun closeInto(state: LocalSearchState, moves: List<Move>, sink: MoveSink, cancellation: ExecutionControl) {
        beginScoringBatch()
        for (move in moves) {
            if (cancellation.isCancelled()) return
            when (val closed = close(state, move, cancellation)) {
                is Move.BoolFlip -> sink.addBoolFlip(closed.varId)
                is Move.Compound -> sink.addCompound(closed.parts)
                null -> Unit
                else -> error("Boolean closure returned a non-Boolean move")
            }
        }
    }

    fun close(state: LocalSearchState, move: Move, cancellation: ExecutionControl): Move? {
        if (inconsistent) return null
        operationsBeforePoll = 0
        if (interrupted(cancellation)) return null
        if (epoch == Int.MAX_VALUE) {
            stamps.fill(0)
            seedStamps.fill(0)
            support?.clauseStamps?.fill(0)
            support?.unitStamps?.fill(0)
            epoch = 1
        } else epoch++
        end = 0
        unitHead = 0
        unitTail = 0
        supportHead = 0
        supportTail = 0
        var seedCount = 0
        val parts = if (move is Move.Compound) move.parts else listOf(move)
        for (part in parts) {
            if (interrupted(cancellation)) return null
            if (part !is Move.BoolFlip) return move
            val variable = part.varId
            if (seedStamps[variable] != epoch) {
                seedStamps[variable] = epoch
                seedParity[variable] = true
                seeds[seedCount++] = variable
            } else seedParity[variable] = !seedParity[variable]
        }
        for (literal in units) {
            if (interrupted(cancellation)) return null
            if (!force(literal)) return null
        }
        for (index in 0 until seedCount) {
            if (interrupted(cancellation)) return null
            val variable = seeds[index]
            if (seedParity[variable] && !force(Lit.make(variable, !state.assignment.boolValue(variable)))) return null
        }
        val supportState = state.takeIf { support != null && it.cost == 0L }
        if (!expand(cancellation, supportState)) return null
        val closed = ArrayList<Move>()
        for (index in 0 until end) {
            if (interrupted(cancellation)) return null
            val literal = queue[index]
            val variable = Lit.variable(literal)
            if (state.assignment.boolValue(variable) != Lit.isPositive(literal) &&
                state.invariants?.isDefinedBool(variable) != true
            ) closed.add(Move.BoolFlip(variable))
        }
        val result = when (closed.size) {
            0 -> null
            1 -> closed.single()
            else -> Move.Compound(closed)
        }
        if (supportState != null && result != null) {
            if (cancellation.isCancelled()) return null
            if (state.netDelta(result) != 0L) return null
        }
        return result.takeUnless { cancellation.isCancelled() }
    }

    private fun interrupted(cancellation: ExecutionControl): Boolean {
        repairWork?.charge(1L)
        // Nested short clauses share the same bounded graph-visit window.
        if (operationsBeforePoll-- > 0) return false
        operationsBeforePoll = CANCELLATION_BATCH - 1
        return cancellation.isCancelled()
    }

    private fun force(literal: Int): Boolean {
        val variable = Lit.variable(literal)
        val value = Lit.isPositive(literal)
        val pinned = frozen[variable].toInt()
        if (pinned != 0 && (pinned == 2) != value) return false
        if (stamps[variable] == epoch) return values[variable] == value
        stamps[variable] = epoch
        values[variable] = value
        queue[end++] = literal
        return true
    }

    private fun expand(cancellation: ExecutionControl, supportState: LocalSearchState?): Boolean {
        var cursor = 0
        val scratch = support
        while (cursor < end || unitHead != unitTail || supportHead != supportTail) {
            // Coalescing a row's pending falsifications avoids rescanning it for every forced literal.
            // Mandatory rows reach their fixpoint before any heuristic supporter is chosen.
            while (cursor < end || unitHead != unitTail) {
                while (cursor < end) {
                    if (interrupted(cancellation)) return false
                    if (!expandLiteral(queue[cursor++], cancellation, supportState != null)) return false
                }
                if (unitHead != unitTail && scratch != null) {
                    if (interrupted(cancellation)) return false
                    val row = scratch.unitRows[unitHead]
                    unitHead++
                    if (unitHead == scratch.unitRows.size) unitHead = 0
                    scratch.unitStamps[row] = 0
                    if (!expandClause(row, cancellation, null)) return false
                }
            }
            if (supportHead != supportTail && scratch != null) {
                if (interrupted(cancellation)) return false
                val row = scratch.rows[supportHead]
                supportHead++
                if (supportHead == scratch.rows.size) supportHead = 0
                scratch.clauseStamps[row] = 0
                if (!expandClause(row, cancellation, supportState)) return false
            }
        }
        return !cancellation.isCancelled()
    }

    private fun expandLiteral(literal: Int, cancellation: ExecutionControl, withSupport: Boolean): Boolean {
        for (pos in edgeStarts[literal] until edgeStarts[literal + 1]) {
            if (interrupted(cancellation)) return false
            if (!force(edgeTargets[pos])) return false
        }
        val from = occurrenceStarts[literal]
        val to = occurrenceStarts[literal + 1]
        if (from == to) return true
        val pending = checkNotNull(support)
        for (pos in from until to) {
            if (interrupted(cancellation)) return false
            val row = occurrenceClauses[pos]
            if (pending.unitStamps[row] != epoch) {
                pending.unitStamps[row] = epoch
                pending.unitRows[unitTail] = row
                unitTail++
                if (unitTail == pending.unitRows.size) unitTail = 0
            }
            if (withSupport && pending.clauseStamps[row] != epoch) {
                pending.clauseStamps[row] = epoch
                pending.rows[supportTail] = row
                supportTail++
                if (supportTail == pending.rows.size) supportTail = 0
            }
        }
        return true
    }

    // Unforced live values are not premises for a proposal's unit consequences.
    private fun expandClause(
        row: Int, cancellation: ExecutionControl, supportState: LocalSearchState?,
    ): Boolean {
        val from = clauseStarts[row]
        val to = clauseStarts[row + 1]
        var unknown = 0
        var last = Lit.NONE
        var supported = false
        for (pos in from until to) {
            if (interrupted(cancellation)) return false
            val literal = clauseLiterals[pos]
            val variable = Lit.variable(literal)
            val value = if (stamps[variable] == epoch) {
                if (values[variable]) 2 else 1
            } else frozen[variable].toInt()
            if (value == 0) {
                unknown++
                last = literal
                if (supportState != null && Lit.evaluate(literal, supportState.assignment.boolValue(variable))) {
                    supported = true
                }
                if (unknown > 1 && supportState == null) return true
            } else if (Lit.evaluate(literal, value == 2)) return true
        }
        if (unknown < 2) return unknown == 1 && force(last)
        if (supportState == null || supported) return true
        val scratch = checkNotNull(support)
        var chosen = Lit.NONE
        var bestBreak = Int.MAX_VALUE
        var bestObjective = Double.POSITIVE_INFINITY
        for (pos in from until to) {
            if (interrupted(cancellation)) return false
            val literal = clauseLiterals[pos]
            val variable = Lit.variable(literal)
            if (stamps[variable] == epoch || frozen[variable].toInt() != 0 ||
                supportState.invariants?.isDefinedBool(variable) == true
            ) continue
            if (cancellation.isCancelled()) return false
            val score = scratch.breakScore(supportState, variable)
            if (score > bestBreak) continue
            if (cancellation.isCancelled()) return false
            val objectiveDelta = scratch.objectiveDelta(supportState, variable)
            if (chosen == Lit.NONE || score < bestBreak || objectiveDelta < bestObjective) {
                chosen = literal
                bestBreak = score
                bestObjective = objectiveDelta
            }
        }
        if (chosen == Lit.NONE) return false
        // A replacement supporter is a heuristic choice, not an entailed literal.
        return force(chosen)
    }
}

private class BooleanSupportRepairs(
    val rows: IntArray,
    val clauseStamps: IntArray,
    val unitRows: IntArray,
    val unitStamps: IntArray,
    private val breakStamps: IntArray,
    private val breakScores: IntArray,
    private val objectiveStamps: IntArray,
    private val objectiveScores: DoubleArray,
) {
    private var epoch = 0

    fun beginBatch() {
        // Reversible grading sees one live assignment throughout a source's proposal batch.
        if (epoch == Int.MAX_VALUE) {
            breakStamps.fill(0)
            objectiveStamps.fill(0)
            epoch = 1
        } else epoch++
    }

    fun breakScore(state: LocalSearchState, variable: Int): Int {
        if (epoch == 0 || breakStamps[variable] != epoch) {
            breakScores[variable] = state.breakScore(Move.BoolFlip(variable))
            breakStamps[variable] = epoch
        }
        return breakScores[variable]
    }

    fun objectiveDelta(state: LocalSearchState, variable: Int): Double {
        if (epoch == 0 || objectiveStamps[variable] != epoch) {
            objectiveScores[variable] = state.shaping.objective?.let {
                state.objectiveDelta(it, Move.BoolFlip(variable))
            } ?: 0.0
            objectiveStamps[variable] = epoch
        }
        return objectiveScores[variable]
    }
}
