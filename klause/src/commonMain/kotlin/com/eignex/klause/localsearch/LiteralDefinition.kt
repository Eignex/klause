package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep.SweepNode
import com.eignex.klause.solver.Assignment
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.unaryMinus

internal class LiteralIntDefinition(override val out: Int, val literal: Int) : SweepNode {
    override val outIsBool: Boolean get() = false
    override val intInputs: IntArray get() = emptyIntArray()
    override val boolInputs: IntArray = intArrayOf(Lit.variable(literal))

    override fun eval(assignment: Assignment, domains: Array<IntDomain>): Long {
        val raw = assignment.boolValue(Lit.variable(literal))
        val holds = if (Lit.isPositive(literal)) raw else !raw
        return domains[out].clamp(if (holds) 1L else 0L)
    }
}

internal sealed class UnaryPredicateDefinition(
    override val out: Int,
    val input: Int,
    val value: Long,
    val op: LinearOp,
) : SweepNode {
    override val outIsBool: Boolean get() = true
    override val intInputs: IntArray = intArrayOf(input)
    override val boolInputs: IntArray get() = emptyIntArray()

    fun holds(inputValue: Long): Boolean = when (op) {
        LinearOp.EQ -> inputValue == value
        LinearOp.NE -> inputValue != value
        LinearOp.LE -> inputValue <= value
        LinearOp.GE -> inputValue >= value
    }

    override fun eval(assignment: Assignment, domains: Array<IntDomain>): Long =
        if (holds(assignment.intValue(input))) 1L else 0L
}

internal class EqualityPredicateDefinition(out: Int, input: Int, value: Long) :
    UnaryPredicateDefinition(out, input, value, LinearOp.EQ)

internal class ComparisonPredicateDefinition(out: Int, input: Int, value: Long, op: LinearOp) :
    UnaryPredicateDefinition(out, input, value, op)

internal fun literalDefinitions(
    problem: Problem,
    hints: IntArray,
    nodes: List<SweepNode>,
    cancellation: ExecutionControl = ExecutionControl.Never,
): List<SweepNode> {
    if (cancellation()) return emptyList()
    val hinted = BooleanArray(problem.numIntVars)
    for (v in hints) {
        if (cancellation.definitionStopped()) return emptyList()
        if (v in hinted.indices) hinted[v] = true
    }
    val elementResults = BooleanArray(problem.numIntVars)
    for (node in nodes) {
        if (cancellation.definitionStopped()) return emptyList()
        if (node is ElementResultDefinition || node is SweepNode.ElementDef) elementResults[node.out] = true
    }
    val channelRows = BooleanArray(problem.numFactors)
    val channels = ArrayList<LiteralIntDefinition>()
    for (i in problem.factors.indices) {
        if (cancellation.definitionStopped()) return emptyList()
        val row = (problem.factors[i] as? Linear)?.takeIf { it.isReifiedIntegerRow } ?: continue
        if (row.op != LinearOp.EQ || row.vars.size != 1 || !hinted[row.vars[0]]) continue
        if (elementResults[row.vars[0]]) continue
        val constants = row.integerConstants ?: continue
        if (constants.coeff(0) != 1L || constants.bound !in 0L..1L) continue
        val variable = row.vars[0]
        val bounds = problem.intBounds
        if (!bounds.hasLower(variable) || !bounds.hasUpper(variable) ||
            bounds.lower(variable) < 0L || bounds.upper(variable) > 1L
        ) continue
        val literal = Lit.make(row.activatorBoolVar, constants.bound == 1L)
        channels.add(LiteralIntDefinition(row.vars[0], literal))
        channelRows[i] = true
    }
    if (channels.isEmpty()) return orderedDefinitions(problem, nodes, cancellation)
    val counts = IntArray(problem.numBoolVars)
    val sources = arrayOfNulls<Linear>(problem.numBoolVars)
    for (i in problem.factors.indices) {
        if (cancellation.definitionStopped()) return emptyList()
        if (channelRows[i]) continue
        val factor = problem.factors[i]
        for (b in factor.boolVars) {
            if (cancellation.definitionStopped()) return emptyList()
            counts[b]++
        }
        val row = (factor as? Linear)?.takeIf { it.isReifiedIntegerRow } ?: continue
        if (row.vars.size != 1) continue
        if (unaryPredicateSpec(row, problem) != null) sources[row.activatorBoolVar] = row
    }
    val predicates = ArrayList<UnaryPredicateDefinition>()
    val claimed = BooleanArray(problem.numBoolVars)
    for (channel in channels) {
        if (cancellation.definitionStopped()) return emptyList()
        val b = Lit.variable(channel.literal)
        val row = sources[b] ?: continue
        if (counts[b] != 1 || claimed[b]) continue
        val (op, value) = unaryPredicateSpec(row, problem) ?: continue
        predicates.add(if (op == LinearOp.EQ) EqualityPredicateDefinition(b, row.vars[0], value)
        else ComparisonPredicateDefinition(b, row.vars[0], value, op))
        claimed[b] = true
    }
    return orderedDefinitions(problem, nodes + predicates + channels, cancellation)
}

private val NEG_LONG_MIN = -bigIntOf(Long.MIN_VALUE)

private fun unaryPredicateSpec(row: Linear, problem: Problem): Pair<LinearOp, Long>? {
    val constants = row.integerConstants
    if (constants != null) {
        val coeff = constants.coeff(0)
        if (coeff != 1L && coeff != -1L) return null
        if (coeff == -1L && (constants.bound == Long.MIN_VALUE ||
                !problem.intBounds.hasLower(row.vars[0]) || problem.intBounds.lower(row.vars[0]) == Long.MIN_VALUE)
        ) return null
        val reversed = coeff == -1L
        val value = if (reversed) -constants.bound else constants.bound
        val op = if (reversed) when (row.op) {
            LinearOp.LE -> LinearOp.GE
            LinearOp.GE -> LinearOp.LE
            else -> row.op
        } else row.op
        return op to value
    }
    val wide = row.wideConstants ?: return null
    if (row.op == LinearOp.LE && wide.exactCoeff(0) == -BIG_ONE && wide.bound == NEG_LONG_MIN) {
        return LinearOp.GE to Long.MIN_VALUE
    }
    return null
}
