package com.eignex.klause.localsearch

import com.eignex.klause.ir.LinearOp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.subExactOrNull

private class RepairGoal(val variable: Int, val target: Long, val op: LinearOp)

internal fun extremumRepair(
    state: LocalSearchState,
    output: Int,
    target: Long,
    allows: (Int) -> Boolean,
): Map<Int, Long>? {
    val net = state.invariants ?: return null
    if (!net.hasExtremumRepair(output)) return null
    val writes = LinkedHashMap<Int, Long>()
    fun value(v: Int): Long = writes[v] ?: state.assignment.intValue(v)
    fun satisfies(value: Long, goal: Long, op: LinearOp): Boolean = when (op) {
        LinearOp.EQ -> value == goal
        LinearOp.GE -> value >= goal
        LinearOp.LE -> value <= goal
        LinearOp.NE -> false
    }
    // Each branch only appends fresh writes. Unwind its suffix without copying the path at every depth.
    val trail = IntArrayList()
    fun restore(mark: Int) {
        while (trail.size > mark) {
            writes.remove(trail.last())
            trail.truncateTo(trail.size - 1)
        }
    }
    suspend fun DeepRecursiveScope<RepairGoal, Boolean>.operand(
        input: FunctionalObjective.Operand,
        goal: Long,
        requirement: LinearOp,
    ): Boolean = if (input.varId < 0) {
        satisfies(input.const, goal, requirement)
    } else {
        callRecursive(RepairGoal(input.varId, goal, requirement))
    }

    val solve = DeepRecursiveFunction<RepairGoal, Boolean> repair@{ request ->
        state.checkScoringWork()
        val v = request.variable
        val goal = request.target
        val op = request.op
        val domain = state.rootDomains[v]
        if (op == LinearOp.EQ && goal !in domain) return@repair false
        if ((op == LinearOp.GE && domain.max < goal) || (op == LinearOp.LE && domain.min > goal)) return@repair false
        if (state.assumptions.isFrozenInt(v) && !satisfies(state.assignment.intValue(v), goal, op)) return@repair false
        val definition = net.intDefinition(v)
        if (definition == null) {
            if (value(v) in domain && satisfies(value(v), goal, op)) return@repair true
            if (!allows(v) || writes.containsKey(v)) return@repair false
            var candidate = domain.clamp(goal)
            if (op == LinearOp.GE && candidate < goal) candidate = domain.higher(goal)
            if (op == LinearOp.LE && candidate > goal) candidate = domain.lower(goal)
            trail.add(v)
            writes[v] = candidate
            return@repair true
        }
        if (satisfies(value(v), goal, op)) {
            val current = definition.compute {
                state.checkScoringWork()
                value(it)
            }
            if (satisfies(current, goal, op)) return@repair true
        }
        val mark = trail.size
        when (definition) {
            is FunctionalObjective.Extreme -> {
                val bound = if (definition.max) LinearOp.LE else LinearOp.GE
                if (op == bound) {
                    if (definition.ins.all { operand(it, goal, bound) }) return@repair true
                } else {
                    for (witness in definition.ins) {
                        restore(mark)
                        if (op == LinearOp.EQ) {
                            val valid = definition.ins.all {
                                operand(it, goal, if (it === witness) LinearOp.EQ else bound)
                            }
                            if (valid) return@repair true
                        } else if (operand(witness, goal, op)) {
                            return@repair true
                        }
                    }
                }
            }

            is FunctionalObjective.Lin -> {
                if (definition.outCoeff != 1L && definition.outCoeff != -1L) return@repair false
                val residuals = definition.residuals(state, goal, ::value) ?: return@repair false
                for (k in definition.ins.indices) {
                    state.checkScoringWork()
                    if (!residuals.valid[k]) continue
                    val operand = definition.ins[k]
                    val coefficient = definition.coeffs[k]
                    if (operand.varId < 0 || coefficient == 0L) continue
                    restore(mark)
                    try {
                        val rhs = residuals.values[k]
                        if (rhs == Long.MIN_VALUE && coefficient == -1L) continue
                        val positiveSlope = (coefficient > 0L) != (definition.outCoeff > 0L)
                        val requirement = when {
                            op == LinearOp.EQ -> LinearOp.EQ
                            (op == LinearOp.GE) == positiveSlope -> LinearOp.GE
                            else -> LinearOp.LE
                        }
                        var candidate = rhs / coefficient
                        val remainder = rhs % coefficient
                        if (remainder != 0L) {
                            if (requirement == LinearOp.EQ) continue
                            val positiveQuotient = (rhs > 0L) == (coefficient > 0L)
                            if (requirement == LinearOp.GE && positiveQuotient) candidate = addExact(candidate, 1L)
                            if (requirement == LinearOp.LE && !positiveQuotient) candidate = subExact(candidate, 1L)
                        }
                        if (callRecursive(RepairGoal(operand.varId, candidate, requirement))) return@repair true
                    } catch (_: CheckedLongOverflowException) {
                        // An overflowing inverse proposal cannot certify a reachable Long target.
                    }
                }
            }

            else -> return@repair false
        }
        restore(mark)
        return@repair false
    }
    if (!solve(RepairGoal(output, target, LinearOp.EQ)) || writes.isEmpty()) return null
    // Shared inputs can undo another branch's target; verify the complete maintained cone.
    val evaluation = state.extremumEvaluation ?: ExtremumEvaluation(net).also { state.extremumEvaluation = it }
    return writes.takeIf { evaluation.reaches(state, writes, output, target) }
}

private class Residuals(size: Int) {
    val values = LongArray(size)
    val valid = BooleanArray(size)
}

// For each omitted term, preserve the checked left-to-right subtraction order. Even when the full
// row overflows, omitting one product can leave an entirely representable calculation.
private fun FunctionalObjective.Lin.residuals(
    state: LocalSearchState,
    goal: Long,
    value: (Int) -> Long,
): Residuals? {
    var prefix = subExactOrNull(c, mulExactOrNull(outCoeff, goal) ?: return null) ?: return null
    val result = Residuals(ins.size)
    var last = -1
    for (i in ins.indices) {
        state.checkScoringWork()
        result.values[i] = prefix
        last = i
        val term = mulExactOrNull(coeffs[i], ins[i].value(value)) ?: break
        prefix = subExactOrNull(prefix, term) ?: break
    }

    // [low, high] contains exactly the starting values that survive every subtraction in the suffix.
    // The suffix sum itself may wrap, but subtracting it from an admitted prefix gives the exact Long.
    var low = Long.MIN_VALUE
    var high = Long.MAX_VALUE
    var suffix = 0L
    for (i in ins.indices.reversed()) {
        state.checkScoringWork()
        if (i <= last && result.values[i] in low..high) {
            result.valid[i] = true
            result.values[i] -= suffix
        }
        val term = mulExactOrNull(coeffs[i], ins[i].value(value)) ?: break
        if (term > 0L) {
            low = addExactOrNull(low, term) ?: break
            high = saturatedAdd(high, term)
        } else {
            low = saturatedAdd(low, term)
            high = addExactOrNull(high, term) ?: break
        }
        suffix += term
    }
    return result
}

internal class ExtremumEvaluation(private val net: InvariantNetwork) {
    private val traversal = DefinitionTraversal(net)
    private val touched = IntArrayList()
    private val noBooleans = IntArrayList(0)
    private val evaluated = MutableIntLongMap()

    fun reaches(state: LocalSearchState, writes: Map<Int, Long>, output: Int, target: Long): Boolean {
        try {
            return evaluate(state, writes, output, target)
        } finally {
            // Clear only this proposal, even when a scoring stop interrupts the forward sweep.
            for (i in 0 until touched.size) evaluated.remove(touched[i])
            touched.clear()
        }
    }

    private fun evaluate(state: LocalSearchState, writes: Map<Int, Long>, output: Int, target: Long): Boolean {
        for ((variable, value) in writes) {
            state.checkScoringWork()
            touched.add(variable)
            evaluated.put(variable, value)
        }
        fun read(variable: Int): Long {
            state.checkScoringWork()
            return evaluated.getOrDefault(variable, state.assignment.intValue(variable))
        }
        val reader = ::read

        // Inline the lookup across wide extrema so their operand ids and values stay unboxed.
        fun compute(definition: FunctionalObjective.Node): Long =
            if (definition is FunctionalObjective.Extreme) definition.extremum(::read) else definition.compute(reader)

        // A proposed write may change an element index, so the current assignment cannot filter readers.
        val affected = net.affectedNodes(touched, noBooleans, null, traversal)
        for (position in 0 until affected.size) {
            val writer = net.node(affected[position]) as? DefinitionalSweep.SweepNode.IntDef ?: continue
            if (state.assumptions.isFrozenInt(writer.out)) continue
            touched.add(writer.out)
            evaluated.put(writer.out, state.rootDomains[writer.out].clamp(compute(writer.node)))
        }
        val definition = net.intDefinition(output) ?: return false
        return compute(definition) == target && read(output) == target
    }
}
