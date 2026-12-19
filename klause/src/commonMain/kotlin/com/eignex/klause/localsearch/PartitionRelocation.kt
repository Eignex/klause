package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap

internal class PartitionRelocation(
    private val state: LocalSearchState,
    private val plan: PartitionSequence,
) {
    private val oldLabels = IntArray(plan.members.size)
    private val newLabels = IntArray(plan.members.size)
    private val renamed = IntArray(plan.members.size + 2)
    val numGroups: Int = readLabels()

    private fun readLabels(): Int {
        var groups = 0
        for (i in plan.members.indices) {
            state.checkScoringWork()
            val members = plan.members[i]
            val value = if (members.isEmpty()) 1L else state.assignment.intValue(members[0])
            if (value < 1L || value > groups + 1L) return 0
            oldLabels[i] = value.toInt()
            groups = maxOf(groups, value.toInt())
        }
        return groups
    }

    fun offer(component: Int, target: Int, sink: MoveSink) {
        if (numGroups == 0 || target !in 1..numGroups + 1 || oldLabels[component] == target) return
        canonicalLabels(component, target)
        val proposal = PartitionMove(state, sink, plan, newLabels)
        if (!proposal.addLabels() || !proposal.addPrefixes() || !proposal.addChannels()) return
        sink.addCompound(proposal.parts)
    }

    private fun canonicalLabels(component: Int, target: Int) {
        renamed.fill(0)
        var next = 1
        for (i in oldLabels.indices) {
            state.checkScoringWork()
            val raw = if (i == component) target else oldLabels[i]
            if (renamed[raw] == 0) renamed[raw] = next++
            newLabels[i] = renamed[raw]
        }
    }
}

private class PartitionMove(
    private val state: LocalSearchState,
    private val sink: MoveSink,
    private val plan: PartitionSequence,
    private val newLabels: IntArray,
) {
    val parts = ArrayList<Move>()
    private val changedInputs = IntArrayList()
    private val prefixes = MutableIntIntMap()
    private val indicators = MutableIntIntMap()
    private val binaryChannels = MutableIntIntMap()

    fun addLabels(): Boolean {
        for (i in plan.members.indices) {
            val value = newLabels[i].toLong()
            for (variable in plan.members[i]) {
                state.checkScoringWork()
                if (state.assignment.intValue(variable) == value) continue
                if (!addOutput(variable, value)) return false
                changedInputs.add(variable)
            }
        }
        return changedInputs.size > 0
    }

    fun addPrefixes(): Boolean {
        var maximum = 0
        for (position in plan.prefixes.indices) {
            state.checkScoringWork()
            maximum = maxOf(maximum, newLabels[plan.positionClass[position]])
            val variable = plan.prefixes[position]
            if (state.assignment.intValue(variable) == maximum.toLong()) continue
            if (!addOutput(variable, maximum.toLong())) return false
            prefixes.put(variable, maximum)
            changedInputs.add(variable)
        }
        return true
    }

    fun addChannels(): Boolean {
        val seen = IntHashSet()
        for (i in 0 until changedInputs.size) {
            for (id in state.projection.intOccurrences[changedInputs[i]]) {
                state.checkScoringWork()
                val row = (state.problem.factors[id] as? Linear)?.takeIf { it.isReifiedIntegerRow } ?: continue
                if (!seen.add(id)) continue
                val truth = equalityTruth(row) ?: continue
                if (!addIndicator(row.activatorBoolVar, truth)) return false
            }
        }
        return true
    }

    private fun equalityTruth(row: Linear): Boolean? {
        if (row.op != LinearOp.EQ && row.op != LinearOp.NE) return null
        val constants = row.integerConstants ?: return null
        val vars = row.vars
        val equal = when (vars.size) {
            1 -> when (constants.coeff(0)) {
                1L -> finalValue(vars[0]) == constants.bound
                -1L -> constants.bound != Long.MIN_VALUE && finalValue(vars[0]) == -constants.bound
                else -> return null
            }
            2 -> {
                if (constants.bound != 0L ||
                    (!unitDifference(vars, constants, vars[0], vars[1]) &&
                        !unitDifference(vars, constants, vars[1], vars[0]))
                ) return null
                finalValue(vars[0]) == finalValue(vars[1])
            }
            else -> return null
        }
        return equal == (row.op == LinearOp.EQ)
    }

    private fun finalValue(variable: Int): Long {
        val index = plan.classByVariable.getOrDefault(variable, -1)
        if (index >= 0) return newLabels[index].toLong()
        val prefix = prefixes.getOrDefault(variable, -1)
        return if (prefix >= 0) prefix.toLong() else state.assignment.intValue(variable)
    }

    private fun addIndicator(variable: Int, truth: Boolean): Boolean {
        val value = if (truth) 1 else 0
        val previous = indicators.getOrDefault(variable, -1)
        if (previous >= 0) return previous == value
        indicators.put(variable, value)
        if (state.assignment.boolValue(variable) == truth) return true
        if (!sink.allowsDefinedBool(variable)) return false
        if (sink.allowsBool(variable)) parts.add(Move.BoolFlip(variable))
        for (id in state.projection.boolOccurrences[variable]) {
            state.checkScoringWork()
            val row = (state.problem.factors[id] as? Linear)?.takeIf { it.isReifiedIntegerRow } ?: continue
            if (!addBinaryChannel(row, truth)) return false
        }
        return true
    }

    private fun addBinaryChannel(row: Linear, truth: Boolean): Boolean {
        if (row.op != LinearOp.EQ || row.vars.size != 1) return true
        val constants = row.integerConstants ?: return true
        if (constants.coeff(0) != 1L || constants.bound !in 0L..1L) return true
        val variable = row.vars[0]
        val domain = state.rootDomains[variable]
        if (domain.min < 0L || domain.max > 1L) return true
        val value = if (truth) constants.bound else 1L - constants.bound
        if (plan.classByVariable.containsKey(variable) || prefixes.containsKey(variable)) {
            return finalValue(variable) == value
        }
        val previous = binaryChannels.getOrDefault(variable, -1)
        if (previous >= 0) return previous.toLong() == value
        binaryChannels.put(variable, value.toInt())
        return addOutput(variable, value)
    }

    private fun addOutput(variable: Int, value: Long): Boolean {
        if (state.assignment.intValue(variable) == value) return true
        if (value !in state.rootDomains[variable] || !state.assumptions.deductions.admitsInt(variable, value) ||
            !sink.allowsDefinedInt(variable)
        ) return false
        if (sink.allowsInt(variable)) parts.add(Move.IntSet(variable, value))
        return true
    }
}
