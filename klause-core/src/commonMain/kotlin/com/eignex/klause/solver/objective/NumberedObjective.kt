package com.eignex.klause.solver.objective

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.solution.Sample
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList

// An objective can turn an otherwise independent declaration into a decision. A score without
// a support contract can observe every declaration, as can a separate admission predicate.
@InternalKlauseApi
class NumberedObjective(val problem: Problem, val objective: Objective, val mapping: VarRemap?)

@InternalKlauseApi
fun Problem.bindNumberedObjective(objective: Objective): NumberedObjective? {
    val layout = requireNotNull(sourceLayout)
    if (objective is LinearObjective && objective.booleanLayout === layout) {
        return NumberedObjective(this, objective, null)
    }
    val support = when {
        objective is LinearObjective -> {
            val ids = IntArrayList()
            for (id in objective.boolWeightValues.indices) if (objective.boolWeightValues[id] != 0L) ids.add(id)
            ids.toIntArray()
        }
        objective is ScopedObjective && objective !is SelectiveObjective -> objective.support.boolIds
        else -> null
    }
    val target = layout.including(support)
    val privateColumns = numBoolVars - layout.active
    if (privateColumns > Lit.MAX_BOOL_VARS - target.active) return null
    val width = target.active + privateColumns
    val score = if (objective is LinearObjective) {
        val weights = LongArray(width)
        for (id in checkNotNull(support)) weights[target.column(id)] = objective.boolWeightValues[id]
        objective.copy(boolWeights = weights).inBooleanLayout(target, objective::evaluateExact)
    } else objective
    if (target === layout) return NumberedObjective(this, score, null)
    val columns = IntArray(numBoolVars) { id ->
        if (id < layout.active) target.column(layout.sourceId(id)) else target.active + (id - layout.active)
    }
    val mapping = VarRemap.takeCoordinates(columns, emptyIntArray())
    val expanded = copy(
        numBoolVars = width, sourceLayout = target, factors = Array(factors.size) { factors[it].remap(mapping) },
    )
    return NumberedObjective(expanded, score, mapping)
}

@InternalKlauseApi
class NumberedScoreLift(
    private val scope: NumberedBooleanScope,
    private val inner: ScoreLift? = null,
) : ScoreLift {
    override val movesColumns: Boolean get() = true

    override fun lift(sample: Sample): Sample? {
        val point = if (inner == null) sample else inner.lift(sample) ?: return null
        return scope.lift(point)
    }

    override fun support(source: ObjectiveSupport): ObjectiveSupport? {
        val columns = IntArray(source.boolIds.size) { scope.layout.column(source.boolIds[it]) }
        val support = ObjectiveSupport(columns, source.intIds, source.realIds)
        return if (inner == null) support else inner.support(support)
    }

    override fun box(reduced: ObjectiveBox): LiftedBox {
        val view = inner?.box(reduced)
        val compact = view ?: reduced
        return object : LiftedBox, ObjectiveBox by compact {
            override val sound: Boolean get() = view?.sound != false
            override fun boolValue(variable: Int): Boolean? {
                val column = scope.layout.column(variable)
                return if (column < 0) null else compact.boolValue(column)
            }
        }
    }
}
