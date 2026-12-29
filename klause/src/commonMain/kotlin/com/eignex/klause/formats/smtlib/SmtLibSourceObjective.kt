package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.VarRemap
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.solver.objective.affineObjectiveOrNull
import com.eignex.klause.util.ExecutionControl

internal fun SmtLibPolynomialProblem.bindObjective(
    source: SmtLibProblem,
    cancellation: ExecutionControl,
): SmtLibProblem {
    fun mapping(names: Map<String, Int>, retained: Map<String, Int>): IntArray {
        val canonical = retained.mapKeys { smtSymbol(it.key) }
        return names.keys.map {
            cancellation.polynomialSourceCheckpoint()
            canonical.getValue(it)
        }.toIntArray()
    }
    val remap = VarRemap(mapping(boolVarNames, source.boolVarNames), mapping(intVarNames, source.intVarNames),
        mapping(realVarNames, source.realVarNames))
    val original = requireNotNull(objective).remap(remap)
    val affine = with(source.model) {
        original.affineObjectiveOrNull(numBoolVars, numIntVars, numRealVars) {
            cancellation.polynomialSourceCheckpoint(1)
        }
    }
    return source.copy(objective = affine, quadraticObjective = if (affine == null) original else null)
}

internal fun SmtLibProblem.hasDeclaredAffineObjective(): Boolean {
    val objective = objective ?: return false
    fun declared(values: LongArray, names: Map<String, Int>): Boolean {
        val ids = names.values.toSet()
        return values.indices.all { values[it] == 0L || it in ids }
    }
    val reals = realVarNames.values.toSet()
    return declared(objective.intCoefficientValues, intVarNames) &&
        declared(objective.boolWeightValues, boolVarNames) && objective.realCoefficientValues.indices.all {
            objective.realCoefficientValues[it] == 0.0 || it in reals
        }
}
