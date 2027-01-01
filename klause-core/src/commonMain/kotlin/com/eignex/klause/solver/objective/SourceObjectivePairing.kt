package com.eignex.klause.solver.objective

import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec

internal class SourceObjectivePairing(
    val owner: Any,
    private val source: Problem,
    private val native: LinearObjective,
) {
    private val exact by lazy {
        // Copies may pad the source arrays with zeroes, but cannot name new coordinates.
        for (i in source.numBoolVars until native.boolWeightValues.size) {
            requirePaired(native.boolWeightValues[i] == 0L)
        }
        for (i in source.numIntVars until native.intCoefficientValues.size) {
            requirePaired(native.intCoefficientValues[i] == 0L)
        }
        for (i in source.numRealVars until native.realCoefficientValues.size) {
            requirePaired(native.realCoefficientValues[i] == 0.0)
        }
        native.toQuadraticObjectiveSpec()
    }

    private fun requirePaired(zero: Boolean) {
        require(zero) { "compiled objective uses an unpaired coordinate" }
    }

    fun original(objective: LinearObjective): QuadraticObjectiveSpec {
        requireNative(objective)
        return exact
    }

    fun copied(previous: LinearObjective, replacement: LinearObjective): SourceObjectivePairing {
        requireNative(previous)
        return SourceObjectivePairing(owner, source, replacement.coefficientSnapshot())
    }

    fun negated(): SourceObjectivePairing = SourceObjectivePairing(owner, source, native.negated())

    private fun requireNative(objective: LinearObjective) {
        require(objective == native) {
            "objective coefficients do not retain their compiled pairing"
        }
    }
}
