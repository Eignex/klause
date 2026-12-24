package com.eignex.klause.formats.mps

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.util.numbers.BigFraction
import kotlin.test.assertNotNull

// A model that minimizes nothing.
internal fun mpsModel(variables: List<MpsVar>, vararg rows: MpsConstraint): MpsModel = MpsModel(
    "m",
    ObjectiveSense.MINIMIZE,
    MpsObjective("", IntArray(0), DoubleArray(0), 0.0),
    variables,
    rows.toList(),
)

internal fun MpsModel.acceptedWitness(values: List<BigFraction>): LinearSourceWitness =
    assertNotNull(assertNotNull(toLinearSourceProblem()).checkMpsWitness(values))
