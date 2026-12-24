package com.eignex.klause.formats.mps

import com.eignex.klause.ir.ObjectiveSense

// A model that minimizes nothing.
internal fun mpsModel(variables: List<MpsVar>, vararg rows: MpsConstraint): MpsModel = MpsModel(
    "m",
    ObjectiveSense.MINIMIZE,
    MpsObjective("", IntArray(0), DoubleArray(0), 0.0),
    variables,
    rows.toList(),
)
