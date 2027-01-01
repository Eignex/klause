package com.eignex.klause.cli.output

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.ObjectiveSense

@InternalKlauseApi
val ObjectiveSense?.boundDirection: String get() = if (this == ObjectiveSense.MINIMIZE) "lower" else "upper"

// The status of an optimum approached without limit and attained by no point.
@InternalKlauseApi
val ObjectiveSense?.unattainedStatus: String
    get() = if (this == ObjectiveSense.MINIMIZE) "unattained-infimum" else "unattained-supremum"

@InternalKlauseApi
fun objectiveBoundFields(sense: ObjectiveSense?, value: String, strict: Boolean): List<String> = listOf(
    "objectiveBoundDirection=${sense.boundDirection}", "objectiveBound=$value", "objectiveBoundStrict=$strict",
)
