package com.eignex.klause.cli

import com.eignex.klause.cli.mip.MIP_PROFILE

internal fun runCli(args: Array<String>): Int = runCli(args, MIP_PROFILE)

internal fun acceptedCli(vararg args: String): String = acceptedCli(MIP_PROFILE, *args)

internal fun refusedCli(vararg args: String): String = refusedCli(MIP_PROFILE, *args)

internal fun solveSource(suffix: String, text: String, vararg args: String): String =
    solveSource(MIP_PROFILE, suffix, text, *args)

internal fun solveMip(
    text: String,
    vararg args: String,
    suffix: String = ".mps",
    engine: String? = "cp",
): String {
    val selection = if (engine == null) emptyArray() else arrayOf("-e", engine)
    return solveSource(suffix, text, "-p", "1", *selection, *args)
}

internal val functionWork = arrayOf("--param", "nra-work-limit=100000")

internal fun solveLp(text: String, vararg args: String, engine: String = "cp"): String =
    solveNumerical(".lp", text, *args, engine = engine)

internal fun solveNumerical(suffix: String, text: String, vararg args: String, engine: String = "cp"): String =
    solveMip(text, "--param", "node-limit=100", *args, suffix = suffix, engine = engine)

// An LP source with one general constraint. A section without content is left out, except `Subject To`.
internal fun lpSource(
    constraint: String,
    vararg bounds: String,
    maximize: String? = null,
    minimize: String? = null,
    row: String? = null,
    generals: String? = null,
    binaries: String? = null,
): String = listOfNotNull(
    maximize?.let { "Maximize\n    $it" },
    minimize?.let { "Minimize\n    $it" },
    "Subject To",
    row?.let { "    $it" },
    bounds.takeIf { it.isNotEmpty() }?.joinToString("\n    ", prefix = "Bounds\n    "),
    "General Constraints\n    $constraint",
    generals?.let { "Generals\n    $it" },
    binaries?.let { "Binaries\n    $it" },
    "End",
).joinToString("\n")

internal fun reportedObjective(output: String): Double =
    output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()
