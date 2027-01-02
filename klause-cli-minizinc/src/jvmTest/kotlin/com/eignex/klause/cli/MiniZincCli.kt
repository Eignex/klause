package com.eignex.klause.cli

import com.eignex.klause.cli.command.parseSolveOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.minizinc.MINIZINC_PROFILE
import com.eignex.klause.cli.mode.MiniZincMode

internal fun acceptedCli(vararg args: String): String = acceptedCli(MINIZINC_PROFILE, *args)

internal fun solveFlatZinc(model: String, vararg args: String): String {
    val source = sourceFile(".fzn", model)
    val parsed = parseSolveOptions(arrayOf(*args))
    val options = parsed.copy(
        engine = parsed.engine ?: "cp",
        parallel = parsed.parallel ?: 1,
        randomSeed = parsed.randomSeed ?: 17,
    )
    val context = RunContext(options)
    val session = MiniZincMode.newSession()
    val solvable = session.load(source.absolutePath, context)
    return captureStdout { SolveCore.solve(solvable, context, session.output(context)) }
}
