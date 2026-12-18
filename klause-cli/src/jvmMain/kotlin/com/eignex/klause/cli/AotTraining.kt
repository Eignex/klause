package com.eignex.klause.cli

import java.io.OutputStream
import java.io.PrintStream
import kotlin.system.exitProcess

// Build-time training run for the JVM distribution's AOT cache: solves every argument group separated by
// GROUP_SEPARATOR in one JVM so the recording covers each frontend and solver route the groups reach.
internal object AotTraining {
    private const val GROUP_SEPARATOR = "::"

    internal fun splitGroups(args: Array<String>): List<List<String>> =
        args.fold(mutableListOf(mutableListOf<String>())) { groups, arg ->
            if (arg == GROUP_SEPARATOR) groups += mutableListOf<String>() else groups.last() += arg
            groups
        }.filter { it.isNotEmpty() }

    internal fun run(args: Array<String>, runner: (Array<String>) -> Int = ::runCli): Boolean {
        val groups = splitGroups(args)
        val solverOutput = System.out
        // Solver output is not the product of a training run; failures still report on stderr.
        val failed = try {
            System.setOut(PrintStream(OutputStream.nullOutputStream()))
            groups.filter { runner(it.toTypedArray()) != 0 }
        } finally {
            System.setOut(solverOutput)
        }
        if (failed.isNotEmpty()) {
            val summary = failed.joinToString("; ") { it.joinToString(" ") }
            System.err.println("klause-cli AOT training failed for: $summary")
            return false
        }
        return true
    }

    @JvmStatic
    fun main(args: Array<String>) {
        if (!run(args)) exitProcess(1)
    }
}
