package com.eignex.klause.cli

import java.io.OutputStream
import java.io.PrintStream
import kotlin.system.exitProcess

/**
 * Build-time training run for the JVM distribution's AOT cache: solves every argument group, separated by
 * [GROUP_SEPARATOR], in one JVM so the recording covers each front-end and solver route the groups reach.
 */
internal object AotTraining {
    private const val GROUP_SEPARATOR = "::"

    @JvmStatic
    fun main(args: Array<String>) {
        val groups = args.fold(mutableListOf(mutableListOf<String>())) { groups, arg ->
            if (arg == GROUP_SEPARATOR) groups += mutableListOf<String>() else groups.last() += arg
            groups
        }.filter { it.isNotEmpty() }
        val solverOutput = System.out
        // Solver output is not the product of a training run; failures still report on stderr.
        System.setOut(PrintStream(OutputStream.nullOutputStream()))
        val failed = groups.filter { runCli(it.toTypedArray()) != 0 }
        System.setOut(solverOutput)
        if (failed.isNotEmpty()) {
            System.err.println("klause-cli AOT training failed for: ${failed.joinToString("; ") { it.joinToString(" ") }}")
            exitProcess(1)
        }
    }
}
