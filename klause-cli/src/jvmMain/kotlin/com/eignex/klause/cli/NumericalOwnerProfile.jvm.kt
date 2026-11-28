package com.eignex.klause.cli

import java.io.File
import java.io.PrintStream
import java.lang.management.ManagementFactory
import jdk.jfr.Event
import jdk.jfr.Name
import jdk.jfr.StackTrace
import kotlin.system.exitProcess

@Name("klause.NumericalOwnerInvocation")
@StackTrace(false)
private class NumericalOwnerInvocation : Event() {
    @JvmField var iteration: Int = 0
}

internal actual fun runNumericalOwnerProfile(args: Array<String>): Boolean {
    val directory = System.getenv("KLAUSE_LAB_PROFILE_DIR")?.let(::File) ?: return false
    val ledger = directory.resolve("numerical-invocations.tsv")
    ledger.writeText("invocation\twallNanos\tthreadCpuNanos\tstatus\n")
    val original = System.out
    val thread = ManagementFactory.getThreadMXBean()
    System.setProperty("klause.bench.owner-phases", "true")
    for (index in 1..3) {
        val capture = if (index < 3) PrintStream(directory.resolve("numerical-$index.stdout")) else null
        if (capture != null) System.setOut(capture)
        val event = NumericalOwnerInvocation().also { it.iteration = index }
        val threadStart = thread.currentThreadCpuTime
        val start = System.nanoTime()
        event.begin()
        val code = try {
            runCli(args)
        } finally {
            event.end()
            event.commit()
            System.setOut(original)
            capture?.close()
        }
        val elapsed = System.nanoTime() - start
        val cpu = thread.currentThreadCpuTime - threadStart
        ledger.appendText("$index\t$elapsed\t$cpu\t$code\n")
        if (code != 0) exitProcess(code)
    }
    return true
}
