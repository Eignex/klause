package com.eignex.klause.bench.metric

import java.io.File
import java.util.concurrent.TimeUnit

internal object DeadlineDumps {
    private val offsetsMs = longArrayOf(1000, 5000, 11000, 19000, 28000, 38000, 49000, 62000, 90000)

    fun start(process: Process, report: File, started: Long, deadlineMs: Long): Thread =
        Thread({
            for (offsetMs in offsetsMs) {
                val targetNanos = TimeUnit.MILLISECONDS.toNanos(deadlineMs + offsetMs)
                val waited = System.nanoTime() - started
                if (process.waitFor((targetNanos - waited).coerceAtLeast(0), TimeUnit.NANOSECONDS)) break
                val stamp = TimeUnit.NANOSECONDS.toMillis(System.nanoTime() - started)
                val file = report.resolve("deadline-dump-$stamp.txt")
                val result = runCatching { dump(process, file, stamp) }
                result.exceptionOrNull()?.let { file.appendText("\nCapture failed: $it\n") }
            }
        }, "deadline stack observer").apply {
            isDaemon = true
            start()
        }

    private fun dump(process: Process, file: File, stamp: Long) {
        val launcher = process.toHandle()
        val java = launcher.takeIf(::isJava) ?: launcher.descendants().use { children ->
            children.filter(::isJava).findFirst().orElse(null)
        }
        file.writeText("elapsedMs=$stamp launcherPid=${launcher.pid()} javaPid=${java?.pid()}\n")
        if (java == null) return
        val tasks = File("/proc/${java.pid()}/task").listFiles().orEmpty().sortedBy { it.name.toLong() }
        for (task in tasks) {
            val stat = runCatching {
                "${task.resolve("comm").readText().trim()} ${task.resolve("schedstat").readText().trim()}"
            }.getOrNull() ?: continue
            file.appendText("tid=${task.name} $stat\n")
        }
        val jcmd = File(System.getProperty("java.home"), "bin/jcmd")
        val capture = ProcessBuilder(jcmd.path, "-J-XX:ActiveProcessorCount=1", "-J-Xmx64m",
            java.pid().toString(), "Thread.print", "-l")
            .redirectErrorStream(true).redirectOutput(ProcessBuilder.Redirect.appendTo(file)).start()
        if (!capture.waitFor(3, TimeUnit.SECONDS)) {
            capture.destroyForcibly().waitFor(1, TimeUnit.SECONDS)
            file.appendText("\nThread.print exceeded 3 seconds\n")
        } else {
            file.appendText("\nThread.print exit=${capture.exitValue()}\n")
        }
    }

    private fun isJava(process: ProcessHandle): Boolean =
        process.info().command().orElse("").substringAfterLast('/') == "java"
}
