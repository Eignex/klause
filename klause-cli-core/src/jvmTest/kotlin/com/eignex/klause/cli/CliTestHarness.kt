package com.eignex.klause.cli

import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.cli.stats.RunTimes
import java.io.File
import java.io.InputStream
import kotlin.test.assertEquals
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

// A file that holds `text` until the JVM exits.
fun sourceFile(suffix: String, text: String): File = File.createTempFile("klause-source", suffix).apply {
    deleteOnExit()
    writeText(text)
}

// The standard output of a CLI run under `profile` that exits with code 0.
fun acceptedCli(profile: CliProfile, vararg args: String): String {
    var code = -1
    val output = captureStdout { code = runCli(arrayOf(*args), profile) }
    assertEquals(0, code, output)
    return output
}

// The standard error of a CLI run under `profile` that exits with the usage error code 2.
fun refusedCli(profile: CliProfile, vararg args: String): String {
    var code = -1
    val error = captureStderr { code = runCli(arrayOf(*args), profile) }
    assertEquals(2, code, error)
    return error
}

// Runs the CLI under `profile` with `args` followed by the path of a file that holds `text`.
fun solveSource(profile: CliProfile, suffix: String, text: String, vararg args: String): String {
    val file = File.createTempFile("klause-source", suffix)
    try {
        file.writeText(text)
        return acceptedCli(profile, *args, file.absolutePath)
    } finally {
        file.delete()
    }
}

// Runs `block` with `text` on standard input and calls `onRead` when the input is first read.
fun <T> withStdin(text: String, onRead: () -> Unit, block: () -> T): T {
    val previous = System.`in`
    val bytes = text.byteInputStream()
    var unread = true
    System.setIn(object : InputStream() {
        override fun read(): Int = ByteArray(1).let { if (read(it, 0, 1) < 0) -1 else it[0].toInt() and 0xff }

        override fun read(b: ByteArray, off: Int, len: Int): Int {
            if (unread) onRead()
            unread = false
            return bytes.read(b, off, len)
        }
    })
    return try {
        block()
    } finally {
        System.setIn(previous)
    }
}

// A clock whose every reading asks `reading` for the time in milliseconds.
fun readingClock(reading: () -> Long): RunClock = RunClock(object : TimeSource.WithComparableMarks {
    override fun markNow(): ComparableTimeMark = ReadingMark(reading(), reading)
})

private class ReadingMark(private val at: Long, private val reading: () -> Long) : ComparableTimeMark {
    override fun elapsedNow(): Duration = (reading() - at).milliseconds
    override fun plus(duration: Duration): ComparableTimeMark =
        ReadingMark(at + duration.inWholeMilliseconds, reading)
    override fun minus(other: ComparableTimeMark): Duration = (at - (other as ReadingMark).at).milliseconds
    override fun equals(other: Any?): Boolean = other is ReadingMark && at == other.at
    override fun hashCode(): Int = at.hashCode()
}

// Reads the given milliseconds in order and then stays at the last.
fun scriptedClock(vararg readings: Long): RunClock {
    var next = 0
    return readingClock { readings[minOf(next++, readings.lastIndex)] }
}

// The times printed for each answer, in the order of the answers. No other test knows how they are printed.
fun printedTimes(text: String): List<RunTimes> {
    val printed = Regex("(solve|parse|total)Time[= ]([0-9.]+)").findAll(text)
        .map { it.groupValues[1] to (it.groupValues[2].toBigDecimal() * 1000.toBigDecimal()).toLong() }
    return printed.chunked(3) { it.toMap() }.map { ms ->
        val times = RunTimes(ms.getValue("parse"), ms.getValue("total"))
        assertEquals(times.solveMs, ms.getValue("solve"), "parse and solve should add up to the total")
        times
    }.toList()
}
