package com.eignex.klause.bench.profile

import com.eignex.klause.bench.report.Reports
import org.junit.jupiter.api.io.TempDir
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SolveTimingTest {
    @Test
    fun `solve timing should record each repeat of a smoke problem into timings json`(@TempDir out: File) {
        val timings = SolveTiming.measure(listOf("suite=wcnf-core", "problem=maxsat-tiny", "repeats=2"), out)
        assertEquals(2, timings.runs.size)
        assertTrue(timings.runs.all { it.feasible == true && it.proven && it.objective == 1.0 }, "$timings")
        val written = Reports.json.decodeFromString<SolveTiming.Timings>(File(out, "timings.json").readText())
        assertEquals(timings, written)
    }
}
