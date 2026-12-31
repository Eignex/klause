package com.eignex.klause.bench.runner

import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals
import kotlin.test.assertNull

class MiniZincCompatibilityTest {
    private val identity = MiniZincCompilerIdentity(
        version = "test",
        executable = "test",
        executableSha256 = "test",
        standardLibrary = "test",
        standardLibrarySha256 = "test",
        solverLibrarySha256 = "test",
        configurationSha256 = "test",
    )

    private fun failure(exitCode: Int, diagnostic: String, timeoutSec: Int? = null) =
        MiniZincCompileFailure(exitCode, diagnostic, identity, listOf("minizinc"), 7, mapOf("model" to "m"), timeoutSec)

    @Test
    fun `compiler timeout should be distinct from an infrastructure failure`() {
        val timeout = failure(137, "timed out", timeoutSec = 60)

        assertEquals("compile-timeout", timeout.incompatibility)
    }

    @ParameterizedTest
    @ValueSource(
        strings = [
            "Error: type error: undefined identifier `is_output'",
            "Error: type error: no function or predicate with this signature found: int_search",
        ],
    )
    fun `annotation failures should be source type incompatibilities`(diagnostic: String) {
        assertEquals("type-error", MiniZincCompileFailure.classify(diagnostic))
    }

    @Test
    fun `array index mismatch should be a source instance incompatibility`() {
        assertEquals(
            "index-set-mismatch",
            MiniZincCompileFailure.classify(
                "Error: evaluation error: Index set mismatch. Declared index sets of argument DSR are different",
            )
        )
    }

    @ParameterizedTest
    @ValueSource(
        strings = [
            "Error: result of evaluation is undefined: maximum of empty set is undefined",
            "Error: evaluation error: Assertion failed: n must be positive",
            "Error: flattening error: set of float is not supported",
        ],
    )
    fun `recognised compile rejections should get their own reason`(diagnostic: String) {
        val reason = MiniZincCompileFailure.classify(diagnostic)
        assertEquals(
            when {
                "undefined" in diagnostic -> "undefined-evaluation"
                "Assertion" in diagnostic -> "assertion"
                else -> "unsupported"
            },
            reason,
        )
    }

    @Test
    fun `unrecognised compile rejections should be generic compile errors`() {
        assertEquals("compile-error", failure(1, "Error: something new went wrong").incompatibility)
    }

    @ParameterizedTest
    @ValueSource(
        strings = [
            "Error: cannot open file 'missing.mzn'",
            "Error: evaluation error: out of memory",
            "Config exception: no solver with tag klause found",
        ],
    )
    fun `infrastructure failures should not quarantine a source`(diagnostic: String) {
        assertNull(failure(1, diagnostic).incompatibility)
    }

    @Test
    fun `library identity should change when an included source changes`(@TempDir root: File) {
        File(root, "nested").mkdirs()
        val source = File(root, "nested/predicate.mzn").apply { writeText("predicate p() = true;") }
        val original = MiniZincCompatibility.treeHash(root)

        source.writeText("predicate p() = false;")

        assertNotEquals(original, MiniZincCompatibility.treeHash(root))
    }

    @Test
    fun `abnormal compiler exits should not classify stale type diagnostics as source incompatibility`() {
        val failure = MiniZincCompileFailure(
            137,
            "Error: type error: undefined identifier",
            identity,
            emptyList(),
            0,
            emptyMap(),
        )

        assertNull(failure.incompatibility)
    }
}
