package com.eignex.klause.bench.runner

import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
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
    @CsvSource(
        "type-error, Error: type error: undefined identifier `is_output'",
        "type-error, Error: type error: no function or predicate with this signature found: int_search",
        "index-set-mismatch, Error: evaluation error: Index set mismatch. " +
            "Declared index sets of argument DSR are different",
        "undefined-evaluation, Error: result of evaluation is undefined: maximum of empty set is undefined",
        "assertion, Error: evaluation error: Assertion failed: n must be positive",
        "unsupported, Error: flattening error: set of float is not supported",
    )
    fun `compiler diagnostics should identify the source incompatibility`(reason: String, diagnostic: String) {
        assertEquals(reason, MiniZincCompileFailure.classify(diagnostic))
    }

    @ParameterizedTest
    @CsvSource(
        "1, Error: cannot open file 'missing.mzn'",
        "1, Error: evaluation error: out of memory",
        "1, Config exception: no solver with tag klause found",
        "137, Error: type error: undefined identifier",
    )
    fun `infrastructure failures should not quarantine a source`(exitCode: Int, diagnostic: String) {
        assertNull(failure(exitCode, diagnostic).incompatibility)
    }

    @Test
    fun `library identity should change when an included source changes`(@TempDir root: File) {
        File(root, "nested").mkdirs()
        val source = File(root, "nested/predicate.mzn").apply { writeText("predicate p() = true;") }
        val original = MiniZincCompatibility.treeHash(root)

        source.writeText("predicate p() = false;")

        assertNotEquals(original, MiniZincCompatibility.treeHash(root))
    }
}
