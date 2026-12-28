package com.eignex.klause.bench.profile

import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.long
import org.junit.jupiter.api.assertDoesNotThrow
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import org.junit.jupiter.params.provider.ValueSource
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class FinitePortfolioLpCaptureTest {
    @Test
    fun `admission depth rejects the wrong runtime numeric type`() {
        val original = admittedRecord()

        assertFailsWith<ClassCastException> {
            FinitePortfolioLpCapture.RootAdmissionRecord.read(original, original.disposition) { value, getter ->
                if (getter == "getResolvedBoundMaxDepth") Int.MAX_VALUE.toLong() + 1L
                else value.javaClass.getMethod(getter).invoke(value)
            }
        }
    }

    @ParameterizedTest
    @CsvSource("true,default", "true,aggressive", "true,'default,+cuts'", "false,default")
    fun `root ceiling accepts only an explicit default cap`(root: Boolean, value: String) {
        val options = captureOptions(false, "portfolio-policy" to "ordinary", "portfolio-progress" to "false",
            "captures" to "0", "capture-root-points" to "true", "lp-ceiling" to value,
            "capture-root-points" to root.toString())

        if (root && value == "default") {
            assertEquals(listOf("portfolio-progress=false"), FinitePortfolioLpCapture.parameters(options))
            assertEquals(LpEmphasis.DEFAULT, FinitePortfolioLpCapture.sourcePolicy(options).lpCeiling?.emphasis)
        } else assertFailsWith<IllegalArgumentException> { FinitePortfolioLpCapture.parameters(options) }
    }

    @Test
    fun `absent root ceiling preserves the uncapped policy`() {
        assertNull(FinitePortfolioLpCapture.sourcePolicy(emptyMap()).lpCeiling)
    }

    @ParameterizedTest
    @ValueSource(strings = ["valid-admitted", "valid-signed-policy", "schema", "disposition", "fraction"])
    fun `admission payload validation preserves detached scalars and visible failures`(variant: String) {
        val original = admittedRecord()
        val payload = when (variant) {
            "valid-signed-policy" -> original.copy(disposition = "NOT_CONSIDERED", baseCellCap = -1L,
                resolvedBounding = false, resolvedProbe = false, resolvedBoundMaxDepth = -1,
                resolvedRootMaxWork = -1L,
                resolvedRootWorkFraction = -0.5, resolvedLpWorkBudgetFraction = 2.0)
            "schema" -> original.copy(schema = 2)
            "disposition" -> original.copy(disposition = "NOT_CONSIDERED")
            "fraction" -> original.copy(resolvedRootWorkFraction = Double.NaN)
            else -> original
        }
        val window = FinitePortfolioLpCapture.RootPointWindow("any")

        window.observe("bt/lp-default", RootEvent(Any(), 1L, stage = "ADMISSION", disposition = payload.disposition,
            admission = payload), 1L)
        val snapshot = window.snapshot()

        if (variant.startsWith("valid-")) {
            assertEquals(0L, snapshot.failures)
            if (variant == "valid-signed-policy") {
                val json = snapshot.events.single().json().getValue("admission").jsonObject
                for (name in listOf("baseCellCap", "resolvedBoundMaxDepth",
                    "resolvedRootMaxWork")) {
                    assertEquals(-1L, json.getValue(name).jsonPrimitive.long)
                }
                assertEquals("-0.5", json.getValue("resolvedRootWorkFraction").jsonPrimitive.content)
                assertEquals("2.0", json.getValue("resolvedLpWorkBudgetFraction").jsonPrimitive.content)
            }
        } else {
            assertEquals(1L, snapshot.failures)
            assertEquals(1L, snapshot.admissionFailures)
            val unsupported = if (variant in setOf("schema", "fraction")) 1L else 0L
            assertEquals(unsupported, snapshot.admissionUnsupported)
            assertEquals("UNKNOWN", snapshot.owners.single().coverage)
            assertTrue(snapshot.events.isEmpty())
        }
    }

    @ParameterizedTest
    @CsvSource("false,1048576,true,reader", "false,1048576,true,bytes",
        "false,1048577,false,reader", "false,1048577,false,bytes",
        "true,2097152,true,reader", "true,2097152,true,bytes",
        "true,2097153,false,reader", "true,2097153,false,bytes",
        "true,1055074,true,reader", "true,1055074,true,bytes")
    fun `source input paths enforce the selected byte bound`(root: Boolean, size: Int,
        accepted: Boolean, path: String) {
        val bytes = ByteArray(size)
        val options = mapOf("capture-root-points" to root.toString(), "sha256" to sha256(bytes))

        fun read(): ByteArray = if (path == "reader") {
            bytes.inputStream().use { FinitePortfolioLpCapture.readSource(options, it) }
        } else {
            FinitePortfolioLpCapture.validateSource(options, bytes)
            bytes
        }

        if (accepted) assertContentEquals(bytes, read())
        else assertFailsWith<IllegalArgumentException> { read() }
    }

    @ParameterizedTest
    @CsvSource("false,reader", "false,bytes", "true,reader", "true,bytes")
    fun `source input paths reject a different content hash`(root: Boolean, path: String) {
        val bytes = "NAME fixture\nENDATA\n".encodeToByteArray()
        val options = mapOf("capture-root-points" to root.toString(), "sha256" to "0".repeat(64))

        assertFailsWith<IllegalArgumentException> {
            if (path == "reader") bytes.inputStream().use { FinitePortfolioLpCapture.readSource(options, it) }
            else FinitePortfolioLpCapture.validateSource(options, bytes)
        }
    }

    @Test
    fun `root point identities use reference identity and preserve actual objective sharing`() {
        val window = FinitePortfolioLpCapture.RootPointWindow("any")
        val first = String(charArrayOf('x'))
        val second = String(charArrayOf('x'))
        val objective = Any()
        window.observe("bt/lp-default", RootEvent(first, 1L, objective = objective), 1L)
        window.observe("bt/lp-aggressive", RootEvent(second, 1L, objective = objective), 2L)

        val events = window.snapshot().events

        assertEquals(0, events[0].owner)
        assertEquals(1, events[1].owner)
        assertEquals(events[0].objective, events[1].objective)
    }

    @ParameterizedTest
    @ValueSource(strings = ["complete", "valid-query", "guard-only", "open-query", "missing-end",
        "sequence-gap", "reflection-failure", "mismatched-query", "mismatched-model", "query-gap",
        "return-without-entry", "duplicate-entry", "duplicate-close-begin", "duplicate-close-end",
        "event-after-close-begin", "event-after-close-end", "end-without-begin", "invalid-query-kind",
        "source-change", "objective-change"])
    fun `root journals reject broken query pairing and close order`(shape: String) {
        val window = FinitePortfolioLpCapture.RootPointWindow("any")
        val event = RootEvent(Any(), 1L)
        val model = Any()
        var sequence = 2L
        var query = 0L
        window.observe("bt/lp-default", event, 1L)
        fun send(stage: String, disposition: String, call: Long = query, observedModel: Any? = null) {
            window.observe("bt/lp-default", event.copy(sequence = sequence++, stage = stage,
                disposition = disposition, query = call, model = observedModel), sequence)
        }
        if (shape in setOf("valid-query", "open-query", "mismatched-query", "mismatched-model",
                "query-gap", "duplicate-entry")) {
            query = if (shape == "query-gap") 2L else 1L
            send("QUERY_CALL", "ENTERED", observedModel = model)
            if (shape == "duplicate-entry") send("QUERY_CALL", "ENTERED", observedModel = model)
            if (shape != "open-query") send("QUERY_CALL", "OPTIMAL",
                if (shape == "mismatched-query") 99L else query,
                if (shape == "mismatched-model") Any() else model)
        }
        if (shape == "return-without-entry") send("QUERY_CALL", "OPTIMAL", 1L, model)
        if (shape == "guard-only") send("QUERY_CALL", "ROOT_WORK")
        if (shape == "invalid-query-kind") send("QUERY_CALL", "RETAINED")
        if (shape == "source-change") window.observe("bt/lp-default",
            event.copy(sequence = sequence++, source = Any()), 3L)
        if (shape == "objective-change") window.observe("bt/lp-default",
            event.copy(sequence = sequence++, objective = Any()), 3L)
        if (shape == "sequence-gap") sequence++
        if (shape == "reflection-failure") window.observe("bt/lp-default", Any(), 3L)
        if (shape == "end-without-begin") send("CLOSE_END", "END")
        send("CLOSE_BEGIN", "BEGIN")
        if (shape == "duplicate-close-begin") send("CLOSE_BEGIN", "BEGIN")
        if (shape == "event-after-close-begin") send("TARGETS", "RETAINED")
        if (shape != "missing-end") send("CLOSE_END", "END")
        if (shape == "duplicate-close-end") send("CLOSE_END", "END")
        if (shape == "event-after-close-end") send("TARGETS", "RETAINED")

        val snapshot = window.snapshot()
        val owner = snapshot.owners.single()

        assertEquals(if (shape in setOf("complete", "valid-query", "guard-only"))
            "CLOSED_JOURNALED_SCOPE" else "UNKNOWN", owner.coverage)
        assertTrue(snapshot.partialQueryCoverage)
        assertEquals(false, snapshot.absenceEvidence)
    }

    @Test
    fun `root event overflow retains bounded records and reports unknown coverage`() {
        val window = FinitePortfolioLpCapture.RootPointWindow("any",
            FinitePortfolioLpCapture.RootPointLimits(ownerEvents = 4))
        val event = RootEvent(Any(), 1L)
        repeat(5) { index -> window.observe("bt/lp-default", event.copy(sequence = index + 1L), index.toLong()) }

        val snapshot = window.snapshot()

        assertEquals(4, snapshot.events.size)
        assertEquals(1L, snapshot.dropped)
        assertEquals("UNKNOWN", snapshot.owners.single().coverage)
    }

    @Test
    fun `root owner exhaustion never aliases a new owner`() {
        val window = FinitePortfolioLpCapture.RootPointWindow("any",
            FinitePortfolioLpCapture.RootPointLimits(owners = 4))
        val owners = List(5) { Any() }
        owners.forEach { window.observe("bt/lp-default", RootEvent(it, 1L), 1L) }

        val snapshot = window.snapshot()

        assertEquals(4, snapshot.owners.size)
        assertEquals(4, snapshot.events.size)
        assertEquals(1L, snapshot.identityOverflow)
        assertEquals(1L, snapshot.dropped)
    }

    @Test
    fun `concurrent root callbacks share the total event capacity`() {
        val window = FinitePortfolioLpCapture.RootPointWindow("any",
            FinitePortfolioLpCapture.RootPointLimits(ownerEvents = 8, events = 16))
        val owners = List(4) { Any() }
        val threads = owners.map { owner ->
            Thread {
                repeat(8) { index ->
                    window.observe("bt/lp-default", RootEvent(owner, index + 1L), index.toLong())
                }
            }
        }

        threads.forEach { it.start() }
        threads.forEach { it.join() }

        val snapshot = window.snapshot()
        assertEquals(16, snapshot.events.size)
        assertEquals(16L, snapshot.dropped)
        assertEquals(0L, snapshot.failures)
    }

    @Test
    fun `root snapshots preserve their observed prefix after later callbacks`() {
        val window = FinitePortfolioLpCapture.RootPointWindow("any")
        val event = RootEvent(Any(), 1L)
        window.observe("bt/lp-default", event, 1L)
        val before = window.snapshot()

        window.observe("bt/lp-default", event.copy(sequence = 2L, stage = "CLOSE_BEGIN", disposition = "BEGIN"), 2L)
        window.observe("bt/lp-default", event.copy(sequence = 3L, stage = "CLOSE_END", disposition = "END"), 3L)

        assertEquals(1, before.events.size)
        assertEquals("UNKNOWN", before.owners.single().coverage)
        assertEquals(3, window.snapshot().events.size)
        assertEquals("CLOSED_JOURNALED_SCOPE", window.snapshot().owners.single().coverage)
    }

    @Test
    fun `root adapter records ordinary getter failures`() {
        val window = FinitePortfolioLpCapture.RootPointWindow("any")

        window.observe("bt/lp-default", RootGetterFailure(IllegalStateException("getter")), 1L)

        val snapshot = window.snapshot()
        assertEquals(1L, snapshot.failures)
        assertTrue(snapshot.events.isEmpty())
    }

    @ParameterizedTest
    @ValueSource(strings = ["cancellation", "error"])
    fun `root adapter propagates interrupted getters`(kind: String) {
        val window = FinitePortfolioLpCapture.RootPointWindow("any")
        val failure = if (kind == "cancellation") CancellationException("getter") else AssertionError("getter")

        val thrown = assertFailsWith<Throwable> {
            window.observe("bt/lp-default", RootGetterFailure(failure), 1L)
        }

        assertSame(failure, thrown)
        assertEquals(0L, window.snapshot().failures)
    }

    class RootGetterFailure(private val failure: Throwable) {
        val owner: Any get() = throw failure
    }

    internal data class RootEvent(
        val owner: Any,
        val sequence: Long,
        val stage: String = "OWNER",
        val disposition: String = "RETAINED",
        val source: Any = owner,
        val objective: Any = owner,
        val pointObjective: Any? = null,
        val model: Any? = null,
        val point: Any? = null,
        val previousPoint: Any? = null,
        val query: Long = 0L,
        val auxiliary: Boolean = false,
        val partial: Boolean = false,
        val sourceRoot: Boolean? = null,
        val termination: String? = null,
        val admission: FinitePortfolioLpCapture.RootAdmissionRecord? = null,
    )

    @ParameterizedTest
    @ValueSource(strings = ["bt/satOptimized", "bt/conflictDriven"])
    fun `unselected callbacks should preserve selected metadata and owner capacity`(worker: String) {
        val window = FinitePortfolioLpCapture.QueryWindow("bt/lp-default", 1)
        val owner = Any()

        repeat(200) {
            assertNull(window.observe(worker, { error("unselected owner must not be read") }) { false })
        }
        val records = List(124) { window.observe("bt/lp-default", { owner }) { false } }

        records.forEach { assertEquals(0, assertNotNull(it).owner) }
        assertEquals(324, window.queries)
        assertEquals(124, window.workerQueries)
        assertEquals(200, window.unselectedWorkerQueries)
        assertEquals(0, window.metadataDropped)
    }

    @ParameterizedTest
    @ValueSource(ints = [0, 1, 2, 3, 4])
    fun `late matching captures should fit the reserved metadata capacity`(captures: Int) {
        val window = FinitePortfolioLpCapture.QueryWindow("bt/lp-default", captures)
        val owner = Any()
        repeat(124) { assertNotNull(window.observe("bt/lp-default", { owner }) { false }) }

        val late = List(10) { window.observe("bt/lp-default", { owner }) { true } }

        assertEquals(captures, late.count { it?.capture == true })
        assertEquals(captures, window.captureAttempts)
        assertEquals(10 - captures, window.metadataDropped)
    }

    @Test
    fun `equal owner values should retain separate identities`() {
        val window = FinitePortfolioLpCapture.QueryWindow("any", 1)
        val first = String(charArrayOf('x'))
        val second = String(charArrayOf('x'))

        val a = window.observe("bt/lp-default", { first }) { false }
        val b = window.observe("bt/lp-default", { second }) { false }

        assertEquals(first, second)
        assertEquals(0, assertNotNull(a).owner)
        assertEquals(1, assertNotNull(b).owner)
    }

    @Test
    fun `owner exhaustion should preserve queries from retained owners`() {
        val window = FinitePortfolioLpCapture.QueryWindow("bt/lp-default", 1)
        val owners = List(64) { Any() }
        owners.forEach { assertNotNull(window.observe("bt/lp-default", { it }) { false }) }

        val overflow = window.observe("bt/lp-default", { Any() }) { true }
        val retained = window.observe("bt/lp-default", { owners.first() }) { true }

        assertNull(overflow)
        assertEquals(0, assertNotNull(retained).owner)
        assertEquals(true, retained.capture)
        assertEquals(1, window.captureAttempts)
        assertEquals(1, window.metadataDropped)
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `omitted policy should retain the companion configuration`(handoff: Boolean) {
        val options = captureOptions(handoff)

        val parameters = FinitePortfolioLpCapture.parameters(options)

        assertEquals(listOf("portfolio-progress=true"), parameters)
    }

    @Test
    fun `ordinary policy should leave algorithm selection at source defaults`() {
        val options = captureOptions(false, "portfolio-policy" to "ordinary", "portfolio-progress" to "false")

        val parameters = FinitePortfolioLpCapture.parameters(options)

        assertEquals(listOf("portfolio-progress=false"), parameters)
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `complete coverage should retain companion settings without retired parameters`(handoff: Boolean) {
        val options = captureOptions(handoff, "portfolio-policy" to "complete")

        val parameters = FinitePortfolioLpCapture.parameters(options).associate {
            it.substringBefore('=') to it.substringAfter('=')
        }

        assertNull(parameters["source-incumbent-completion"])
    }

    @Test
    fun `ordinary joint capture should preserve quiet production companion controls`() {
        val options = captureOptions(true, "capture-mode" to "joint-ordinary")

        val parameters = FinitePortfolioLpCapture.parameters(options)

        assertEquals(FinitePortfolioLpCapture.parameters(options + ("capture-mode" to "joint-before")), parameters)
        assertTrue("portfolio-progress=false" in parameters)
        assertTrue(parameters.none { it.startsWith("source-refutation-center-step=") })
    }

    @Test
    fun `handoff capture should keep ordinary binary admission and companion settings`() {
        val options = captureOptions(true, "capture-mode" to "joint-handoff")

        val parameters = FinitePortfolioLpCapture.parameters(options)

        assertEquals(listOf("portfolio-progress=false"), parameters)
    }

    @ParameterizedTest
    @CsvSource(
        "portfolio,ordinary,false",
        "portfolio,retained,false",
        "portfolio,retained,true",
        "portfolio,complete,false",
        "portfolio,complete,true",
        "joint-before,complete,true",
        "joint-ordinary,complete,true",
        "joint-handoff,complete,true",
    )
    fun `emitted capture parameters should be accepted by finite source execution`(
        mode: String,
        policy: String,
        handoff: Boolean,
    ) {
        val options = captureOptions(handoff, "capture-mode" to mode, "portfolio-policy" to policy)
        val source = LinearSourceProblem(
            listOf(LinearSourceVariable("x", true, SemanticRational.ZERO, SemanticRational.ONE)),
            emptyList(),
            LinearSourceObjective(listOf(LinearSourceTerm(0, SemanticRational.ONE))),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED,
        ))

        val parameters = FinitePortfolioLpCapture.parameters(options)

        assertDoesNotThrow { SourceExecutionRequest(invocation, ExecutionOptions.parse(parameters)) }
    }

    @Test
    fun `joint capture should retain ordinary pre incumbent grants`() {
        val options = captureOptions(true, "capture-mode" to "joint-before")

        val parameters = FinitePortfolioLpCapture.parameters(options).associate {
            it.substringBefore('=') to it.substringAfter('=')
        }

        assertEquals("false", parameters["portfolio-progress"])
    }

    @ParameterizedTest
    @CsvSource("portfolio-policy,unknown", "portfolio-progress,yes", "handoff,true", "unsupported,true",
        "inspect-rays,true")
    fun `invalid policy requests should fail before corpus resolution`(key: String, value: String) {
        val options = captureOptions(false, "portfolio-policy" to "ordinary") + (key to value)

        assertFailsWith<IllegalArgumentException> {
            FinitePortfolioLpCapture.main(options.map { (name, setting) -> "$name=$setting" }.toTypedArray())
        }
    }

    private fun captureOptions(handoff: Boolean, vararg settings: Pair<String, String>): Map<String, String> =
        mapOf("suite" to "unused", "problem" to "unused", "sha256" to "unused", "seed" to "1",
            "handoff" to handoff.toString()) + settings

    private fun admittedRecord() = FinitePortfolioLpCapture.RootAdmissionRecord(
        schema = 1,
        disposition = "ADMITTED",
        emphasis = "DEFAULT",
        estimatedRows = 3L,
        estimatedColumns = 3L,
        estimatedCells = 21L,
        baseCellCap = 1L,
        boundingPermitted = true,
        structurallyApplicable = true,
        resolvedBounding = true,
        resolvedProbe = true,
        resolvedBranching = true,
        resolvedComponentOwnership = false,
        resolvedLbTreeSearch = false,
        resolvedRootMaxWork = 1000L,
        resolvedBoundMaxDepth = 0,
        resolvedRootWorkFraction = 0.5,
        resolvedLpWorkBudgetFraction = 0.25,
    )
}
