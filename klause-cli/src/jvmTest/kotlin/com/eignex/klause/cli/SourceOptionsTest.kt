package com.eignex.klause.cli

import com.eignex.klause.cli.command.parseSolveOptions
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.semanticNumber
import com.eignex.klause.cli.mode.CliMode
import com.eignex.klause.cli.mode.DimacsMode
import com.eignex.klause.cli.mode.MiniZincMode
import com.eignex.klause.cli.mode.MpsMode
import com.eignex.klause.cli.mode.OpbMode
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.mode.WcnfMode
import com.eignex.klause.cli.mode.Xcsp3Mode
import com.eignex.klause.formats.dimacs.dimacsSemantics
import com.eignex.klause.formats.dimacs.wcnfSemantics
import com.eignex.klause.formats.flatzinc.flatZincSemantics
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.formats.opb.opbSemantics
import com.eignex.klause.formats.smtlib.smtLibSemantics
import com.eignex.klause.formats.xcsp3.xcsp3Semantics
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertSame

class SourceOptionsTest {
    private fun parseOptions(vararg args: String): CliOptions = parseSolveOptions(arrayOf(*args))

    @Test
    fun `source numbers should retain exact decimal scientific and rational values`() {
        val tenth = SemanticRational.of(bigIntOf(1), bigIntOf(10))
        val values = listOf(
            "0.1" to tenth,
            "1e-1" to tenth,
            "-2.50E+1" to SemanticRational.ofLong(-25),
            "1/3" to SemanticRational.of(bigIntOf(1), bigIntOf(3)),
            "0.10000000000000000001" to SemanticRational.of(
                parseBigInt("10000000000000000001"), parseBigInt("100000000000000000000"),
            ),
        )

        for ((text, expected) in values) assertEquals(expected, semanticNumber(text))
    }

    @Test
    fun `invalid source numbers should produce usage errors`() {
        for (text in listOf(
            "NaN", "Infinity", "1/0", "word", "1e10001", "1e-10001", "1e999999999999999999999",
        )) {
            assertFailsWith<CliUsageException>(text) { semanticNumber(text) }
        }
    }

    @Test
    fun `integer source controls should distinguish finite extrema from open endpoints across formats`() {
        for (declared in listOf(flatZincSemantics, smtLibSemantics)) {
            val context =
                RunContext(parseOptions("--unbounded-int-lo", Long.MIN_VALUE.toString(), "--unbounded-int-hi", "open"))

            context.sourceOverrides(declared)

            val bounds = assertNotNull(context.sourceSemantics?.effective?.undeclaredIntegers)
            assertEquals(Long.MIN_VALUE, bounds.lower)
            assertEquals(null, bounds.upper)
        }
    }

    @Test
    fun `exact source controls should require continuous floats and zero applicable tolerance`() {
        for (declared in listOf(flatZincSemantics, smtLibSemantics, mpsSemantics, dimacsSemantics,
            wcnfSemantics, opbSemantics, xcsp3Semantics)) {
            val context = RunContext(parseOptions("--exact"))

            context.sourceOverrides(declared)

            val capture = assertNotNull(context.sourceSemantics)
            assertFalse(capture.relaxesFeasibility)
            if (declared.floats != null) assertEquals(FloatSemantics.Continuous, capture.effective.floats)
            if (declared.feasibilityTolerance != null) {
                assertEquals(SourceTolerance(), capture.effective.feasibilityTolerance)
            }
        }
    }

    @Test
    fun `one tolerance replacement should preserve the other effective component`() {
        for ((flag, absolute) in listOf(
            "--source-absolute-tolerance" to true, "--source-relative-tolerance" to false,
        )) {
            val context = RunContext(parseOptions(flag, "1/10"))

            context.sourceOverrides(mpsSemantics)

            val tolerance = assertNotNull(context.sourceSemantics?.effective?.feasibilityTolerance)
            val defaults = assertNotNull(mpsSemantics.feasibilityTolerance)
            val tenth = SemanticRational.of(bigIntOf(1), bigIntOf(10))
            assertEquals(if (absolute) tenth else defaults.absolute, tolerance.absolute)
            assertEquals(if (absolute) defaults.relative else tenth, tolerance.relative)
        }
    }

    @Test
    fun `one optimality tolerance replacement should preserve the other effective component`() {
        for ((flag, absolute) in listOf(
            "--source-absolute-optimality-tolerance" to true, "--source-relative-optimality-tolerance" to false,
        )) {
            val context = RunContext(parseOptions(flag, "1/10"))

            context.sourceOverrides(mpsSemantics)

            val gap = assertNotNull(context.sourceSemantics?.effective?.optimalityTolerance)
            val defaults = assertNotNull(mpsSemantics.optimalityTolerance)
            val tenth = SemanticRational.of(bigIntOf(1), bigIntOf(10))
            assertEquals(if (absolute) tenth else defaults.absolute, gap.absolute)
            assertEquals(if (absolute) defaults.relative else tenth, gap.relative)
            assertEquals(mpsSemantics.feasibilityTolerance, context.sourceSemantics?.effective?.feasibilityTolerance)
        }
    }

    @Test
    fun `a zero feasibility tolerance flag should make the optimality gap exact`() {
        val context = RunContext(parseOptions("--source-absolute-tolerance", "0"))

        context.sourceOverrides(mpsSemantics)

        assertEquals(OptimalityTolerance(), context.sourceSemantics?.effective?.optimalityTolerance)
    }

    @Test
    fun `exact source controls should accept an explicit zero tolerance component`() {
        val context = RunContext(parseOptions("--exact", "--source-absolute-tolerance", "0"))

        context.sourceOverrides(mpsSemantics)

        assertEquals(SourceTolerance(), context.sourceSemantics?.effective?.feasibilityTolerance)
    }

    @Test
    fun `conflicting approximate and exact source controls should be rejected`() {
        for ((declared, args) in listOf(
            mpsSemantics to arrayOf("--exact", "--source-relative-tolerance", "1/10"),
            mpsSemantics to arrayOf("--exact", "--source-relative-optimality-tolerance", "1/10"),
        )) {
            val context = RunContext(parseOptions(*args))

            assertFailsWith<IllegalArgumentException> { context.sourceOverrides(declared) }
        }
    }

    @Test
    fun `inapplicable source controls should be rejected before a format opens its input`() {
        val requests = listOf<Pair<CliMode, Array<String>>>(
            DimacsMode to arrayOf("--unbounded-int-lo", "1"),
            WcnfMode to arrayOf("--unbounded-int-lo", "1"),
            OpbMode to arrayOf("--unbounded-int-lo", "1"),
            Xcsp3Mode to arrayOf("--unbounded-int-lo", "1"),
            SmtLibMode to arrayOf("--source-relative-tolerance", "0"),
            SmtLibMode to arrayOf("--source-relative-optimality-tolerance", "0"),
            MiniZincMode to arrayOf("--source-relative-optimality-tolerance", "0"),
            MiniZincMode to arrayOf("--pin-absent-optional-values", "false"),
            MpsMode to arrayOf("--pin-absent-optional-values", "false"),
        )
        for ((mode, args) in requests) {
            val context = RunContext(parseOptions(*args))

            assertFailsWith<IllegalArgumentException>(mode.names.first()) {
                mode.newSession().load("unopened", context)
            }
        }
    }

    @Test
    fun `the same integer source controls should reach FlatZinc and SMT model declarations`() {
        for ((mode, text) in listOf(
            MiniZincMode to "var int: x; solve satisfy;",
            SmtLibMode to "(declare-const x Int) (check-sat)",
        )) {
            val input = File.createTempFile("source-controls", ".input").apply {
                writeText(text)
                deleteOnExit()
            }
            val context = RunContext(parseOptions("--unbounded-int-lo", "2", "--unbounded-int-hi", "3"))

            val model = assertNotNull(mode.newSession().load(input.absolutePath, context).problem)

            assertEquals(2L, model.intBounds.lower(0))
            assertEquals(3L, model.intBounds.upper(0))
            assertEquals(context.sourceSemantics?.effective, model.semantics.effective)
        }
    }

    @Test
    fun `exact source requests should replace base policy without mutating caller overrides`() {
        val policies = listOf(
            mpsSemantics to SemanticOverrides(
                feasibilityTolerance = SourceTolerance(absolute = SemanticRational.ONE),
            ),
        )
        for ((declared, base) in policies) {
            val options = CliOptions(exact = true, semanticOverrides = base)
            val context = RunContext(options)

            context.sourceOverrides(declared)

            assertSame(base, options.semanticOverrides)
            assertFalse(assertNotNull(context.sourceSemantics).relaxesFeasibility)
        }
    }
}
