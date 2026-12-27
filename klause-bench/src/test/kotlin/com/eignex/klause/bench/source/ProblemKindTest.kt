package com.eignex.klause.bench.source

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.catalog.corpus
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.Arguments
import org.junit.jupiter.params.provider.MethodSource
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class ProblemKindTest {
    companion object {
        @JvmStatic
        fun miniZincSources(): List<Arguments> = listOf(
            Arguments.of("solve :: int_search([x], first_fail, indomain_min, complete)\nminimize objective;", true),
            Arguments.of("% solve minimize objective;\nsolve satisfy;", false),
            Arguments.of("constraint solve_count = maximize_calls;\nsolve satisfy;", false),
        )

        @JvmStatic
        fun pseudoBooleanSources(): List<Arguments> = listOf(
            Arguments.of("* min: comment\nmin: +1 x1 ;\n+1 x1 >= 1 ;", true),
            Arguments.of("soft: 6 ;\n+1 x1 >= 1 ;", true),
            Arguments.of("[2] +1 x1 >= 1 ;", true),
            Arguments.of("* min: comment\n+1 x1 >= 1 ;", false),
        )

        @JvmStatic
        fun xcsp3Sources(): List<Arguments> = listOf(
            Arguments.of(
                """<instance format="XCSP3" type="CSP"><!-- <objectives> removed -->""" +
                    """<variables><var id="x">0..1</var></variables></instance>""",
                false,
            ),
            Arguments.of(
                """<instance format="XCSP3" type="CSP"><!-- type="COP" <objective/> -->""" +
                    """<variables><var id="x">0..1</var></variables></instance>""",
                false,
            ),
            Arguments.of(
                """<instance format="XCSP3" type="CSP"><objectives/></instance>""",
                false,
            ),
            Arguments.of(
                """<instance format="XCSP3" type="COP"><variables><var id="x">0..1</var></variables></instance>""",
                true,
            ),
            Arguments.of(
                """<instance><variables><var id="x">0..1</var></variables>""" +
                    """<objectives><minimize>x</minimize></objectives></instance>""",
                true,
            ),
        )
    }

    @Test
    fun `weighted maxsat should be COP`() {
        val ref = ProblemRef(
            "conditional-cost",
            Format.WCNF,
            corpus("conditional-symmetry/conditional-cost.wcnf"),
            Category.OPTIMIZATION,
            Expected.Unknown,
        )

        assertTrue(ProblemKind.isCop(ref))
    }

    @ParameterizedTest
    @MethodSource("miniZincSources")
    fun `MiniZinc classification should read the solve directive`(text: String, cop: Boolean, @TempDir root: Path) {
        val source = root.resolve("source.mzn").toFile().apply { writeText(text) }
        val ref = ProblemRef("source", Format.MINIZINC, ProblemSource.Prepared(source),
            Category.CSP, Expected.Unknown)

        assertEquals(cop, ProblemKind.isCop(ref))
    }

    @ParameterizedTest
    @MethodSource("pseudoBooleanSources")
    fun `pseudo-Boolean classification should read objectives and soft constraints`(
        text: String,
        cop: Boolean,
        @TempDir root: Path,
    ) {
        val source = root.resolve("source.opb").toFile().apply { writeText(text) }
        val ref = ProblemRef("source", Format.OPB, ProblemSource.Prepared(source), Category.CSP, Expected.Unknown)

        assertEquals(cop, ProblemKind.isCop(ref))
    }

    @ParameterizedTest
    @MethodSource("xcsp3Sources")
    fun `XCSP3 classification should ignore commented objectives and read active declarations`(
        text: String,
        cop: Boolean,
        @TempDir root: Path,
    ) {
        val source = root.resolve("source.xml").toFile().apply { writeText(text) }
        val ref = ProblemRef("source", Format.XCSP3, ProblemSource.Prepared(source), Category.CSP, Expected.Unknown)

        assertEquals(cop, ProblemKind.isCop(ref))
    }

    @Test
    fun `MiniZinc classification should follow an included solve directive`(@TempDir root: Path) {
        root.resolve("base.mzn.model").toFile().writeText("var 0..1: x; solve minimize x;")
        val source = root.resolve("source.mzn").toFile().apply { writeText("include \"base.mzn.model\";") }
        val ref = ProblemRef("source", Format.MINIZINC, ProblemSource.Prepared(source),
            Category.CSP, Expected.Unknown)

        assertTrue(ProblemKind.isCop(ref))
    }

    @Test
    fun `an unreadable source should fail classification`(@TempDir root: Path) {
        val ref = ProblemRef("source", Format.OPB, ProblemSource.Prepared(root.resolve("missing.opb").toFile()),
            Category.CSP, Expected.Unknown)

        assertFailsWith<IllegalArgumentException> { ProblemKind.isCop(ref) }
    }
}
