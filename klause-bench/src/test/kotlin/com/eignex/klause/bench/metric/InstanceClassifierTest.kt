package com.eignex.klause.bench.metric

import com.eignex.klause.bench.catalog.ExternalCollections
import com.eignex.klause.bench.catalog.Format
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import java.io.File
import java.nio.file.Files
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class InstanceClassifierTest {
    @ParameterizedTest
    @CsvSource(
        "QF_ABV, arrays bitvectors",
        "QF_ALIA, arrays open-int",
        "QF_ANIA, arrays nonlinear-int open-int",
        "QF_AUFBV, arrays bitvectors free-functions",
        "QF_AUFLIA, arrays free-functions open-int",
        "QF_AUFNIA, arrays free-functions nonlinear-int open-int",
        "QF_AX, arrays",
        "QF_BV, bitvectors",
        "QF_DT, datatypes",
        "QF_NIA, nonlinear-int open-int",
        "QF_NIRA, nonlinear-int nonlinear-real open-int",
        "QF_UF, free-functions",
        "QF_UFBV, bitvectors free-functions",
        "QF_UFBVDT, bitvectors datatypes free-functions",
        "QF_UFDT, datatypes free-functions",
        "QF_UFDTLIA, datatypes free-functions open-int",
        "QF_UFDTLIRA, datatypes free-functions linear-real open-int",
        "QF_UFDTNIA, datatypes free-functions nonlinear-int open-int",
        "QF_UFIDL, free-functions open-int",
        "QF_UFLIA, free-functions open-int",
        "QF_UFLRA, free-functions linear-real",
        "QF_UFNIA, free-functions nonlinear-int open-int",
        "QF_UFNRA, free-functions nonlinear-real",
    )
    fun `ground SMT logics expose each declared theory theme`(logic: String, expected: String) {
        val features = InstanceClassifier.fromSource(Format.SMTLIB, "(set-logic $logic)\n(assert true)")

        assertEquals(expected.split(' ').toSet(), features.themes)
    }

    @Test
    fun `a minizinc model with a global constraint should classify as global`() {
        val f = InstanceClassifier.fromSource(Format.MINIZINC, "var 1..9: x;\nconstraint all_different([x]);")
        assertEquals("global", f.structure)
        assertTrue(f.numGlobal >= 1)
    }

    @Test
    fun `a bool-dominated minizinc model should classify as pseudo-boolean`() {
        val f = InstanceClassifier.fromSource(Format.MINIZINC, "var bool: a;\nvar bool: b;\nconstraint a \\/ b;")
        assertTrue(f.boolHeavy)
        assertEquals("pseudo-boolean", f.structure)
    }

    @Test
    fun `an xcsp3 instance with allDifferent should classify as global`() {
        val f = InstanceClassifier.fromSource(
            Format.XCSP3,
            "<instance><constraints><allDifferent>x1 x2 x3</allDifferent></constraints></instance>",
        )
        assertEquals("global", f.structure)
        assertTrue(f.numGlobal >= 1)
    }

    @Test
    fun `an smtlib instance should report its declared logic`() {
        val f = InstanceClassifier.fromSource(
            Format.SMTLIB,
            "(set-logic QF_LIA)\n(declare-fun x () Int)\n(assert (>= x 0))\n(check-sat)",
        )
        assertEquals("QF_LIA", f.logic)
    }

    @Test
    fun `an mps instance with an INTORG marker should classify as MIP`() {
        val f = InstanceClassifier.fromSource(Format.MPS, "COLUMNS\n    M1 'MARKER' 'INTORG'\n")
        assertEquals("MIP", f.logic)
    }

    @Test
    fun `themes should name what an instance asks of the solver`() {
        fun themes(format: Format, text: String) = InstanceClassifier.fromSource(format, text).themes

        assertEquals(
            setOf("open-int", "scheduling"),
            themes(Format.MINIZINC, "var int: s;\nconstraint cumulative([s], [1], [1], 1);"),
        )
        assertEquals(setOf("globals"), themes(Format.MINIZINC, "var 1..9: x;\nconstraint all_different([x]);"))
        assertEquals(setOf("float-cp"), themes(Format.MINIZINC, "var 0.0..1.0: x;\nconstraint x >= 0.5;"))
        assertEquals(
            setOf("routing"),
            themes(Format.XCSP3, "<instance><constraints><circuit>x</circuit></constraints></instance>"),
        )
        assertEquals(setOf("open-int", "linear-real"), themes(Format.SMTLIB, "(set-logic QF_LIRA)\n(assert true)"))
        assertEquals(setOf("nonlinear-real"), themes(Format.SMTLIB, "(set-logic QF_NRA)\n(assert true)"))
        assertEquals(setOf("maxsat"), themes(Format.WCNF, "p wcnf 1 1 2\n1 1 0\n"))
    }

    @Test
    fun `linear mps models separate numerical lp and mip from exact smt linear-real`() {
        val mixed = """
            NAME m
            ROWS
             N obj
            COLUMNS
                MARKER 'MARKER' 'INTORG'
                x obj 1
                MARKER 'MARKER' 'INTEND'
                y obj 1
            ENDATA
        """.trimIndent()
        val integer = mixed.lines().filterNot { it.trim().startsWith("y ") }.joinToString("\n")
        val continuous = """
            NAME c
            ROWS
             N obj
            COLUMNS
                y obj 1
            ENDATA
        """.trimIndent()

        assertEquals(setOf("mip"), InstanceClassifier.fromSource(Format.MPS, mixed).themes)
        assertEquals(setOf("mip"), InstanceClassifier.fromSource(Format.MPS, integer).themes)
        assertEquals("LP", InstanceClassifier.fromSource(Format.MPS, continuous).logic)
        assertEquals(setOf("lp"), InstanceClassifier.fromSource(Format.MPS, continuous).themes)
    }

    @Test
    fun `finite domain minizinc and xcsp3 models without globals classify as finite-cp`() {
        val mzn = """
            % include "globals.mzn"; % increasing(x)
            array[1..4] of var 1..4: x;
            constraint sum(x) = 10;
            solve satisfy;
        """.trimIndent()
        val xcsp = """
            <instance format="XCSP3" type="COP">
              <variables><array id="x" size="[4]">0..5</array></variables>
              <constraints><sum><list>x[]</list><condition>(eq,10)</condition></sum></constraints>
            </instance>
        """.trimIndent()

        assertEquals(setOf("finite-cp"), InstanceClassifier.fromSource(Format.MINIZINC, mzn).themes)
        assertEquals(setOf("finite-cp"), InstanceClassifier.fromSource(Format.XCSP3, xcsp).themes)
    }

    @Test
    fun `minizinc file classification follows local includes and recognizes global variants`(@TempDir dir: File) {
        dir.resolve("shared.mzn.model").writeText(
            "var int: total;\nconstraint global_cardinality_closed([total], [1], [0], [1]);\n",
        )
        val main = dir.resolve("case.mzn").apply {
            writeText("include \"shared.mzn.model\";\nconstraint total >= 0;\n")
        }

        val features = InstanceClassifier.classifyFile(Format.MINIZINC, main)

        assertEquals("global", features.structure)
        assertEquals(setOf("globals", "open-int"), features.themes)
    }

    @Test
    fun `mps models with integer bounds but no INTORG markers classify as mip`() {
        val mps = """
            NAME bnd
            ROWS
             N obj
            COLUMNS
                x obj 1
                y obj 2
            BOUNDS
             BV BND x
            ENDATA
        """.trimIndent()
        val pureInt = mps.replace("    y obj 2\n", "")

        assertEquals("MIP", InstanceClassifier.fromSource(Format.MPS, mps).logic)
        assertEquals(setOf("mip"), InstanceClassifier.fromSource(Format.MPS, mps).themes)
        assertEquals(setOf("mip"), InstanceClassifier.fromSource(Format.MPS, pureInt).themes)
    }

    @Test
    fun `mps names and comments should not start integer sections`() {
        val mps = "ROWS\n N INTORG\nCOLUMNS\n x INTORG 1\n y INTORG 2 $ MARKER INTORG\nENDATA"

        val features = InstanceClassifier.fromSource(Format.MPS, mps)
        assertEquals("LP", features.logic)
        assertEquals(setOf("lp"), features.themes)
    }

    @Test
    fun `mps integer bounds should identify columns without a bound set name`() {
        for (bound in listOf("LI x 1", "UI x 5", "SI x 8")) {
            val mps = "ROWS\n N obj\nCOLUMNS\n x obj 1\nBOUNDS\n $bound\nENDATA"

            assertEquals(setOf("mip"), InstanceClassifier.fromSource(Format.MPS, mps).themes, bound)
        }
    }

    @Test
    fun `mps models with unquoted INTORG and INTEND markers classify as mip`() {
        val mps = """
            NAME unquoted
            ROWS
             N obj
            COLUMNS
                M0 MARKER INTORG
                x obj 1
                M1 MARKER INTEND
                y obj 2
            ENDATA
        """.trimIndent()
        val pureInt = mps.replace("    y obj 2\n", "")

        assertEquals("MIP", InstanceClassifier.fromSource(Format.MPS, mps).logic)
        assertEquals(setOf("mip"), InstanceClassifier.fromSource(Format.MPS, mps).themes)
        assertEquals(setOf("mip"), InstanceClassifier.fromSource(Format.MPS, pureInt).themes)
    }

    @Test
    fun `smtlib scripts with ALL or omitted logic infer themes from declared sorts and operations`() {
        val nia = "(set-logic ALL)\n(declare-const x Int)\n(assert (= (* x x) 2))\n(check-sat)"
        val powNia = "(set-logic ALL)\n(declare-const x Int)\n(assert (= (^ x 3) 27))\n(check-sat)"
        val nra = "(set-logic ALL)\n(declare-const x Real)\n(assert (= (exp x) 2))\n(check-sat)"
        val nira = """
            (set-logic ALL)
            (declare-const i Int)
            (declare-const r Real)
            (assert (= (* r r) i))
            (check-sat)
        """.trimIndent()
        val lra = "(declare-const x Real)\n(assert (>= x 1))\n(check-sat)"
        val sat = "(declare-const b Bool)\n(assert b)\n(check-sat)"
        val fpCombined = """
            (set-logic ALL)
            (declare-datatype Box ((box (val (_ FloatingPoint 2 3)))))
            (declare-fun g ((_ FloatingPoint 2 3)) (_ BitVec 4))
            (declare-const a (Array (_ FloatingPoint 2 3) Box))
            (assert (forall ((s String)) (> (str.len s) 0)))
        """.trimIndent()

        assertEquals(setOf("open-int", "nonlinear-int"), InstanceClassifier.fromSource(Format.SMTLIB, nia).themes)
        assertEquals(setOf("open-int", "nonlinear-int"), InstanceClassifier.fromSource(Format.SMTLIB, powNia).themes)
        assertEquals(setOf("nonlinear-real"), InstanceClassifier.fromSource(Format.SMTLIB, nra).themes)
        assertEquals(
            setOf("open-int", "nonlinear-int", "nonlinear-real"),
            InstanceClassifier.fromSource(Format.SMTLIB, nira).themes,
        )
        assertEquals(setOf("linear-real"), InstanceClassifier.fromSource(Format.SMTLIB, lra).themes)
        assertEquals(setOf("sat"), InstanceClassifier.fromSource(Format.SMTLIB, sat).themes)
        assertEquals(
            setOf("arrays", "bitvectors", "datatypes", "floating-point", "free-functions", "quantifiers", "strings"),
            InstanceClassifier.fromSource(Format.SMTLIB, fpCombined).themes,
        )
    }

    @Test
    fun `deterministic formats classify without reading source bytes and reject non-logic smt names`() {
        assertEquals(setOf("sat"), InstanceClassifier.classifyDeclared(Format.DIMACS, "satlib-ais")?.themes)
        assertEquals(setOf("maxsat"), InstanceClassifier.classifyDeclared(Format.WCNF, "mse24-exact-weighted")?.themes)
        assertEquals(setOf("pb"), InstanceClassifier.classifyDeclared(Format.OPB, "pb-comp-2025")?.themes)
        assertEquals(
            setOf("arrays", "bitvectors"),
            InstanceClassifier.classifyDeclared(Format.SMTLIB, "smtlib-qf_abv")?.themes,
        )
        assertEquals(
            setOf("floating-point", "linear-real"),
            InstanceClassifier.classifyDeclared(Format.SMTLIB, "smtlib-qf_fplra")?.themes,
        )
        assertEquals(
            setOf("strings", "open-int"),
            InstanceClassifier.classifyDeclared(Format.SMTLIB, "smtlib-qf_slia")?.themes,
        )
        assertEquals(
            setOf("arrays", "free-functions", "open-int", "quantifiers"),
            InstanceClassifier.classifyDeclared(Format.SMTLIB, "smtlib-auflia")?.themes,
        )
        assertNull(InstanceClassifier.classifyDeclared(Format.SMTLIB, "smtlib-core"))
        assertNull(InstanceClassifier.classifyDeclared(Format.SMTLIB, "smtlib-arithmetic"))
        assertNull(InstanceClassifier.classifyDeclared(Format.SMTLIB, "smtlib-all"))
    }

    @Test
    fun `all 91 SMT-LIB 2026 logics classify into known themes`() {
        val known = InstanceClassifier.THEMES.toSet()
        val allCollections = ExternalCollections.smtlibGround.values + ExternalCollections.smtlibQuantified.values +
            listOf(
                ExternalCollections.smtlibQfLia,
                ExternalCollections.smtlibQfLra,
                ExternalCollections.smtlibQfNra,
                ExternalCollections.smtlibQfLira,
                ExternalCollections.smtlibQfIdl,
                ExternalCollections.smtlibQfRdl,
            )
        assertEquals(91, allCollections.size)
        assertEquals(
            setOf("free-functions", "open-int", "linear-real"),
            InstanceClassifier.classifyDeclared(Format.SMTLIB, "smtlib-qf_uflira")?.themes,
        )
        assertEquals(
            setOf("free-functions", "open-int", "nonlinear-int", "nonlinear-real"),
            InstanceClassifier.classifyDeclared(Format.SMTLIB, "smtlib-qf_ufnira")?.themes,
        )
        for (collection in allCollections) {
            val features = InstanceClassifier.classifyDeclared(Format.SMTLIB, collection.id)
            assertTrue(features != null && features.themes.isNotEmpty(), "unclassified ${collection.id}")
            assertTrue(features.themes.all { it in known }, "unknown theme in ${collection.id}: ${features.themes}")
        }
    }

    @Test
    fun `ampl nl classifies linear and nonlinear models into numerical mp themes`() {
        val continuous = """
            g3 2 1 0	# problem simple
             2 1 1 0 0	# vars, constraints, objectives, ranges, eqns
             0 0	# nonlinear constraints, objectives
             0 0	# network constraints
             0 0 0	# nonlinear vars
             0 0 0 1	# linear network variables; functions; arith, flags
             0 0 0 0 0	# discrete variables: binary, integer, nonlinear
        """.trimIndent()
        val mixedInt = continuous.replace(" 0 0 0 0 0\t#", " 1 0 0 0 0\t#")
        val continuousNlp = continuous.replace(" 0 0\t# nonlinear", " 1 0\t# nonlinear")
        val minlp = mixedInt.replace(" 0 0\t# nonlinear", " 1 0\t# nonlinear")

        assertEquals("LP", InstanceClassifier.fromSource(Format.AMPL_NL, continuous).logic)
        assertEquals(setOf("lp"), InstanceClassifier.fromSource(Format.AMPL_NL, continuous).themes)
        assertEquals("MIP", InstanceClassifier.fromSource(Format.AMPL_NL, mixedInt).logic)
        assertEquals(setOf("mip"), InstanceClassifier.fromSource(Format.AMPL_NL, mixedInt).themes)
        assertEquals("NLP", InstanceClassifier.fromSource(Format.AMPL_NL, continuousNlp).logic)
        assertEquals(setOf("nlp"), InstanceClassifier.fromSource(Format.AMPL_NL, continuousNlp).themes)
        assertEquals("MINLP", InstanceClassifier.fromSource(Format.AMPL_NL, minlp).logic)
        assertEquals(setOf("minlp"), InstanceClassifier.fromSource(Format.AMPL_NL, minlp).themes)
    }

    @Test
    fun `lp distinguishes linear quadratic and general nonlinear models with or without integers`() {
        val nonlinearLp = """
            Subject To
            Bounds
             1.5 <= x <= 2.5
            General Constraints
             y = POW ( x ^ 0.1 )
            End
        """.trimIndent()
        val linearLp = """
            Minimize
             x + y
            Subject To
             x + y >= 1
            End
        """.trimIndent()
        val mixedInt = """
            Maximize
            Subject To
            Generals x
            End
        """.trimIndent()
        val namedRowLp = """
            Minimize
             x + y
            Subject To
             gen: x + y >= 1
            End
        """.trimIndent()
        val nonlinearMip = """
            Maximize
            Subject To
            Generals
             x
            Nonlinear Objective
             ( POW , -1 , -1 ) ( VARIABLE , x , 0 ) ( VARIABLE , y , 0 )
            End
        """.trimIndent()

        assertEquals("NLP", InstanceClassifier.fromSource(Format.LP, nonlinearLp).logic)
        assertEquals(setOf("nlp"), InstanceClassifier.fromSource(Format.LP, nonlinearLp).themes)
        assertEquals("LP", InstanceClassifier.fromSource(Format.LP, linearLp).logic)
        assertEquals(setOf("lp"), InstanceClassifier.fromSource(Format.LP, linearLp).themes)
        assertEquals("LP", InstanceClassifier.fromSource(Format.LP, namedRowLp).logic)
        assertEquals(setOf("lp"), InstanceClassifier.fromSource(Format.LP, namedRowLp).themes)
        assertEquals("MIP", InstanceClassifier.fromSource(Format.LP, mixedInt).logic)
        assertEquals(setOf("mip"), InstanceClassifier.fromSource(Format.LP, mixedInt).themes)
        assertEquals("MINLP", InstanceClassifier.fromSource(Format.LP, nonlinearMip).logic)
        assertEquals(setOf("minlp"), InstanceClassifier.fromSource(Format.LP, nonlinearMip).themes)
    }

    @Test
    fun `mps quadratic sections classify as qp and miqp`() {
        val qp = """
            NAME qp
            ROWS
             N obj
             L c1
            COLUMNS
                x obj 1 c1 1
            RHS
                rhs c1 2
            QUADOBJ
                x x 2.0
            ENDATA
        """.trimIndent()
        val miqp = qp.replace("COLUMNS\n", "COLUMNS\n    M1 'MARKER' 'INTORG'\n")

        val qpFeatures = InstanceClassifier.fromSource(Format.MPS, qp)
        val miqpFeatures = InstanceClassifier.fromSource(Format.MPS, miqp)

        assertEquals("nonlinear", qpFeatures.structure)
        assertEquals("QP", qpFeatures.logic)
        assertEquals(setOf("qp"), qpFeatures.themes)
        assertEquals("nonlinear", miqpFeatures.structure)
        assertEquals("MIQP", miqpFeatures.logic)
        assertEquals(setOf("miqp"), miqpFeatures.themes)
    }

    @Test
    fun `lp quadratic brackets classify as qp and miqp`() {
        val qplibContinuous = """
            Minimize
             obj: x1 + [ 2 x1^2 + 4 x1 * x2 ] / 2
            Subject To
             c1: x1 + x2 >= 1
            End
        """.trimIndent()
        val qplibBinary = """
            Minimize
             obj: [ x1 * x2 ] / 2
            Subject To
             c1: x1 + x2 >= 1
            Binaries
             x1 x2
            End
        """.trimIndent()

        val cont = InstanceClassifier.fromSource(Format.LP, qplibContinuous)
        val bin = InstanceClassifier.fromSource(Format.LP, qplibBinary)

        assertEquals("nonlinear", cont.structure)
        assertEquals("QP", cont.logic)
        assertEquals(setOf("qp"), cont.themes)
        assertEquals("nonlinear", bin.structure)
        assertEquals("MIQP", bin.logic)
        assertEquals(setOf("miqp"), bin.themes)
    }

    @Test
    fun `ampl nl file classification streams only header lines including binary nl`() {
        val dir = Files.createTempDirectory("nl-classify").toFile()
        try {
            val header = """
                b3 2 1 0 # problem bin
                 2 1 1 0 0 # vars, constraints, objectives
                 1 1 # nonlinear constraints, objectives
                 0 0 # network constraints
                 2 2 2 # nonlinear vars
                 0 0 0 1 # linear network vars
                 1 0 0 0 0 # discrete vars
                 0 0 # nonzeros
                 0 0 # max name lengths
                 0 0 0 0 0 # common exprs
            """.trimIndent() + "\n"
            val file = dir.resolve("binary.nl").apply {
                writeBytes(header.encodeToByteArray() + byteArrayOf(0, -1, 127, -128, 0, 42))
            }

            val features = InstanceClassifier.classifyFile(Format.AMPL_NL, file)

            assertEquals("nonlinear", features.structure)
            assertEquals("MINLP", features.logic)
            assertEquals(setOf("minlp"), features.themes)
        } finally {
            dir.deleteRecursively()
        }
    }
}
