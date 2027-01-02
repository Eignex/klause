package com.eignex.klause.cli

import com.eignex.klause.cli.command.parseSolveOptions
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.SolverModeSession
import com.eignex.klause.cli.mode.MpsMode
import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.util.numbers.BigFraction
import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MpsModeLoadingTest {
    private fun toleranceContext(tolerance: SourceTolerance): RunContext =
        RunContext(CliOptions(semanticOverrides = SemanticOverrides(feasibilityTolerance = tolerance)))

    private fun SolverModeSession.loadLinear(file: File, context: RunContext = RunContext()): Solvable.LinearSource =
        assertIs<Solvable.LinearSource>(load(file.absolutePath, context))

    private val Solvable.LinearSource.originalSource: LinearSourceProblem
        get() = assertIs<LinearSourceProblem>(invocation.source.originalSource)

    private fun published(
        pipeline: Solvable.LinearSource,
        point: LinearSourceWitness?,
        output: OutputProtocol,
        verdict: Verdict,
    ): String = captureStdout {
        if (point != null) {
            ArithmeticPublication(output).publish(
                pipeline.render(point), SourceValue.Rational(checkNotNull(point.objective)),
            )
        }
        output.onComplete(verdict)
    }

    @Test
    fun `MPS caller declaration defaults should qualify optimum output to the effective source`() {
        val input = sourceFile(
            ".mps",
            "ROWS\n N COST\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 1\n M1 'MARKER' 'INTEND'\nENDATA",
        )
        val context =
            RunContext(parseSolveOptions(arrayOf("--exact", "--unbounded-int-lo", "2", "--unbounded-int-hi", "3")))
        val session = MpsMode.newSession()
        val pipeline = session.loadLinear(input, context)
        val output = session.output(context)

        val source = pipeline.originalSource
        val point = assertNotNull(source.checkMpsWitness(listOf(BigFraction.ofLong(2))))

        val text = published(pipeline, point, output, Verdict.OPTIMAL)

        assertPrints(text, "s OPTIMUM FOUND", "o 2")
        assertMentions(text, "exact effective MPS source witness", "MPS source scope=effective declaration defaults")
        assertFalse("exact original MPS source witness" in text, text)
    }

    @Test
    fun `MPS caller declaration defaults should qualify source refutations`() {
        val input = sourceFile(
            ".mps",
            "ROWS\n L R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R 1\n" +
                " M1 'MARKER' 'INTEND'\nRHS\n RHS R 1\nENDATA",
        )
        val context =
            RunContext(parseSolveOptions(arrayOf("--exact", "--unbounded-int-lo", "2", "--unbounded-int-hi", "open")))
        val session = MpsMode.newSession()
        val pipeline = session.loadLinear(input, context)

        val text = captureStdout { session.output(context).onComplete(Verdict.UNSATISFIABLE) }

        assertEquals(SourceExecutionKind.REFUTED, pipeline.invocation.executionKind)
        assertTrue("s UNSATISFIABLE" in text.lines(), text)
        assertTrue("MPS source scope=effective declaration defaults" in text, text)
    }

    @Test
    fun `MPS real declaration flags should retain exact rational endpoints`() {
        val input = sourceFile(".mps", "ROWS\n N COST\nCOLUMNS\n X COST 1\nENDATA")
        val context = RunContext(
            parseSolveOptions(arrayOf("--exact", "--unbounded-real-lo", "1/3", "--unbounded-real-hi", "1/3")),
        )
        val session = MpsMode.newSession()
        val pipeline = session.loadLinear(input, context)
        val value = BigFraction.ofLong(3).reciprocal()
        val output = session.output(context)

        val source = pipeline.originalSource
        val point = assertNotNull(source.checkMpsWitness(listOf(value)))

        val text = published(pipeline, point, output, Verdict.SATISFIABLE)

        assertPrints(text, "o 1/3", "s SATISFIABLE")
        assertTrue("exact effective MPS source witness" in text, text)
        assertNull(source.checkMpsWitness(listOf(BigFraction.ZERO)))
    }

    @Test
    fun `numerical MPS publication should apply the captured shared tolerance`() {
        val source = sourceFile(
            ".mps",
            "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R -1\n" +
                " M1 'MARKER' 'INTEND'\n X COST 1 R 1\nBOUNDS\n LI B I 3\nENDATA\n",
        )
        val policies = listOf(SourceTolerance(absolute = SemanticRational.ONE) to true, SourceTolerance() to false)
        val value = BigFraction.ofLong(5L) * BigFraction.ofLong(2L).reciprocal()
        for ((policy, accepted) in policies) {
            val context = toleranceContext(policy)
            val session = MpsMode.newSession()
            val pipeline = session.loadLinear(source, context)
            val original = pipeline.originalSource
            val point = original.checkMpsWitness(listOf(BigFraction.ofLong(3), value))
            val output = session.output(context)

            val text = published(pipeline, point, output, Verdict.BEST_FOUND)
            assertEquals(accepted, point != null)

            assertEquals(accepted, "s SATISFIABLE" in text.lines(), text)
            assertEquals(accepted, text.lines().any { it.startsWith("v ") }, text)
            if (accepted) {
                assertTrue("o 2.5" in text.lines(), text)
                assertTrue("MPS source tolerance witness" in text, text)
            } else {
                assertTrue("s UNKNOWN" in text.lines(), text)
            }
            assertFalse("s OPTIMUM FOUND" in text.lines(), text)
        }
    }

    @Test
    fun `integral real definitions should retain original coordinates under either tolerance mode`() {
        for ((realFirst, exact) in listOf(false to false, false to true, true to false, true to true)) {
            val integer = " M0 'MARKER' 'INTORG'\n X DEF -3\n M1 'MARKER' 'INTEND'\n"
            val real = " Z COST 1 DEF 1\n"
            val source = sourceFile(
                ".mps",
                "ROWS\n N COST\n E DEF\nCOLUMNS\n" +
                    (if (realFirst) real + integer else integer + real) +
                    "RHS\n RHS DEF 2\nBOUNDS\n BV B X\n FR B Z\nENDATA\n",
            )

            val pipeline = MpsMode.newSession().loadLinear(source, RunContext(CliOptions(exact = exact)))
            val original = pipeline.originalSource
            val backing = pipeline.invocation.finiteProblem
            val point = assertNotNull(original.checkMpsWitness(
                original.variables.map { if (it.integer) BigFraction.ONE else BigFraction.ofLong(5) },
            ))

            assertEquals(listOf(realFirst, !realFirst), original.variables.map { !it.integer })
            assertEquals(if (exact) 2 else 1, backing.numIntVars)
            // Separable objectives keep Z without an auxiliary objective real coordinate.
            assertEquals(if (exact) 0 else 1, backing.numRealVars)
            val bounds = (0 until backing.numIntVars).map {
                backing.intBounds.lower(it) to backing.intBounds.upper(it)
            }.toSet()
            assertEquals(if (exact) setOf(0L to 1L, 2L to 5L) else setOf(0L to 1L), bounds)
            assertEquals(BigFraction.ofLong(5), point.objective)
            assertEquals(if (realFirst) "v Z=5 X=1" else "v X=1 Z=5", pipeline.render(point))
        }
    }

    @Test
    fun `retained MPS outputs should keep their source objective scope`() {
        val files = listOf("1.0000000000000000001", "2").map { coefficient ->
            sourceFile(
                ".mps",
                "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I R -1\n" +
                    " M1 'MARKER' 'INTEND'\n X COST $coefficient R 1\n" +
                    "BOUNDS\n LI B I 0\n LO B X 0.1\nENDATA\n",
            )
        }
        val session = MpsMode.newSession()
        val pipeline = session.loadLinear(files[0])
        val output = session.output(RunContext())
        val source = pipeline.originalSource
        val point = assertNotNull(source.checkMpsWitness(listOf(BigFraction.ZERO, BigFraction.ONE)))
        val rendered = pipeline.render(point)
        val next = session.loadLinear(files[1])
        next.render(assertNotNull(next.originalSource.checkMpsWitness(point.values)))

        val text = captureStdout {
            output.onExactSolution(rendered, checkNotNull(point.objective))
            output.onComplete(Verdict.BEST_FOUND)
        }

        assertTrue("o 1" in text.lines(), text)
        assertFalse("o 2" in text.lines(), text)
    }
}
