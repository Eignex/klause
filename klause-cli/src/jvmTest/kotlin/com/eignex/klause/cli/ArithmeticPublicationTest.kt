package com.eignex.klause.cli
import com.eignex.klause.cli.mode.SmtLibOutput
import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.ForwardingOutput
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.util.numbers.BigFraction
import java.io.IOException
import java.io.OutputStream
import java.io.PrintStream
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse

class ArithmeticPublicationTest {
    @Test
    fun `an accepted identity should suppress a final equivalent source-owned representation`() {
        var emitted = 0
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                emitted++
                return true
            }
        }
        val publication = ArithmeticPublication(output)
        val first = object : SourceValue.Extension {}
        val equivalent = object : SourceValue.Extension {}

        publication.publish("first source representation", first, acceptedVersion = 1L)
        publication.publish("equivalent final representation", equivalent, acceptedVersion = 1L)

        assertEquals(1, emitted)
        assertEquals(1L, publication.solutions)
    }

    @Test
    fun `source refinement should be able to veto a repeated accepted identity`() {
        var permitted = true
        var emitted = 0
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun arithmeticSourceValue(objective: SourceValue): SourceValue? =
                if (permitted) objective else null

            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                emitted++
                return true
            }
        }
        val publication = ArithmeticPublication(output)
        val value = SourceValue.Rational(BigFraction.ONE)
        publication.publish("x=1", value, acceptedVersion = 1L)
        permitted = false

        val accepted = publication.publish("x=1", value, acceptedVersion = 1L)

        assertEquals(false, accepted)
        assertEquals(1, emitted)
        assertEquals(1L, publication.solutions)
    }

    @Test
    fun `an interrupted rendering should keep the earlier publication`() {
        val received = mutableListOf<String>()
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                received += rendered
                return true
            }
        }
        val publication = ArithmeticPublication(output)
        publication.publish(SourceValue.Rational(BigFraction.ofLong(2)), acceptedVersion = 1L) { "x=2" }

        val accepted = publication.publish(SourceValue.Rational(BigFraction.ONE), acceptedVersion = 2L) {
            throw CancellationException("deadline")
        }

        assertFalse(accepted)
        assertEquals(listOf("x=2"), received)
        assertEquals(1L, publication.solutions)
    }

    @Test
    fun `a failed stdout stream should abort protocol publication`() {
        val output = SmtLibOutput()
        val publication = ArithmeticPublication(output)
        val previous = System.out
        val failed = PrintStream(object : OutputStream() {
            override fun write(b: Int): Unit = throw IOException("closed consumer")
        })

        System.setOut(failed)
        try {
            assertFailsWith<IllegalStateException> {
                publication.publish("(\n  (define-fun x () Int 1)\n)", SourceValue.Rational(BigFraction.ONE))
            }
        } finally {
            System.setOut(previous)
            failed.close()
        }

        assertEquals(0L, publication.solutions)
    }

    @Test
    fun `two accepted incumbents should reach the consumer before terminal return`() {
        val received = mutableListOf<Pair<String, SourceValue>>()
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                received.add(rendered to objective)
                return true
            }
        }
        val publication = ArithmeticPublication(output)
        val first: SourceValue = SourceValue.Rational(BigFraction.ofLong(3))
        val second: SourceValue = SourceValue.Rational(BigFraction.ofLong(2))

        publication.publish("x=3", first)
        assertEquals(listOf("x=3" to first), received)
        publication.publish("x=2", second)

        assertEquals(listOf("x=3" to first, "x=2" to second), received)
        assertEquals(2L, publication.solutions)
    }

    @Test
    fun `repeating the final assignment and objective should emit no duplicate`() {
        val received = mutableListOf<String>()
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                received.add(rendered)
                return true
            }
        }
        val publication = ArithmeticPublication(output)

        publication.publish("x=2", SourceValue.Rational(BigFraction.ofLong(2)))
        publication.publish("x=2", SourceValue.Rational(BigFraction.ofLong(2)))

        assertEquals(listOf("x=2"), received)
        assertEquals(1L, publication.solutions)
    }

    @Test
    fun `consumer failure should propagate without recording successful publication`() {
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                error("closed output")
            }
        }
        val publication = ArithmeticPublication(output)

        assertFailsWith<IllegalStateException> {
            publication.publish("x=1", SourceValue.Rational(BigFraction.ONE))
        }

        assertEquals(0L, publication.solutions)
    }

    @Test
    fun `a source renderer veto should not be counted or retained as a publication`() {
        var permitted = false
        var emitted = 0
        val output = object : ForwardingOutput(SmtLibOutput()) {
            override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
                if (!permitted) return false
                emitted++
                return true
            }
        }
        val publication = ArithmeticPublication(output)
        val objective = SourceValue.Rational(BigFraction.ONE)

        publication.publish("x=1", objective)
        assertEquals(0L, publication.solutions)
        permitted = true
        publication.publish("x=1", objective)

        assertEquals(1, emitted)
        assertEquals(1L, publication.solutions)
    }
}
