package com.eignex.klause.cli
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.output.linearNumericalSemantics
import com.eignex.klause.cli.output.linearOptimalityTolerance
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import kotlin.test.Test
import kotlin.test.assertContains

class LinearNumericalSemanticsTest {
    @Test
    fun `zero tolerance override should preserve declared defaults separately`() {
        val policy = mpsSemantics.resolve(SemanticOverrides(feasibilityTolerance = SourceTolerance()))

        val exported = linearNumericalSemantics(policy)

        assertContains(
            exported.substringBefore(""""effective":"""),
            """"feasibilityTolerance":{"absolute":"1/10000000","relative":"0/1"}""",
        )
        assertContains(
            exported.substringAfter(""""effective":"""),
            """"feasibilityTolerance":{"absolute":"0/1","relative":"0/1"}""",
        )
    }

    @Test
    fun `exact MPS loading should print a zero optimality gap`() {
        val context = RunContext(CliOptions(exact = true))

        context.sourceOverrides(mpsSemantics)

        val exported = linearOptimalityTolerance(checkNotNull(context.sourceSemantics))
        assertContains(
            exported.substringAfter(""""effective":"""),
            """{"absolute":"0/1","relative":"0/1"}""",
        )
    }
}
