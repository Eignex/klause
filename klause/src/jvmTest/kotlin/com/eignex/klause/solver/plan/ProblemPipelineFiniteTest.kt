package com.eignex.klause.solver.plan

import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.util.ExecutionControl
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

@RunWith(Parameterized::class)
class ProblemPipelineFiniteTest(private val engine: FiniteEngine, private val text: String) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}: {1}")
        fun sources(): List<Array<Any>> = FiniteEngine.entries.flatMap { engine ->
            listOf(
                "(declare-const x Int) (declare-const y Int) (assert (<= 0 x 2)) " +
                    "(assert (<= 0 y 2)) (assert (distinct x y))",
                "(declare-const b Bool) (declare-const c Bool) (assert (distinct b (not c)))",
            ).map { arrayOf<Any>(engine, it) }
        }
    }

    @Test
    fun `a native finite source should not install unused arithmetic relations`() {
        val source = admitSmt(text)
        var installations = 0
        val providers = FactorProjectionProviders(encoder = EncoderProvider { factor, target ->
            val selected = BuiltInEncoderProvider.select(factor, target)
            if (!selected.enforcesSource) selected else Encoder(selected.support,
                selected.requiredIntegers, selected.requiredBooleans) { view, encoding ->
                installations++
                selected.install(view, encoding)
            }
        })

        val invocation = prepareSource(
            source.source, engine = engine, providers = providers, boundCancellation = ExecutionControl { true },
        )

        assertIs<SourceProblemRoute.Finite>(invocation.route)
        assertEquals(0, installations)
        assertEquals(engine, invocation.request.engine)
    }
}
