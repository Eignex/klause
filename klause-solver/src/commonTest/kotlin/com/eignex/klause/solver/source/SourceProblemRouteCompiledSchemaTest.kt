package com.eignex.klause.solver.source

import com.eignex.klause.compile.compile
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.model.FloatSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.schema.FloatHandle
import com.eignex.klause.schema.eq
import com.eignex.klause.schema.times
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.skema.SchemaDef
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame

class SourceProblemRouteCompiledSchemaTest {
    @Test
    fun `a compiled real affine objective should retain the declared coordinate beside product auxiliaries`() {
        val x = FloatHandle("x", -1.0, 1.0)
        val y = FloatHandle("y", 0.0, 1.0)
        val source = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to FloatSpec(-1.0, 1.0),
                "y" to FloatSpec(0.0, 1.0),
                "square" to NamedConstraint((x * x) eq y),
            ),
        ).compile()
        val objective = source.minimize(y)

        val exact = objective.toQuadraticObjectiveSpec()
        val route = assertIs<SourceProblemRoute.Polynomial>(source.problem.pipelineRoute(objective))

        assertSame(objective, route.objective)
        assertSame(objective, route.preparedPlan.objective)
        assertEquals(QuadraticVariable.Real(assertNotNull(source.sourceRealId(y))), exact.terms.single().first)
    }
}
