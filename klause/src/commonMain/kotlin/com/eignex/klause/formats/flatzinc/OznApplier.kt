package com.eignex.klause.formats.flatzinc

import com.eignex.klause.formats.minizinc.*
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.util.ExecutionControl

/** Renders solver samples through a parsed `.ozn` template. */
class OznApplier(oznSource: String) {
    private val evaluator = OznEvaluator(OznParser(OznLexer(oznSource).tokenize()).parse())

    /** Render one solution block ending with `----------\n`. */
    fun render(
        program: FlatZincProgram,
        sample: Sample,
        outputObjective: Boolean = false,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): String = FlatZincValues(program, sample).render(outputObjective, this, cancellation = cancellation)

    /** Render an open-theory witness through the output model. */
    fun render(
        program: FlatZincProgram,
        assignment: OpenTheoryAssignment,
        outputObjective: Boolean = false,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): String = FlatZincValues(program, assignment).render(outputObjective, this, cancellation = cancellation)

    internal fun evaluate(sample: FlatZincValues, cancellation: ExecutionControl): String {
        val cache = HashMap<String, OznValue?>()
        return evaluator.render(
            resolveBinding = { name -> cache.getOrPut(name) { sample.resolveBinding(name) } },
            cancellation = cancellation,
        )
    }

    private fun FlatZincValues.resolveBinding(name: String): OznValue? {
        program.arraysByName[name]?.let { return arrayBindingFrom(it) }
        program.setVarsByName[name]?.let { return setBindingFrom(it) }
        program.floatVarsByName[name]?.let { return OznValue.FloatV(realValue(it.varId)) }
        program.intVarsByName[name]?.let { return intBindingFrom(point.intValue(it)) }
        program.boolVarsByName[name]?.let { return OznValue.BoolV(point.boolValue(it)) }
        val column = objective?.takeIf { name == "_objective" } ?: return null
        return when (column.kind) {
            SolveDirective.ObjKind.Float -> OznValue.FloatV(realValue(column.varId))
            SolveDirective.ObjKind.Int -> intBindingFrom(point.intValue(column.varId))
            SolveDirective.ObjKind.Bool -> OznValue.BoolV(point.boolValue(column.varId))
        }
    }

    private fun intBindingFrom(value: String): OznValue.IntV = OznValue.IntV(
        value.toLongOrNull() ?: throw OznParseException("integer binding outside signed 64-bit range: $value"),
    )

    private fun FlatZincValues.setBindingFrom(layout: SetVarLayout): OznValue.SetV =
        OznValue.SetV(members(layout).map { it.toLong() }.toLongArray())

    private fun setParamValue(name: String, set: FlatZincIntSet): OznValue =
        if (set.intervalCount == 1 && set.starts[0] < set.ends[0]) {
            OznValue.RangeV(set.starts[0], set.ends[0])
        } else {
            OznValue.SetV(
                set.toLongArrayOrNull()
                    ?: throw OznParseException("set parameter `$name` too large to materialize"),
            )
        }

    private fun FlatZincValues.arrayBindingFrom(arr: FlatZincArray): OznValue = when (arr) {
        is FlatZincArray.BoolParam -> OznValue.ArrayV(arr.values.map { OznValue.BoolV(it) })

        is FlatZincArray.IntParam -> OznValue.ArrayV(arr.values.map { OznValue.IntV(it) })

        is FlatZincArray.FloatParam -> OznValue.ArrayV(arr.values.map { OznValue.FloatV(it) })

        is FlatZincArray.IntSetParam -> OznValue.ArrayV(arr.values.map { setParamValue(arr.name, it) })

        is FlatZincArray.SetVars -> OznValue.ArrayV(arr.layouts.map { setBindingFrom(it) })

        is FlatZincArray.Vars -> OznValue.ArrayV(
            arr.varIds.mapIndexed { idx, v ->
                when (arr.elementKind) {
                    FlatZincArray.Vars.ElementKind.Bool -> OznValue.BoolV(point.boolValue(v))

                    FlatZincArray.Vars.ElementKind.Int -> intBindingFrom(point.intValue(v))

                    FlatZincArray.Vars.ElementKind.Float -> {
                        val b = requireNotNull(arr.floatCoordinates)[idx]
                        OznValue.FloatV(realValue(b.varId))
                    }
                }
            },
        )
    }
}
