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
    ): String = renderValues(program.forSample(sample), FlatZincValues(sample), outputObjective, cancellation)

    /** Render an open-theory witness through the output model. */
    fun render(
        program: FlatZincProgram,
        assignment: OpenTheoryAssignment,
        outputObjective: Boolean = false,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): String = renderValues(program, FlatZincValues(assignment), outputObjective, cancellation)

    private fun renderValues(
        program: FlatZincProgram,
        sample: FlatZincValues,
        outputObjective: Boolean,
        cancellation: ExecutionControl,
    ): String {
        sample.checked(program)
        val cache = HashMap<String, OznValue?>()
        val rendered = evaluator.render(
            resolveBinding = { name -> cache.getOrPut(name) { resolveBinding(program, sample, name) } },
            cancellation = cancellation,
        )
        val objective = if (outputObjective) writeFlatZincObjectiveValue(program, sample) else ""
        val coordinates = writeFlatZincExactCoordinates(program, sample)
        return writeFlatZincObjective(program, sample) + rendered + objective + coordinates + "----------\n"
    }

    private fun resolveBinding(program: FlatZincProgram, sample: FlatZincValues, name: String): OznValue? {
        program.arraysByName[name]?.let { return arrayBindingFrom(it, sample) }
        program.setVarsByName[name]?.let { return setBindingFrom(it, sample) }
        program.floatVarsByName[name]?.let { return OznValue.FloatV(sample.floatValue(it)) }
        program.intVarsByName[name]?.let { return intBindingFrom(sample.intValue(it)) }
        program.boolVarsByName[name]?.let { return OznValue.BoolV(sample.boolValue(it)) }
        val objective = objectiveColumn(program.solve)?.takeIf { name == "_objective" } ?: return null
        return when (objective.kind) {
            SolveDirective.ObjKind.Float -> OznValue.FloatV(sample.realValue(objective.varId))
            SolveDirective.ObjKind.Int -> intBindingFrom(sample.intValue(objective.varId))
            SolveDirective.ObjKind.Bool -> OznValue.BoolV(sample.boolValue(objective.varId))
        }
    }

    private fun intBindingFrom(value: String): OznValue.IntV = OznValue.IntV(
        value.toLongOrNull() ?: throw OznParseException("integer binding outside signed 64-bit range: $value"),
    )

    private fun setBindingFrom(layout: SetVarLayout, sample: FlatZincValues): OznValue.SetV {
        val present = ArrayList<Long>()
        for (i in layout.elements.indices) {
            if (sample.boolValue(layout.indicatorBoolIds[i])) present.add(layout.elements[i].toLong())
        }
        return OznValue.SetV(present.toLongArray())
    }

    private fun setParamValue(name: String, set: FlatZincIntSet): OznValue =
        if (set.intervalCount == 1 && set.starts[0] < set.ends[0]) {
            OznValue.RangeV(set.starts[0], set.ends[0])
        } else {
            OznValue.SetV(
                set.toLongArrayOrNull()
                    ?: throw OznParseException("set parameter `$name` too large to materialize"),
            )
        }

    private fun arrayBindingFrom(arr: FlatZincArray, sample: FlatZincValues): OznValue = when (arr) {
        is FlatZincArray.BoolParam -> OznValue.ArrayV(arr.values.map { OznValue.BoolV(it) })

        is FlatZincArray.IntParam -> OznValue.ArrayV(arr.values.map { OznValue.IntV(it) })

        is FlatZincArray.FloatParam -> OznValue.ArrayV(arr.values.map { OznValue.FloatV(it) })

        is FlatZincArray.IntSetParam -> OznValue.ArrayV(arr.values.map { setParamValue(arr.name, it) })

        is FlatZincArray.SetVars -> OznValue.ArrayV(arr.layouts.map { setBindingFrom(it, sample) })

        is FlatZincArray.Vars -> OznValue.ArrayV(
            arr.varIds.mapIndexed { idx, v ->
                when (arr.elementKind) {
                    FlatZincArray.Vars.ElementKind.Bool -> OznValue.BoolV(sample.boolValue(v))

                    FlatZincArray.Vars.ElementKind.Int -> intBindingFrom(sample.intValue(v))

                    FlatZincArray.Vars.ElementKind.Float -> {
                        val b = requireNotNull(arr.floatCoordinates)[idx]
                        OznValue.FloatV(sample.floatValue(b))
                    }
                }
            },
        )
    }
}
