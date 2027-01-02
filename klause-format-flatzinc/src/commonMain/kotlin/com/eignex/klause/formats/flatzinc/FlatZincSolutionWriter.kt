package com.eignex.klause.formats.flatzinc

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.narrowToNearestDoubles
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.open.exactRational
import com.eignex.klause.solver.open.publicationNarrowing
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.approximateDouble
import com.eignex.klause.util.numeric.nearestDouble

/** Render one solved sample in FlatZinc output format. */
fun writeFlatZincSolution(program: FlatZincProgram, sample: Sample, outputObjective: Boolean = false): String =
    FlatZincValues(program, sample).render(outputObjective)

/** Render an open-theory witness in the FlatZinc solution protocol. */
fun writeFlatZincSolution(
    program: FlatZincProgram,
    assignment: OpenTheoryAssignment,
    outputObjective: Boolean = false,
): String = writeFlatZincSolution(program, assignment, outputObjective, publicationNarrowing())

internal fun writeFlatZincSolution(
    program: FlatZincProgram,
    assignment: OpenTheoryAssignment,
    outputObjective: Boolean,
    narrowing: ExecutionControl,
): String = FlatZincValues(program, assignment, narrowing).render(outputObjective)

@InternalKlauseApi
class FlatZincSolutionWriter(
    private val program: FlatZincProgram,
    private val applier: OznApplier?,
    private val outputObjective: Boolean,
    private val completeAssignment: Boolean,
) {
    fun render(sample: Sample): String =
        FlatZincValues(program, sample).render(outputObjective, applier, completeAssignment)

    fun render(assignment: OpenTheoryAssignment): String =
        FlatZincValues(program, assignment).render(outputObjective, applier, completeAssignment)
}

internal class FlatZincValues(
    val program: FlatZincProgram,
    val point: OpenTheoryAssignment,
    private val narrowing: ExecutionControl = publicationNarrowing(),
    private val finite: Boolean = false,
) {
    constructor(program: FlatZincProgram, sample: Sample) :
        this(program.forSample(sample), OpenTheoryAssignment.Sampled(sample), finite = true)

    private val sample = (point as? OpenTheoryAssignment.Sampled)?.sample
    val objective = objectiveColumn(program.solve)
    private val printed = HashSet<Int>()
    private val narrowed = HashMap<Int, AlgebraicReal>()
    private val published = program.publishedReals(point::boolValue, point::intValue, ::nearest, publicationNarrowing())

    // Only the open renderer carries symbolic coordinates. A rational sample takes priority in either renderer.
    private fun exactValue(id: Int): String? = when {
        sample == null -> point.realValue(id)
        sample.exactReals != null -> checkNotNull(sample.exactReals)[id].toString()
        finite -> sample.algebraicReals?.get(id)?.toExactString()
        sample.algebraicReals != null || sample.symbolicReals != null -> point.realValue(id)
        else -> null
    }

    // All displayed algebraic coordinates share the solution's private narrowing allowance.
    private fun root(id: Int): AlgebraicReal? {
        if (sample?.exactReals != null) return null
        narrowed[id]?.let { return it }
        val value = if (finite) sample?.algebraicReals?.get(id) else point.algebraicRealValue(id)
        return value?.let { narrowToNearestDoubles(listOf(it), narrowing).single() }?.also { narrowed[id] = it }
    }

    private fun nearest(id: Int): Double = root(id)?.approximateDouble ?: sample?.approximateRealValue(id)
        ?: exactRational(point.realValue(id)).toDouble()

    fun realValue(id: Int): Double {
        printed += id
        val value = published?.get(id) ?: nearest(id)
        return if (value.isInfinite()) (if (value > 0) Double.MAX_VALUE else -Double.MAX_VALUE) else value
    }

    private fun rounding(id: Int): String? = when {
        id !in printed -> null
        published?.get(id)?.let { it != nearest(id) } == true -> "tolerance"
        root(id)?.let { it.nearestDouble == null } == true -> "undetermined"
        nearest(id).isInfinite() -> "overflow"
        else -> null
    }

    fun members(layout: SetVarLayout): List<Int> =
        layout.elements.filterIndexed { i, _ -> point.boolValue(layout.indicatorBoolIds[i]) }

    fun render(
        outputObjective: Boolean,
        applier: OznApplier? = null,
        completeAssignment: Boolean = false,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): String = buildString {
        if (applier == null) {
            append(header())
            val items = program.outputItems
            if (items == null) assignments { append(it) }
            else for (item in items) {
                when (item) {
                    is OutputItem.Literal -> append(item.text)
                    is OutputItem.ShowVar -> append(scalar(item.name))
                    is OutputItem.ShowArray -> appendArray(item.name)
                }
            }
        } else {
            append(applier.evaluate(this@FlatZincValues, cancellation))
        }
        if (outputObjective) append(objectiveLine())
        appendCoordinates()
        // The OZN objective comment does not mark a coordinate as printed in the model output.
        if (applier != null && objective != null) insert(0, header())
        if (completeAssignment) appendAssignment()
        append("----------\n")
    }

    private fun header(): String {
        val column = objective ?: return ""
        val value = when (column.kind) {
            SolveDirective.ObjKind.Bool -> if (point.boolValue(column.varId)) "1" else "0"
            SolveDirective.ObjKind.Int -> point.intValue(column.varId)
            SolveDirective.ObjKind.Float -> {
                val exact = program.semantics.effective.feasibilityTolerance?.isExact != false
                exactValue(column.varId)?.takeIf { exact } ?: objectiveValue(column)
            }
        }
        return "% objective=$value\n"
    }

    private fun objectiveLine() = objective?.let { "_objective = ${objectiveValue(it)};\n" }.orEmpty()

    private fun objectiveValue(column: ObjectiveColumn): String = when (column.kind) {
        SolveDirective.ObjKind.Bool -> point.boolValue(column.varId).toString()
        SolveDirective.ObjKind.Int -> point.intValue(column.varId)
        SolveDirective.ObjKind.Float -> realValue(column.varId).toString()
    }

    private inline fun assignments(exact: Boolean = false, emit: (String) -> Unit) {
        val indicators = if (exact || program.setVarsByName.isEmpty()) emptySet<Int>() else buildSet {
            for (layout in program.setVarsByName.values) for (id in layout.indicatorBoolIds) add(id)
        }
        for ((name, id) in program.boolVarsByName) {
            if (id !in indicators) emit("$name = ${point.boolValue(id)};\n")
        }
        for ((name, id) in program.intVarsByName) {
            if (name !in program.floatVarsByName) emit("$name = ${point.intValue(id)};\n")
        }
        for ((name, coordinate) in program.floatVarsByName) {
            val id = coordinate.varId
            emit("$name = ${if (exact) exactValue(id) else realValue(id)};\n")
        }
        if (!exact) for ((name, layout) in program.setVarsByName) emit("$name = ${renderSet(layout)};\n")
    }

    private fun StringBuilder.appendCoordinates() {
        val floats = program.floatVarsByName
        if (floats.isEmpty()) return
        append("% klause-float-semantics: flatzinc-binary64\n")
        for ((name, b) in floats.entries.sortedBy { it.key }) {
            append("% klause-float-component: $name = exact")
            program.floatRepresentations[name]?.let { append(" component=${it.component}") }
            append('\n')
            rounding(b.varId)?.let { append("% klause-float-rounding: $name = $it\n") }
        }
        if (floats.values.any { exactValue(it.varId) == null }) return
        assignments(exact = true) { append("% klause-exact: ").append(it) }
        objective?.let {
            val value = if (it.kind == SolveDirective.ObjKind.Float) exactValue(it.varId) else objectiveValue(it)
            append("% klause-exact: _objective = $value;\n")
        }
    }

    private fun StringBuilder.appendAssignment() {
        val start = length
        fun unavailable(reason: String) {
            setLength(start)
            append("% klause-assignment-unavailable: $reason\n")
        }
        val bools = program.boolVarsByName.keys
        val ints = program.intVarsByName.keys
        if (program.floatVarsByName.isNotEmpty() || program.setVarsByName.isNotEmpty()) {
            return unavailable("integer and Boolean coordinates required")
        }
        if (bools.size.toLong() + ints.size > 65_536) return unavailable("coordinate limit")
        if ((bools.asSequence() + ints.asSequence()).sumOf { it.length.toLong() } > 4 * 1024 * 1024) {
            return unavailable("name limit")
        }
        append("% klause-assignment-begin: flatzinc-integer-v1\n")
        val prefix = "% klause-assignment: "
        var encodedSize = 100L
        fun appendLines(text: String): Boolean {
            var from = 0
            for (i in text.indices) {
                if (text[i] != '\n' && text[i] != '\r') continue
                if (i > from) {
                    encodedSize += prefix.length.toLong() + (i - from) + 1
                    if (encodedSize > 8 * 1024 * 1024) return false
                    append(prefix).appendRange(text, from, i).append('\n')
                }
                from = i + 1
            }
            return true
        }
        if (!appendLines(header())) return unavailable("text limit")
        assignments { if (!appendLines(it)) return unavailable("text limit") }
        if (!appendLines(objectiveLine())) return unavailable("text limit")
        append("% klause-assignment-end\n")
    }

    private fun scalar(name: String): String {
        program.setVarsByName[name]?.let { return renderSet(it) }
        program.boolVarsByName[name]?.let { return point.boolValue(it).toString() }
        program.floatVarsByName[name]?.let { return realValue(it.varId).toString() }
        program.intVarsByName[name]?.let { return point.intValue(it) }
        throw IllegalArgumentException("output: unknown var `$name`")
    }

    private fun renderSet(layout: SetVarLayout): String = members(layout).joinToString(", ", "{", "}")

    private fun StringBuilder.appendArray(name: String) {
        val array = program.arraysByName[name] ?: throw IllegalArgumentException("output: unknown array `$name`")
        append('[')
        when (array) {
            is FlatZincArray.BoolParam -> array.values.joinTo(this)
            is FlatZincArray.IntParam -> array.values.joinTo(this)
            is FlatZincArray.FloatParam -> array.values.joinTo(this)
            is FlatZincArray.IntSetParam -> array.values.joinTo(this) { it.render() }
            is FlatZincArray.SetVars -> array.layouts.joinTo(this) { renderSet(it) }
            is FlatZincArray.Vars -> for ((i, id) in array.varIds.withIndex()) {
                if (i > 0) append(", ")
                when (array.elementKind) {
                    FlatZincArray.Vars.ElementKind.Bool -> append(point.boolValue(id))
                    FlatZincArray.Vars.ElementKind.Int -> append(point.intValue(id))
                    FlatZincArray.Vars.ElementKind.Float ->
                        append(realValue(requireNotNull(array.floatCoordinates)[i].varId))
                }
            }
        }
        append(']')
    }
}

internal class ObjectiveColumn(val varId: Int, val kind: SolveDirective.ObjKind)

internal fun objectiveColumn(solve: SolveDirective): ObjectiveColumn? = when (solve) {
    is SolveDirective.Minimize -> ObjectiveColumn(solve.varId, solve.kind)
    is SolveDirective.Maximize -> ObjectiveColumn(solve.varId, solve.kind)
    SolveDirective.Satisfy -> null
}

private fun FlatZincProgram.forSample(sample: Sample): FlatZincProgram {
    require(sample.coordinateFrame == null || sample.coordinateFrame === problem) {
        "FlatZinc sample belongs to a different coordinate frame"
    }
    return this
}
