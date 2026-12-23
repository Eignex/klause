package com.eignex.klause.cli.output

import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.pipeline.toExactString
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import kotlin.coroutines.cancellation.CancellationException

internal class ArithmeticPublication(output: OutputProtocol) {
    private val output: ArithmeticOutput = output.asArithmetic()
    private var lastRendered: String? = null
    private var lastObjective: SourceValue? = null
    private var lastAcceptedVersion: Long? = null

    var solutions: Long = 0
        private set

    fun published(acceptedVersion: Long?): Boolean = acceptedVersion != null && acceptedVersion == lastAcceptedVersion

    fun publish(rendered: String, objective: SourceValue, acceptedVersion: Long? = null): Boolean =
        publish(objective, acceptedVersion) { rendered }

    // The stop that ends a solve also interrupts rendering, so a published version is never rendered again and an
    // interrupted point stays unpublished while earlier publications stand.
    fun publish(objective: SourceValue, acceptedVersion: Long? = null, render: () -> String): Boolean {
        // Refinement may veto publication, so it must run before either duplicate check.
        val sourceValue = output.arithmeticSourceValue(objective) ?: return false
        if (acceptedVersion != null && acceptedVersion == lastAcceptedVersion) return true
        val rendered = try {
            render()
        } catch (_: CancellationException) {
            return false
        }
        if (rendered == lastRendered && sameObjective(sourceValue, lastObjective)) {
            if (acceptedVersion != null) lastAcceptedVersion = acceptedVersion
            return true
        }
        if (!output.onArithmeticIncumbent(rendered, sourceValue)) return false
        lastRendered = rendered
        lastObjective = sourceValue
        lastAcceptedVersion = acceptedVersion
        solutions++
        return true
    }

    fun quadratic(
        render: (() -> String)?,
        result: QuadraticOptimizationResult,
        acceptedVersion: Long? = null,
        point: QuadraticIncumbent? = (result as? QuadraticOptimizationResult.WithIncumbent)?.incumbent,
    ): Boolean {
        if (render != null && point != null &&
            !publish(SourceValue.Algebraic(point.value), acceptedVersion, render)
        ) return false
        output.onQuadraticResult(null, result)
        return true
    }
}

internal fun arithmeticObjectiveText(objective: SourceValue): String = when (objective) {
    is SourceValue.Rational -> objective.value.toString()
    is SourceValue.Algebraic -> objective.value.toExactString()
    is SourceValue.Symbolic -> objective.value.toExactString()
    is SourceValue.Extension -> error("arithmetic objective requires its source renderer")
}

private fun sameObjective(first: SourceValue, second: SourceValue?): Boolean {
    fun rational(value: SourceValue?) = when (value) {
        is SourceValue.Rational -> value.value
        is SourceValue.Algebraic -> value.value.rational
        else -> null
    }
    val firstRational = rational(first)
    if (firstRational != null) return firstRational == rational(second)
    if (first is SourceValue.Algebraic && second is SourceValue.Algebraic) {
        return first.value === second.value || first.value.toExactString() == second.value.toExactString()
    }
    return first === second
}
