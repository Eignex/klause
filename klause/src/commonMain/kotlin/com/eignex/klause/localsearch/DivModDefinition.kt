package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep.SweepNode
import com.eignex.klause.solution.Assignment
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

internal class DivModDefinition(private val relation: DivMod, override val out: Int) : SweepNode {
    override val outIsBool: Boolean get() = false
    override val boolInputs: IntArray get() = emptyIntArray()
    override val intInputs: IntArray = relation.divisor?.let { intArrayOf(relation.dividend, it) }
        ?: intArrayOf(relation.dividend)

    override fun eval(assignment: Assignment, domains: Array<IntDomain>): Long {
        val a = assignment.intValue(relation.dividend)
        val domain = domains[out]
        val b = relation.divisor?.let(assignment::intValue)
            ?: relation.constantDivisor?.takeIf { it.fitsLong() }?.toLongExact()
        if (b != null) {
            relation.withWordOutputs(a, b) { quotient, remainder ->
                return domain.clamp(if (out == relation.quotient) quotient else remainder)
            }
        }
        // MIN_VALUE / -1 has a wide quotient but a representable remainder.
        val divisor = b?.let { bigIntOf(it) } ?: checkNotNull(relation.constantDivisor)
        val outputs = relation.outputs(bigIntOf(a), divisor)
            ?: return SweepNode.NO_WRITE
        val exact = if (out == relation.quotient) outputs.first else outputs.second
        val value = when {
            exact < bigIntOf(domain.min) -> domain.min
            exact > bigIntOf(domain.max) -> domain.max
            else -> exact.toLongExact()
        }
        return domain.clamp(value)
    }
}

internal fun divModDefinitions(
    problem: Problem,
    cancellation: ExecutionControl = ExecutionControl.Never,
): List<SweepNode> {
    val definitions = ArrayList<SweepNode>()
    for (factor in problem.factors) {
        if (cancellation.stoppedAfter()) return emptyList()
        val relation = (factor as? DivMod)?.takeIf { !it.isWide } ?: continue
        for (output in listOf(relation.quotient, relation.remainder)) {
            if (cancellation.stoppedAfter()) return emptyList()
            if (relation.quotient == relation.remainder || output == relation.dividend || output == relation.divisor ||
                !problem.intBounds.hasLower(output) || problem.intBounds.lower(output) == Long.MIN_VALUE
            ) continue
            definitions += DivModDefinition(relation, output)
        }
    }
    return if (cancellation()) emptyList() else definitions
}
