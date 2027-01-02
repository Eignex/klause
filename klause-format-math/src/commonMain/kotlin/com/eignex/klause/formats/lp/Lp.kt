package com.eignex.klause.formats.lp

import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.MipParsedModel
import com.eignex.klause.formats.MipQuadraticTerms
import com.eignex.klause.formats.SourceNumber
import com.eignex.klause.formats.SourceNumberInterrupted
import com.eignex.klause.formats.prepare
import com.eignex.klause.formats.sourceNumberCheckpoint
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.UndeclaredIntegerBounds
import com.eignex.klause.ir.UndeclaredRealBounds
import com.eignex.klause.ir.numericalOptimalityTolerance
import com.eignex.klause.ir.numericalSourceTolerance
import com.eignex.klause.ir.semantic
import com.eignex.klause.lowering.QuadraticSourceTerm
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.source.DeferredSource
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.io.lineSequence
import com.eignex.util.numbers.BigFraction

/** Raised for malformed LP input or an unsupported LP construct. */
class LpFormatException(message: String) : FormatException("LP", message)

internal fun lpError(message: String): Nothing = throw LpFormatException(message)

/** The default numerical policy and nonnegative declaration defaults of an LP source. */
val lpSemantics: SourceSemantics = SourceSemantics(
    format = SourceFormat.LP,
    numericAuthority = NumericAuthority.BINARY64_LITERALS,
    undeclaredIntegers = UndeclaredIntegerBounds(lower = 0),
    undeclaredReals = UndeclaredRealBounds(lower = SemanticRational.ZERO),
    feasibilityTolerance = numericalSourceTolerance,
    optimalityTolerance = numericalOptimalityTolerance,
)

internal data class LpProduct(val first: Int, val second: Int, val coefficient: SourceNumber)

/** Parsed LP declarations, rows, objective and extensions awaiting budgeted preparation. */
class LpModel internal constructor(
    /** Effective interpretation captured for the full input. */
    override val semantics: EffectiveSourceSemantics,
    private val parsed: MipParsedModel,
    private val objectiveProducts: List<LpProduct>,
    private val rowProducts: Map<Int, List<LpProduct>>,
) : DeferredSource {
    /** Source optimization direction, or null for a satisfaction model. */
    override val embeddedObjectiveSense: ObjectiveSense? get() = parsed.objectiveSense

    /** Whether the input contains an exact analytic relationship. */
    val hasFunctionConstraints: Boolean get() = parsed.hasFunctionConstraints

    /** Whether the input contains quadratic objective or constraint blocks. */
    val isQuadratic: Boolean get() = objectiveProducts.isNotEmpty() || rowProducts.isNotEmpty()

    /** Row labels in source order. Unnamed rows have generated labels. */
    val rowNames: List<String> by lazy(LazyThreadSafetyMode.NONE) {
        val rowLabels = parsed.rows.map { it.name } + parsed.expressions?.rows.orEmpty().map { it.name }
        val used = rowLabels.filterNotNull().toHashSet()
        var next = 1
        rowLabels.map { label ->
            label ?: generateSequence { "c${next++}" }.first(used::add)
        }
    }

    override fun prepare(
        settings: ProblemSettings,
        cancellation: ExecutionControl,
        boundCancellation: ExecutionControl,
    ): DeferredSourceOutcome {
        if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        val quadratics = try {
            quadraticTerms(cancellation.sourceNumberCheckpoint())
        } catch (_: SourceNumberInterrupted) {
            return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        }
        return parsed.prepare(semantics, quadratics, rowNames, settings, cancellation)
    }

    private fun quadraticTerms(checkpoint: (Long) -> Unit): MipQuadraticTerms<QuadraticSourceTerm>? {
        val objective = coalesced(objectiveProducts, checkpoint)
        val rows = HashMap<Int, List<QuadraticSourceTerm>>()
        for ((row, products) in rowProducts) {
            val terms = coalesced(products, checkpoint)
            if (terms.isNotEmpty()) rows[row] = terms
        }
        return if (objective.isEmpty() && rows.isEmpty()) null
        else MipQuadraticTerms(objective, { rows[it] }) { _, term -> term }
    }

    private fun coalesced(products: List<LpProduct>, checkpoint: (Long) -> Unit): List<QuadraticSourceTerm> {
        val sums = LinkedHashMap<Pair<Int, Int>, BigFraction>(products.size)
        for (product in products) {
            checkpoint(1L)
            val pair = minOf(product.first, product.second) to maxOf(product.first, product.second)
            sums[pair] = (sums[pair] ?: BigFraction.ZERO) + product.coefficient.toFraction(checkpoint)
        }
        val terms = ArrayList<QuadraticSourceTerm>(sums.size)
        for ((pair, sum) in sums) {
            checkpoint(1L)
            val coefficient = if (!semantics.relaxesFeasibility) sum else BigFraction.ofDouble(sum.toDouble())
                ?: lpError("a sum of LP terms exceeds the finite numerical range")
            if (!coefficient.isZero) {
                terms += QuadraticSourceTerm(pair.first, pair.second, coefficient.semantic())
            }
        }
        return terms
    }
}

/** Reads single-objective linear, quadratic and mixed-integer models in LP format. */
object Lp {
    /** Parse LP [text] under [overrides], retaining written decimals at zero feasibility tolerance. */
    fun parse(text: String, overrides: SemanticOverrides = SemanticOverrides()): LpModel =
        parse(StringCharSource(text), overrides)

    /** Parse [source] line by line under [overrides]. */
    fun parse(source: CharSource, overrides: SemanticOverrides = SemanticOverrides()): LpModel {
        val declared = if (lpSemantics.resolve(overrides).relaxesFeasibility) lpSemantics
        else lpSemantics.copy(numericAuthority = NumericAuthority.DECIMAL_LITERALS)
        return LpReader(LpTokens(source.lineSequence()), declared.resolve(overrides)).read()
    }
}
