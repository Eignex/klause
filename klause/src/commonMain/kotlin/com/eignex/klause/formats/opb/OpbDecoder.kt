package com.eignex.klause.formats.opb

import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.toLinearOp
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.BooleanSourceLayout
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.NumberedBooleanProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.constsOf
import com.eignex.klause.ir.holds
import com.eignex.klause.lowering.ProblemBuilder
import com.eignex.klause.lowering.postEquivalence
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.klause.model.PbOp
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal object OpbDecoder {

    fun prepare(
        document: OpbDocument,
        settings: ProblemSettings,
        cancellation: ExecutionControl,
    ): DeferredSourceOutcome {
        if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        val ids = BooleanSourceLayout.Builder(document.numDeclaredVars)
        var top: Long? = null
        var hasNegativeCost = false
        var hasObjectiveProducts = false
        for (statement in document.statements) {
            if (cancellation.stoppedAfter()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
            when (statement) {
                is OpbStatement.SoftHeader -> top = statement.top
                is OpbStatement.Constraint -> {
                    if ((statement.softCost ?: 0L) < 0L) hasNegativeCost = true
                    if (!ids.includeTerms(statement.relation.terms, cancellation)) {
                        return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
                    }
                }
                is OpbStatement.Objective -> {
                    val terms = statement.terms
                    if (!ids.includeTerms(terms, cancellation)) {
                        return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
                    }
                    if (terms !is OpbTerms || terms.hasProducts) hasObjectiveProducts = true
                }
            }
        }

        val layout = ids.build()

        fun lower(reduceObjective: Boolean): DeferredSourceOutcome {
            val lowering = Lowering(
                layout?.active ?: document.numDeclaredVars,
                layout,
                document,
                settings,
                document.semantics,
                top,
                nonnegativeCosts = !hasNegativeCost,
                cancellation = cancellation,
                reduceObjective = reduceObjective,
            )
            return try {
                for (statement in document.statements) {
                    if (!lowering.accept(statement)) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
                }
                lowering.finish()
            } catch (_: BooleanCapacityExceeded) {
                DeferredSourceOutcome.Declined(
                    TerminationReason.RepresentationDeclined,
                    "OPB indicators exceed the supported Boolean variable range",
                )
            }
        }

        val result = lower(reduceObjective = true)
        // Merging two representable product prices into an existing column can overflow it.
        // In that case the original gates keep those prices on distinct columns.
        return if (hasObjectiveProducts && result is DeferredSourceOutcome.Declined &&
            result.reason == TerminationReason.RepresentationDeclined
        ) {
            lower(reduceObjective = false)
        } else result
    }

    private fun BooleanSourceLayout.Builder.includeTerms(
        terms: List<OpbTerm>,
        cancellation: ExecutionControl,
    ): Boolean {
        if (terms is OpbTerms && !terms.hasProducts) {
            for (index in terms.indices) {
                if (cancellation.stoppedAfter()) return false
                include(Lit.variable(terms.literal(index)))
            }
        } else {
            for (term in terms) {
                if (cancellation.stoppedAfter(term.literals.size.toLong().coerceAtLeast(1L))) return false
                includeLiterals(term.literals)
            }
        }
        return true
    }

    private class BooleanCapacityExceeded : RuntimeException()

    private class Lowering(
        activeVars: Int,
        private val layout: BooleanSourceLayout?,
        private val document: OpbDocument,
        settings: ProblemSettings,
        private val semantics: EffectiveSourceSemantics,
        expectedSoftTop: Long?,
        private val nonnegativeCosts: Boolean,
        private val cancellation: ExecutionControl,
        private val reduceObjective: Boolean,
    ) {
        private val builder = ProblemBuilder(settings, semantics).apply { reserveBoolVars(activeVars) }
        private val boolFolds = ArrayList<BoolFoldDefinition>()
        private val productCache = HashMap<List<Int>, Int>()
        private val retainHardConstants = HardRowConstants()::retain
        private val objectiveProducts = OpbProducts(cancellation)
        private val objectiveWeights = HashMap<Int, BigInt>()
        private var objectiveConstant = BIG_ZERO
        private var hasObjective = false
        private var softTop: Long? = null
        private val hardeningTop = expectedSoftTop?.takeIf { nonnegativeCosts && it > 0L }
        private val softCosts = LongArrayList()
        private val softViolations = IntArrayList()
        private val fixedCosts = LongArrayList()
        private var fixedCost = BIG_ZERO

        private fun newIndicator(): Int {
            if (builder.numBoolVars == Lit.MAX_BOOL_VARS) throw BooleanCapacityExceeded()
            return builder.newBool()
        }

        fun accept(statement: OpbStatement): Boolean {
            if (cancellation()) return false
            return when (statement) {
                is OpbStatement.Objective -> {
                    hasObjective = true
                    val terms = statement.terms
                    when {
                        terms is OpbTerms && !terms.hasProducts -> addObjective(terms)
                        reduceObjective -> objectiveProducts.add(terms)
                        else -> addOriginalProducts(terms)
                    }
                }

                is OpbStatement.SoftHeader -> {
                    cancellation.charge(1L)
                    hasObjective = true
                    softTop = statement.top
                    !cancellation()
                }

                is OpbStatement.Constraint -> addConstraint(statement.relation, statement.softCost)
            }
        }

        private fun addConstraint(relation: OpbRelation, softCost: Long?): Boolean {
            val terms = relation.terms
            if (terms is OpbTerms && !terms.hasProducts) return lowerConstraint(relation, softCost)
            val products = OpbProducts(cancellation)
            if (!products.add(terms)) return false
            return lowerConstraint(relation.copy(terms = products.reduce() ?: return false), softCost)
        }

        private fun lowerConstraint(relation: OpbRelation, softCost: Long?): Boolean {
            val terms = relation.terms
            val literals = lowerLiterals(terms) ?: return false
            if (softCost != null) hasObjective = true
            // A single penalty at or above the top excludes a violation even when every other row holds.
            val hardened = softCost != null && hardeningTop != null && softCost >= hardeningTop
            if (!hardened && softCost != null && literals.all { Lit.variable(it) == Lit.variable(literals[0]) }) {
                return foldUnary(relation, literals, softCost)
            }
            val sat = if (hardened) null else softCost?.let { newIndicator() }
            val signedWeights = (terms as? OpbTerms)?.longCoefficients
            builder.factors += if (signedWeights != null && relation.bound.fitsLong()) {
                val bound = relation.bound.toLongExact()
                if (sat == null) {
                    hardUnitClauseOrNull(signedWeights, literals, relation.op, bound)
                        ?: PseudoBoolean(signedWeights, literals, relation.op, bound, retainHardConstants)
                } else {
                    ReifiedPseudoBoolean(sat, signedWeights, literals, relation.op, bound)
                }
            } else {
                val weights = if (terms is OpbTerms) {
                    Array(terms.size) { terms.coefficient(it) }
                } else {
                    val iterator = terms.iterator()
                    Array(terms.size) { iterator.next().coefficient }
                }
                if (sat == null) {
                    hardUnitClauseOrNull(weights, literals, relation.op, relation.bound)
                        ?: PseudoBoolean(weights, literals, relation.op, relation.bound)
                } else {
                    ReifiedPseudoBoolean(sat, weights, literals, relation.op, relation.bound)
                }
            }
            if (sat != null) {
                val cost = checkNotNull(softCost)
                softCosts.add(cost)
                softViolations.add(Lit.make(sat, positive = false))
            }
            return !cancellation()
        }

        private fun foldUnary(relation: OpbRelation, literals: IntArray, cost: Long): Boolean {
            val variable = if (literals.isEmpty()) null else Lit.variable(literals[0])
            var atFalse = BIG_ZERO
            var atTrue = BIG_ZERO
            val terms = relation.terms
            for (index in literals.indices) {
                val literal = literals[index]
                if (cancellation.stoppedAfter()) return false
                val weight = if (terms is OpbTerms) terms.coefficient(index) else terms[index].coefficient
                if (Lit.isPositive(literal)) atTrue += weight else atFalse += weight
            }
            val op = relation.op.toLinearOp()
            val holdsWhenFalse = op.holds(atFalse.compareTo(relation.bound))
            val holdsWhenTrue = op.holds(atTrue.compareTo(relation.bound))
            if (holdsWhenFalse != holdsWhenTrue) {
                softViolations.add(Lit.make(checkNotNull(variable), positive = holdsWhenFalse))
                softCosts.add(cost)
            } else if (!holdsWhenFalse) {
                fixedCosts.add(cost)
                fixedCost += bigIntOf(cost)
            }
            return !cancellation()
        }

        fun finish(): DeferredSourceOutcome {
            if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
            val products = objectiveProducts.reduce()
                ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
            if (!addObjective(products)) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
            val top = softTop
            if (top != null) {
                val remaining = bigIntOf(top) - fixedCost
                if (remaining <= BIG_ZERO && (softViolations.size == 0 || nonnegativeCosts)) {
                    return DeferredSourceOutcome.Refuted(semantics)
                }
                if (softViolations.size > 0) {
                    val bound = remaining - BIG_ONE
                    builder.factors += if (bound.fitsLong()) {
                        PseudoBoolean(
                            softCosts.toLongArray(), softViolations.toIntArray(), PbOp.LE, bound.toLongExact(),
                        )
                    } else {
                        val weights = Array(softCosts.size) { bigIntOf(softCosts[it]) }
                        PseudoBoolean(weights, softViolations.toIntArray(), PbOp.LE, bound)
                    }
                }
            }
            val objective = if (hasObjective) {
                when (val built = buildObjective()) {
                    is ObjectiveResult.Ready -> built.spec
                    is ObjectiveResult.Declined -> return built.outcome
                }
            } else null
            if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
            val compact = builder.build()
            val problem = if (layout == null) compact else NumberedBooleanProblem(compact, layout)
            val attachment = SourceAttachment(problem, emptyIntArray(), boolFolds)
            val linearObjective = objective?.toLinearObjective()?.inBooleanLayout(layout)
            return DeferredSourceOutcome.Ready(
                attachment = attachment,
                objective = linearObjective,
                sense = if (linearObjective != null) ObjectiveSense.MINIMIZE else null,
                exactObjectiveValue = when {
                    linearObjective == null -> null
                    layout == null -> linearObjective::evaluateExact
                    else -> { sample ->
                        if (sample.numbered?.layout === layout) linearObjective.evaluateExact(sample)
                        else document.sourceCost(sample)
                    }
                },
            )
        }

        private sealed interface ObjectiveResult {
            class Ready(val spec: LinearObjectiveSpec) : ObjectiveResult
            class Declined(val outcome: DeferredSourceOutcome.Declined) : ObjectiveResult
        }

        private fun buildObjective(): ObjectiveResult {
            if ((softViolations.size > 0 || fixedCosts.size > 0) && !pricePenalties()) return cancelledObjective()
            val weights = LongArray(builder.numBoolVars)
            for ((variable, weight) in objectiveWeights) {
                if (cancellation.stoppedAfter()) return cancelledObjective()
                if (!weight.fitsLong()) return overflow("objective coefficient", weight)
                weights[variable] = weight.toLongExact()
            }
            if (!objectiveConstant.fitsLong()) return overflow("objective constant", objectiveConstant)
            return ObjectiveResult.Ready(LinearObjectiveSpec.takeBoolWeights(weights, objectiveConstant.toLongExact()))
        }

        private fun pricePenalties(): Boolean {
            var constant = objectiveConstant + fixedCost
            val folded = HashMap<Int, BigInt>()
            for (index in 0 until softViolations.size) {
                if (cancellation.stoppedAfter()) return false
                val literal = softViolations[index]
                val variable = Lit.variable(literal)
                val cost = bigIntOf(softCosts[index])
                val previous = folded[variable] ?: objectiveWeights[variable] ?: BIG_ZERO
                folded[variable] = if (Lit.isPositive(literal)) previous + cost else previous - cost
                if (!Lit.isPositive(literal)) constant += cost
            }
            // Keep the reification bidirectional even for equality. Its complement can carry the
            // price directly when expanding cost * (1 - satisfied) would overflow the offset.
            if (!constant.fitsLong()) return priceDirectly()
            objectiveConstant = constant
            for (index in 0 until softViolations.size) {
                if (cancellation.stoppedAfter()) return false
                val literal = softViolations[index]
                val variable = Lit.variable(literal)
                val combined = folded.getValue(variable)
                if (combined.fitsLong()) {
                    objectiveWeights[variable] = combined
                } else {
                    // Keep the offset already counted above and split only the overflowing column.
                    val cost = bigIntOf(softCosts[index])
                    if (Lit.isPositive(literal)) {
                        priceSeparately(literal, cost)
                    } else if (softCosts[index] == Long.MIN_VALUE) {
                        objectiveConstant -= cost
                        priceSeparately(literal, cost)
                    } else {
                        priceSeparately(Lit.negate(literal), -cost)
                    }
                }
            }
            return true
        }

        private fun priceDirectly(): Boolean {
            if ((objectiveConstant + fixedCost).fitsLong()) {
                objectiveConstant += fixedCost
            } else {
                for (index in 0 until fixedCosts.size) {
                    if (cancellation.stoppedAfter()) return false
                    val variable = newIndicator()
                    builder.factors += Clause(intArrayOf(Lit.make(variable, true)))
                    objectiveWeights[variable] = bigIntOf(fixedCosts[index])
                }
            }
            for (index in 0 until softViolations.size) {
                if (cancellation.stoppedAfter()) return false
                priceSeparately(softViolations[index], bigIntOf(softCosts[index]))
            }
            return true
        }

        private fun priceSeparately(violation: Int, cost: BigInt) {
            val variable = newIndicator()
            builder.postEquivalence(Lit.make(variable, true), violation)
            objectiveWeights[variable] = cost
        }

        private fun cancelledObjective() =
            ObjectiveResult.Declined(DeferredSourceOutcome.Declined(TerminationReason.Cancelled))

        private fun overflow(role: String, value: BigInt): ObjectiveResult.Declined = ObjectiveResult.Declined(
            DeferredSourceOutcome.Declined(
                TerminationReason.RepresentationDeclined,
                "OPB $role exceeds the supported 64-bit range: '$value'",
            ),
        )

        private fun addOriginalProducts(terms: List<OpbTerm>): Boolean {
            for ((weight, literals) in terms) {
                val literal = literalFor(literals.sortedArray()) ?: return false
                addObjectiveTerm(weight, literal)
            }
            return !cancellation()
        }

        private fun addObjective(terms: List<OpbTerm>): Boolean {
            if (terms is OpbTerms) {
                for (index in terms.indices) {
                    val literal = literalFor(terms, index) ?: return false
                    addObjectiveTerm(terms.coefficient(index), literal)
                }
            } else {
                for (term in terms) {
                    val literal = literalFor(term.literals) ?: return false
                    addObjectiveTerm(term.coefficient, literal)
                }
            }
            return !cancellation()
        }

        private fun addObjectiveTerm(weight: BigInt, literal: Int) {
            val variable = Lit.variable(literal)
            val previous = objectiveWeights[variable] ?: BIG_ZERO
            if (Lit.isPositive(literal)) {
                objectiveWeights[variable] = previous + weight
            } else {
                objectiveWeights[variable] = previous + -weight
                objectiveConstant += weight
            }
        }

        private fun lowerLiterals(terms: List<OpbTerm>): IntArray? {
            if (terms.isEmpty()) {
                cancellation.charge(1L)
                return if (cancellation()) null else emptyIntArray()
            }
            val result = IntArray(terms.size)
            if (terms is OpbTerms) {
                for (index in terms.indices) {
                    result[index] = literalFor(terms, index) ?: return null
                }
            } else {
                val iterator = terms.iterator()
                for (index in result.indices) {
                    result[index] = literalFor(iterator.next().literals) ?: return null
                }
            }
            return result
        }

        private fun literalFor(terms: OpbTerms, index: Int): Int? {
            cancellation.charge(1L)
            if (cancellation()) return null
            val literal = terms.literal(index)
            return layout?.literal(literal) ?: literal
        }

        private fun literalFor(literals: IntArray): Int? {
            if (cancellation.stoppedAfter(literals.size.toLong().coerceAtLeast(1L))) return null
            val mapped = layout?.literals(literals) ?: literals
            if (mapped.size == 1) return mapped[0]
            val key = mapped.asList()
            return productCache.getOrPut(key) {
                val indicator = builder.tseitinAnd(key, Lit.make(newIndicator(), true))
                boolFolds += BoolFoldDefinition.takeLiterals(
                    Lit.variable(indicator),
                    mapped.copyOf(),
                    isAnd = true,
                )
                indicator
            }
        }
    }

    private fun hardUnitClauseOrNull(weights: LongArray, literals: IntArray, op: PbOp, bound: Long): Clause? =
        hardUnitClauseOrNull(literals, op, bound) { weights[it] == 1L }

    private fun hardUnitClauseOrNull(weights: Array<BigInt>, literals: IntArray, op: PbOp, bound: BigInt): Clause? =
        if (bound.fitsLong()) hardUnitClauseOrNull(literals, op, bound.toLongExact()) { weights[it] == BIG_ONE }
        else null

    private inline fun hardUnitClauseOrNull(
        literals: IntArray,
        op: PbOp,
        bound: Long,
        isUnit: (Int) -> Boolean,
    ): Clause? {
        val n = literals.size
        if (n == 0) return null
        val positiveClause = when (op) {
            PbOp.GE -> if (bound == 1L) true else return null
            PbOp.LE -> if (bound == n.toLong() - 1L) false else return null
            PbOp.EQ -> when {
                n != 1 -> return null
                bound == 1L -> true
                bound == 0L -> false
                else -> return null
            }
        }
        for (i in 0 until n) if (!isUnit(i)) return null
        return if (positiveClause) Clause(literals) else Clause(IntArray(n) { Lit.negate(literals[it]) })
    }

    // A loader owns a bounded cache of immutable numeric rows. Literal arrays stay with their factors.
    private class HardRowConstants {
        private val recent = arrayOfNulls<IntegerConstants>(OPB_ROW_CACHE_SIZE)

        fun retain(weights: LongArray, bound: Long): IntegerConstants {
            if (weights.size > OPB_ROW_CACHE_WIDTH) return IntegerConstants(constsOf(weights), bound)
            val hash = 31 * weights.contentHashCode() + bound.hashCode()
            val slot = (hash xor (hash ushr 16)) and (recent.size - 1)
            val cached = recent[slot]
            if (cached != null && cached.bound == bound && cached.coefficients.size == weights.size &&
                weights.indices.all { weights[it] == cached.coeff(it) }
            ) return cached
            return IntegerConstants(constsOf(weights), bound).also { recent[slot] = it }
        }
    }
}

private fun OpbDocument.sourceCost(sample: Sample): BigFraction {
    fun evaluate(terms: List<OpbTerm>): BigInt {
        var sum = BIG_ZERO
        for (term in terms) {
            if (term.literals.all { Lit.evaluate(it, sample.boolValue(Lit.variable(it))) }) sum += term.coefficient
        }
        return sum
    }

    var cost = BIG_ZERO
    for (statement in statements) {
        when (statement) {
            is OpbStatement.Objective -> cost += evaluate(statement.terms)
            is OpbStatement.Constraint -> {
                val penalty = statement.softCost ?: continue
                val relation = statement.relation
                val order = evaluate(relation.terms).compareTo(relation.bound)
                if (!relation.op.toLinearOp().holds(order)) cost += bigIntOf(penalty)
            }
            is OpbStatement.SoftHeader -> Unit
        }
    }
    return BigFraction.ofInteger(cost)
}
