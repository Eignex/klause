package com.eignex.klause.formats.opb

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.lowering.CnfLowering
import com.eignex.klause.lowering.ProblemBuilder
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.klause.model.PbOp
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

/** An OPB source document lowered to a solver problem. */
data class OpbProblem(
    /** Compiled solver problem. */
    val problem: Problem,
    /** Objective, or null for satisfaction instances. */
    val objective: LinearObjectiveSpec?,
    /** AND-indicator definitions for product terms. */
    val boolFolds: List<BoolFoldDefinition> = emptyList(),
    /** Number of source Boolean variables, excluding auxiliary indicators. */
    val numDeclaredVars: Int = 0,
) : SourceSemanticsOwner {
    /** Effective interpretation captured by the lowered source. */
    override val semantics: EffectiveSourceSemantics get() = problem.semantics
}

/** Raised when a parsed OPB document cannot be represented by the lowering. */
class OpbLoweringException(msg: String) : IllegalArgumentException("OPB: $msg")

internal object OpbDecoder {

    fun decode(
        document: OpbDocument,
        settings: ProblemSettings = KlauseConfig.current.problemSettings(),
        semantics: EffectiveSourceSemantics = opbSemantics.resolve(),
    ): OpbProblem {
        val top = (document.statements.lastOrNull { it is OpbStatement.SoftHeader } as? OpbStatement.SoftHeader)?.top
        val hasNegativeCost = top != null && top > 0L && document.statements.any {
            ((it as? OpbStatement.Constraint)?.softCost ?: 0L) < 0L
        }
        return Lowering(document.numDeclaredVars, settings, semantics, top, !hasNegativeCost).run {
            document.statements.forEach(::accept)
            finish()
        }
    }

    class Lowering(
        private val numDeclaredVars: Int,
        settings: ProblemSettings,
        semantics: EffectiveSourceSemantics,
        private val expectedSoftTop: Long?,
        nonnegativeCosts: Boolean = true,
    ) {
        private val builder = Builder(numDeclaredVars, settings, semantics)
        private val objectiveWeights = HashMap<Int, BigInt>()
        private var objectiveConstant = BIG_ZERO
        private var hasObjective = false
        private var softTop: Long? = null
        private val hardeningTop = expectedSoftTop?.takeIf { nonnegativeCosts && it > 0L }
        private val softCosts = LongArrayList()
        private val softViolations = IntArrayList()

        fun accept(statement: OpbStatement) {
            when (statement) {
                is OpbStatement.Objective -> {
                    hasObjective = true
                    builder.forEachTerm(statement.terms) { coefficient, literal ->
                        addObjectiveTerm(objectiveWeights, coefficient, literal) { objectiveConstant += it }
                    }
                }

                is OpbStatement.SoftHeader -> softTop = statement.top

                is OpbStatement.Constraint -> addConstraint(statement.relation, statement.softCost)
            }
        }

        private fun addConstraint(relation: OpbRelation, softCost: Long?) {
            val terms = relation.terms
            val literals = builder.lowerLiterals(terms)
            if (softCost != null) hasObjective = true
            // A single penalty at or above the top excludes a violation even when every other row holds.
            val hardened = softCost != null && hardeningTop != null && softCost >= hardeningTop
            val sat = if (hardened) null else softCost?.let { builder.newBool() }
            val signedWeights = (terms as? OpbTerms)?.longCoefficients
            builder.factors += if (signedWeights != null && relation.bound.fitsLong()) {
                val bound = relation.bound.toLongExact()
                if (hardened && appendHardClause(literals, signedWeights, relation.op, bound)) return
                if (sat == null) PseudoBoolean(signedWeights, literals, relation.op, bound)
                else ReifiedPseudoBoolean(sat, signedWeights, literals, relation.op, bound)
            } else {
                val weights = if (terms is OpbTerms) {
                    Array(terms.size) { terms.coefficient(it) }
                } else {
                    val iterator = terms.iterator()
                    Array(terms.size) { iterator.next().coefficient }
                }
                if (hardened && relation.bound.fitsLong() && weights.all { it.fitsLong() }) {
                    val narrowWeights = LongArray(weights.size) { weights[it].toLongExact() }
                    if (appendHardClause(literals, narrowWeights, relation.op, relation.bound.toLongExact())) return
                }
                if (sat == null) PseudoBoolean(weights, literals, relation.op, relation.bound)
                else ReifiedPseudoBoolean(sat, weights, literals, relation.op, relation.bound)
            }
            if (sat != null) {
                val cost = checkNotNull(softCost)
                objectiveConstant += bigIntOf(cost)
                softCosts.add(cost)
                softViolations.add(Lit.make(sat, positive = false))
            }
        }

        private fun appendHardClause(literals: IntArray, weights: LongArray, op: PbOp, bound: Long): Boolean {
            if (op == PbOp.EQ) return false
            val flip = op == PbOp.LE
            return try {
                var required = if (flip) subExact(0L, bound) else bound
                for (weight in weights) {
                    required = if (flip) addExact(required, maxOf(0L, weight))
                    else subExact(required, minOf(0L, weight))
                }
                if (required <= 0L) return true
                var count = 0
                var below = 0L
                for (weight in weights) {
                    val magnitude = checkedMagnitude(weight)
                    if (magnitude >= required) count++
                    else {
                        below = addExact(below, magnitude)
                        if (below >= required) return false
                    }
                }
                if (count == 0) return false
                // One retained literal pays the bound. All discarded literals together fall short.
                val clause = if (count == literals.size) literals else IntArray(count)
                var out = 0
                for (index in literals.indices) {
                    val weight = weights[index]
                    if (checkedMagnitude(weight) < required) continue
                    val literal = literals[index]
                    clause[out++] = if ((weight < 0L) != flip) Lit.negate(literal) else literal
                }
                builder.factors += Clause(clause)
                true
            } catch (_: CheckedLongOverflowException) {
                false
            }
        }

        private fun checkedMagnitude(weight: Long): Long = if (weight < 0L) subExact(0L, weight) else weight

        fun finish(): OpbProblem {
            val top = softTop
            if (top != expectedSoftTop) throw OpbFormatException("soft top changed between input passes")
            if (top != null && softViolations.size > 0) {
                if (top == Long.MIN_VALUE) throw OpbLoweringException("OPB soft top is too small: $top")
                builder.factors += PseudoBoolean(softCosts.toLongArray(), softViolations.toIntArray(), PbOp.LE, top - 1)
            }
            val objective = if (hasObjective) {
                LinearObjectiveSpec(
                    boolWeights = LongArray(builder.numBoolVars).also { weights ->
                        for (index in 0 until softViolations.size) {
                            val variable = Lit.variable(softViolations[index])
                            val cost = softCosts[index]
                            val explicit = objectiveWeights.remove(variable)
                            weights[variable] = if (explicit == null && cost != Long.MIN_VALUE) {
                                -cost
                            } else {
                                requireLong((explicit ?: BIG_ZERO) + -bigIntOf(cost), "objective coefficient")
                            }
                        }
                        objectiveWeights.forEach { (v, w) -> weights[v] = requireLong(w, "objective coefficient") }
                    },
                    intCoefficients = emptyLongArray(),
                    constant = requireLong(objectiveConstant, "objective constant"),
                )
            } else {
                null
            }
            return OpbProblem(builder.build(), objective, builder.boolFolds, numDeclaredVars)
        }
    }

    private inline fun Builder.forEachTerm(terms: List<OpbTerm>, visit: (BigInt, Int) -> Unit) {
        if (terms is OpbTerms) {
            for (index in terms.indices) visit(terms.coefficient(index), literalFor(terms, index))
        } else {
            for (term in terms) visit(term.coefficient, literalFor(term.literals))
        }
    }

    private class Builder(
        numDeclaredVars: Int,
        settings: ProblemSettings,
        semantics: EffectiveSourceSemantics,
    ) : CnfLowering {
        private val problemBuilder = ProblemBuilder(settings, semantics)

        override val factors get() = problemBuilder.factors
        override var trueLitCache: Int
            get() = problemBuilder.trueLitCache
            set(value) {
                problemBuilder.trueLitCache = value
            }
        val numBoolVars get() = problemBuilder.numBoolVars
        val boolFolds = ArrayList<BoolFoldDefinition>()
        private val productCache = HashMap<List<Int>, Int>()

        init {
            problemBuilder.reserveBoolVars(numDeclaredVars)
        }

        override fun newBool(): Int = problemBuilder.newBool()

        fun lowerLiterals(terms: List<OpbTerm>): IntArray {
            if (terms is OpbTerms) return IntArray(terms.size) { literalFor(terms, it) }
            val iterator = terms.iterator()
            return IntArray(terms.size) { literalFor(iterator.next().literals) }
        }

        fun literalFor(terms: OpbTerms, index: Int): Int =
            terms.product(index)?.let { literalFor(it) } ?: terms.literal(index)

        fun literalFor(literals: IntArray): Int {
            if (literals.size == 1) return literals[0]
            val key = literals.sorted()
            return productCache.getOrPut(key) {
                val indicator = tseitinAnd(key)
                boolFolds += BoolFoldDefinition.takeLiterals(
                    Lit.variable(indicator),
                    key.toIntArray(),
                    isAnd = true,
                )
                indicator
            }
        }

        fun build() = problemBuilder.build()
    }

    private inline fun addObjectiveTerm(
        weights: MutableMap<Int, BigInt>,
        weight: BigInt,
        literal: Int,
        addConstant: (BigInt) -> Unit,
    ) {
        val variable = Lit.variable(literal)
        val previous = weights[variable] ?: BIG_ZERO
        if (Lit.isPositive(literal)) {
            weights[variable] = previous + weight
        } else {
            weights[variable] = previous + -weight
            addConstant(weight)
        }
    }

    private fun requireLong(value: BigInt, role: String): Long {
        if (!value.fitsLong()) {
            throw OpbLoweringException("OPB $role exceeds the supported 64-bit range: '$value'")
        }
        return value.toLongExact()
    }
}

/** Lower this parsed OPB document to a solver problem. */
fun OpbDocument.toProblem(
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
): OpbProblem = OpbDecoder.decode(this, settings, opbSemantics.resolve(semanticOverrides))
