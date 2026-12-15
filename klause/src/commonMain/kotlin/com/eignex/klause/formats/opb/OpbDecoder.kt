package com.eignex.klause.formats.opb

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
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
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.plus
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
    ): OpbProblem = decode(document.numDeclaredVars, document.statements.iterator(), settings, semantics)

    fun decode(
        numDeclaredVars: Int,
        statements: Iterator<OpbStatement>,
        settings: ProblemSettings,
        semantics: EffectiveSourceSemantics,
    ): OpbProblem {
        val builder = Builder(numDeclaredVars, settings, semantics)
        val objectiveWeights = HashMap<Int, BigInt>()
        var objectiveConstant = BIG_ZERO
        var hasObjective = false
        var softTop: Long? = null
        val softCosts = LongArrayList()
        val softViolations = IntArrayList()

        for (statement in statements) {
            when (statement) {
                is OpbStatement.Objective -> {
                    hasObjective = true
                    builder.forEachTerm(statement.terms) { coefficient, literal ->
                        addObjectiveTerm(objectiveWeights, coefficient, literal) { objectiveConstant += it }
                    }
                }

                is OpbStatement.SoftHeader -> softTop = statement.top

                is OpbStatement.Constraint -> {
                    val relation = lowerRelation(builder, statement.relation)
                    if (statement.softCost == null) {
                        builder.factors += PseudoBoolean(
                            relation.weights, relation.literals, relation.op, relation.bound)
                    } else {
                        val sat = builder.newBool()
                        builder.factors += ReifiedPseudoBoolean(
                            sat,
                            relation.weights,
                            relation.literals,
                            relation.op,
                            relation.bound,
                        )
                        hasObjective = true
                        addObjectiveTerm(
                            objectiveWeights,
                            bigIntOf(statement.softCost),
                            Lit.make(sat, positive = false),
                        ) {
                            objectiveConstant += it
                        }
                        softCosts.add(statement.softCost)
                        softViolations.add(Lit.make(sat, positive = false))
                    }
                }
            }
        }

        softTop?.let { top ->
            if (softViolations.size > 0) {
                if (top == Long.MIN_VALUE) throw OpbLoweringException("OPB soft top is too small: $top")
                builder.factors += PseudoBoolean(
                    softCosts.toLongArray(),
                    softViolations.toIntArray(),
                    PbOp.LE,
                    top - 1,
                )
            }
        }

        val objective = if (hasObjective) {
            LinearObjectiveSpec(
                boolWeights = LongArray(
                    builder.numBoolVars,
                ).also { weights ->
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

    private fun lowerRelation(builder: Builder, relation: OpbRelation): Relation {
        val terms = relation.terms
        val literals = IntArray(terms.size)
        val weights = if (terms is OpbTerms) {
            Array(terms.size) { index ->
                literals[index] = builder.literalFor(terms, index)
                terms.coefficient(index)
            }
        } else {
            val iterator = terms.iterator()
            Array(terms.size) { index ->
                val term = iterator.next()
                literals[index] = builder.literalFor(term.literals)
                term.coefficient
            }
        }
        return Relation(weights, literals, relation.op, relation.bound)
    }

    private inline fun Builder.forEachTerm(terms: List<OpbTerm>, visit: (BigInt, Int) -> Unit) {
        if (terms is OpbTerms) {
            for (index in terms.indices) visit(terms.coefficient(index), literalFor(terms, index))
        } else {
            for (term in terms) visit(term.coefficient, literalFor(term.literals))
        }
    }

    private class Relation(val weights: Array<BigInt>, val literals: IntArray, val op: PbOp, val bound: BigInt)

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
            for (id in 0 until numDeclaredVars) {
                problemBuilder.bindBoolName("x${id + 1}", id)
            }
        }

        override fun newBool(): Int = problemBuilder.newBool()

        fun literalFor(terms: OpbTerms, index: Int): Int =
            terms.product(index)?.let { literalFor(it) } ?: terms.literal(index)

        fun literalFor(literals: IntArray): Int {
            if (literals.size == 1) return literals[0]
            val key = literals.sorted()
            return productCache.getOrPut(key) {
                val indicator = tseitinAnd(key)
                boolFolds += BoolFoldDefinition(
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
