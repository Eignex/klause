package com.eignex.klause.factor.global

import com.eignex.klause.factor.OptPresence
import com.eignex.klause.factor.OptionalFactor
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.FactorReduction.Rewrite
import com.eignex.klause.ir.FactorReduction.Unchanged
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

/**
 * Pairwise distinctness over bare integer variables (optionally with per-position [presents],
 * [exceptSet], and [boundsConsistent] filtering) or exact rational affine [operands] over integer,
 * Boolean, and real coordinates with an optional whole-relation reifying Boolean [activator].
 */
class AllDifferent private constructor(
    /** Integer variable ids required to be pairwise distinct (empty for affine forms). */
    val vars: IntArray,
    /** Per-position presence literals, or empty when every position is present. */
    override val presents: IntArray,
    /** Values any number of variables may share (`alldifferent_except`); empty for plain all-different. */
    val exceptSet: LongArray,
    /** Request bounds consistency (a Hall-interval filter) instead of matching-based GAC. */
    val boundsConsistent: Boolean,
    private val capturedOperands: List<Operand>?,
    /** Boolean coordinate equivalent to the affine relation, or [LinearRow.ALWAYS] for an assertion. */
    val activator: Int,
) : Factor,
    OptionalFactor {

    /** Immutable exact affine operand over tagged integer, Boolean, and real coordinates. */
    class Operand(
        references: IntArray,
        coefficients: List<BigFraction>,
        constant: BigFraction = BigFraction.ZERO,
    ) {
        private val terms: Map<Int, BigFraction>

        /** Exact additive constant after Boolean literal normalization. */
        val constant: BigFraction

        init {
            require(references.size == coefficients.size)
            val captured = HashMap<Int, BigFraction>()
            var offset = constant
            for (index in references.indices) {
                val reference = references[index]
                require(reference >= 0 && (Term.isInt(reference) || Term.isReal(reference) || Term.isBool(reference)))
                val coefficient = coefficients[index]
                val complemented = Term.isBool(reference) && !Lit.isPositive(Term.lit(reference))
                val normalized = if (complemented) Term.ofLit(Lit.make(Lit.variable(Term.lit(reference)), true))
                else reference
                if (complemented) offset += coefficient
                captured[normalized] = (captured[normalized] ?: BigFraction.ZERO) +
                    if (complemented) coefficient.negated() else coefficient
            }
            terms = captured.entries.filter { !it.value.isZero }.sortedBy { it.key }.associate { it.key to it.value }
            this.constant = offset
        }

        /** Number of retained nonzero terms. */
        val size: Int get() = terms.size

        /** Tagged coordinates in canonical order, independent of caller buffers. */
        val references: IntArray get() = terms.keys.toIntArray()

        /** Coefficients corresponding to [references], independent of caller buffers. */
        val coefficients: List<BigFraction> get() = terms.values.toList()

        internal fun value(
            integer: (Int) -> BigInt,
            boolean: (Int) -> Boolean,
            real: (Int) -> BigFraction,
        ): BigFraction {
            var result = constant
            for ((reference, coefficient) in terms) {
                val coordinate = when {
                    Term.isInt(reference) -> BigFraction.of(integer(Term.intVar(reference)), BIG_ONE)
                    Term.isReal(reference) -> real(Term.realVar(reference))
                    else -> if (boolean(Lit.variable(Term.lit(reference)))) BigFraction.ONE else BigFraction.ZERO
                }
                result += coefficient * coordinate
            }
            return result
        }

        internal fun remap(mapping: VarRemap): Operand = Operand(
            terms.keys.map { reference ->
                val target = Term.remap(reference, mapping)
                require(target >= 0) { "removed distinct operand coordinate" }
                target
            }.toIntArray(),
            coefficients,
            constant,
        )
    }

    /** Integer pairwise distinctness, optionally with per-position [presents] and [exceptSet]. */
    constructor(
        vars: IntArray,
        presents: IntArray = emptyIntArray(),
        exceptSet: LongArray = emptyLongArray(),
        boundsConsistent: Boolean = false,
    ) : this(vars, presents, exceptSet, boundsConsistent, null, LinearRow.ALWAYS)

    /** Retain a distinctness relation from a caller supplying a finite value-window hint. */
    constructor(
        vars: IntArray,
        @Suppress("UNUSED_PARAMETER") domainMin: Long,
        domainSize: Int,
        presents: IntArray = emptyIntArray(),
        exceptSet: LongArray = emptyLongArray(),
        boundsConsistent: Boolean = false,
    ) : this(vars, presents, exceptSet, boundsConsistent) {
        require(domainSize >= 1) { "AllDifferent domainSize must be >= 1, got $domainSize" }
    }

    /** Pairwise distinct exact affine values, optionally reified by one Boolean coordinate [activator]. */
    constructor(operands: List<Operand>, activator: Int = LinearRow.ALWAYS) : this(
        emptyIntArray(), emptyIntArray(), emptyLongArray(), false, operands.toList(), activator,
    )

    init {
        if (capturedOperands != null) {
            require(activator >= LinearRow.ALWAYS)
        } else {
            require(vars.size >= 2) { "AllDifferent needs at least two variables" }
            require(presents.isEmpty() || presents.size == vars.size) {
                "AllDifferent: presents must be empty or match vars arity"
            }
        }
    }

    /** Whether this relation holds general exact affine [operands] rather than bare integer [vars]. */
    val isAffine: Boolean get() = capturedOperands != null

    /** Immutable source operands in their original order (empty for bare integer forms). */
    val operands: List<Operand> get() = capturedOperands?.toList().orEmpty()

    private val exceptSorted: LongArray =
        if (exceptSet.isEmpty()) emptyLongArray() else exceptSet.distinct().sorted().toLongArray()

    internal fun collisions(
        integer: (Int) -> BigInt,
        boolean: (Int) -> Boolean,
        real: (Int) -> BigFraction,
    ): Int {
        val values = HashSet<BigFraction>()
        var collisions = 0
        for (operand in checkNotNull(capturedOperands)) {
            if (!values.add(operand.value(integer, boolean, real))) collisions++
        }
        return collisions
    }

    internal fun isSatisfied(
        integer: (Int) -> BigInt,
        boolean: (Int) -> Boolean,
        real: (Int) -> BigFraction,
    ): Boolean = (collisions(integer, boolean, real) == 0) ==
        (activator == LinearRow.ALWAYS || boolean(activator))

    override fun structuralKey(): StructuralKey = key()

    override fun remapStructuralHash(mapping: VarRemap): Int = if (capturedOperands != null) {
        key(mapping).hashCode()
    } else {
        remap(mapping).structuralKey().hashCode()
    }

    private fun key(mapping: VarRemap? = null): StructuralKey = StructuralKey.of(FactorKind.ALL_DIFFERENT) {
        bool(capturedOperands != null)
        if (capturedOperands == null) {
            pairsByKey(vars) { presents.getOrElse(it) { -1 }.toLong() }
            longs(exceptSorted)
            bool(boundsConsistent)
        } else {
            // Symmetry refinement uses colors, including a negative focal marker, rather than source ids.
            bool(activator != LinearRow.ALWAYS)
            if (activator != LinearRow.ALWAYS) int(mapping?.bool(activator) ?: activator)
            int(capturedOperands.size)
            for (operand in capturedOperands) {
                val terms = HashMap<Pair<Int, Int>, BigFraction>()
                for ((reference, coefficient) in operand.references.zip(operand.coefficients)) {
                    val coordinate = when {
                        Term.isInt(reference) -> 0 to (mapping?.int(Term.intVar(reference)) ?: Term.intVar(reference))
                        Term.isBool(reference) -> {
                            val id = Lit.variable(Term.lit(reference))
                            1 to (mapping?.bool(id) ?: id)
                        }
                        else -> 2 to (mapping?.real(Term.realVar(reference)) ?: Term.realVar(reference))
                    }
                    terms[coordinate] = (terms[coordinate] ?: BigFraction.ZERO) + coefficient
                }
                val kept = terms.filterValues { !it.isZero }.entries.sortedWith(
                    compareBy({ it.key.first }, { it.key.second }),
                )
                int(kept.size)
                for ((coordinate, coefficient) in kept) {
                    int(coordinate.first)
                    int(coordinate.second)
                    ints(coefficient.num.toString().map { it.code }.toIntArray())
                    ints(coefficient.den.toString().map { it.code }.toIntArray())
                }
                ints(operand.constant.num.toString().map { it.code }.toIntArray())
                ints(operand.constant.den.toString().map { it.code }.toIntArray())
            }
        }
    }

    override fun isValueAnonymous(): Boolean = !isAffine && exceptSet.isEmpty()

    override fun remapValues(valueMap: (Long) -> Long): Factor? = when {
        isAffine -> null
        exceptSet.isEmpty() -> this
        else -> AllDifferent(vars, presents, LongArray(exceptSet.size) { valueMap(exceptSet[it]) }, boundsConsistent)
    }

    override fun remap(mapping: VarRemap): AllDifferent = if (capturedOperands != null) {
        AllDifferent(
            capturedOperands.map { it.remap(mapping) },
            if (activator == LinearRow.ALWAYS) activator else mapping.bool(activator).also {
                require(it >= 0) { "removed distinct activator" }
            },
        )
    } else {
        AllDifferent(mapping.ints(vars), mapping.lits(presents), exceptSet, boundsConsistent)
    }

    override fun structuralReduce(domains: Array<IntDomain>): FactorReduction {
        if (isAffine || presents.isNotEmpty() || exceptSet.isNotEmpty()) return Unchanged
        if (vars.size == 2) {
            return Rewrite(listOf(Linear(intArrayOf(1, -1), intArrayOf(vars[0], vars[1]), LinearOp.NE, 0)))
        }
        return splitIntoValueDisjointComponents(domains)
    }

    private fun splitIntoValueDisjointComponents(domains: Array<IntDomain>): FactorReduction {
        val order = vars.indices.sortedBy { domains[vars[it]].min }
        val components = ArrayList<List<Int>>()
        var start = 0
        var runningMax: Long = domains[vars[order[0]]].max
        for (k in 1 until order.size) {
            val d = domains[vars[order[k]]]
            if (d.min <= runningMax) {
                if (d.max > runningMax) runningMax = d.max
            } else {
                components.add(order.subList(start, k).map { vars[it] })
                start = k
                runningMax = d.max
            }
        }
        components.add(order.subList(start, order.size).map { vars[it] })
        if (components.size == 1) return Unchanged
        val replacement = ArrayList<Factor>(components.size)
        for (group in components) {
            if (group.size < 2) continue
            replacement.add(AllDifferent(group.toIntArray(), boundsConsistent = boundsConsistent))
        }
        return Rewrite(replacement)
    }

    override val variables: VarList = if (capturedOperands != null) {
        val references = capturedOperands.flatMap { it.references.toList() }.distinct()
        MixedVars(
            boundInts = references.filter(Term::isInt).map(Term::intVar).distinct().toIntArray(),
            boolVars = (references.filter(Term::isBool).map { Lit.variable(Term.lit(it)) } +
                if (activator == LinearRow.ALWAYS) emptyList() else listOf(activator)).distinct().toIntArray(),
            reals = references.filter(Term::isReal).map(Term::realVar).distinct().toIntArray(),
        )
    } else {
        MixedVars(spanInts = vars, boolVars = OptPresence.presenceVarIds(presents))
    }
}
