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

internal sealed interface AllDifferentStorage {
    class Variables(
        val vars: IntArray,
        val presents: IntArray,
        val exceptSet: LongArray,
        val boundsConsistent: Boolean,
    ) : AllDifferentStorage {
        init {
            require(vars.size >= 2) { "AllDifferent needs at least two variables" }
            require(presents.isEmpty() || presents.size == vars.size) {
                "AllDifferent: presents must be empty or match vars arity"
            }
        }

        val exceptSorted: LongArray =
            if (exceptSet.isEmpty()) emptyLongArray() else exceptSet.distinct().sorted().toLongArray()
    }

    class Affine(val operands: List<AllDifferent.Operand>, val activator: Int) : AllDifferentStorage {
        init {
            require(activator >= LinearRow.ALWAYS)
        }
    }
}

/**
 * Pairwise distinctness over bare integer variables (optionally with per-position [presents],
 * [exceptSet], and [boundsConsistent] filtering) or exact rational affine [operands] over integer,
 * Boolean, and real coordinates with an optional whole-relation reifying Boolean [activator].
 */
class AllDifferent private constructor(
    internal val storage: AllDifferentStorage,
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
                when {
                    Term.isInt(reference) -> {
                        val mapped = mapping.int(Term.intVar(reference))
                        require(mapped >= 0) { "removed distinct operand coordinate" }
                        Term.ofIntVar(mapped)
                    }

                    Term.isReal(reference) -> {
                        val mapped = mapping.real(Term.realVar(reference))
                        require(mapped >= 0) { "removed distinct operand coordinate" }
                        Term.ofRealVar(mapped)
                    }

                    else -> {
                        val literal = Term.lit(reference)
                        val mapped = mapping.bool(Lit.variable(literal))
                        require(mapped >= 0) { "removed distinct operand coordinate" }
                        Term.ofLit(Lit.make(mapped, Lit.isPositive(literal)))
                    }
                }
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
    ) : this(AllDifferentStorage.Variables(vars, presents, exceptSet, boundsConsistent))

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
    constructor(operands: List<Operand>, activator: Int = LinearRow.ALWAYS) :
        this(AllDifferentStorage.Affine(operands.toList(), activator))

    /** Integer variable ids required to be pairwise distinct (empty for affine forms). */
    val vars: IntArray get() = (storage as? AllDifferentStorage.Variables)?.vars ?: emptyIntArray()

    /** Per-position presence literals, or empty when every position is present. */
    override val presents: IntArray get() = (storage as? AllDifferentStorage.Variables)?.presents ?: emptyIntArray()

    /** Values any number of variables may share (`alldifferent_except`); empty for plain all-different. */
    val exceptSet: LongArray get() = (storage as? AllDifferentStorage.Variables)?.exceptSet ?: emptyLongArray()

    /** Request bounds consistency (a Hall-interval filter) instead of matching-based GAC. */
    val boundsConsistent: Boolean get() = (storage as? AllDifferentStorage.Variables)?.boundsConsistent ?: false

    /** Boolean coordinate equivalent to the affine relation, or [LinearRow.ALWAYS] for an assertion. */
    val activator: Int get() = (storage as? AllDifferentStorage.Affine)?.activator ?: LinearRow.ALWAYS

    /** Whether this relation holds general exact affine [operands] rather than bare integer [vars]. */
    val isAffine: Boolean get() = storage is AllDifferentStorage.Affine

    /** Immutable source operands in their original order (empty for bare integer forms). */
    val operands: List<Operand> get() = (storage as? AllDifferentStorage.Affine)?.operands?.toList().orEmpty()

    internal fun collisions(
        integer: (Int) -> BigInt,
        boolean: (Int) -> Boolean,
        real: (Int) -> BigFraction,
    ): Int {
        val affine = storage as? AllDifferentStorage.Affine
            ?: error("affine collisions require an affine AllDifferent")
        val values = HashSet<BigFraction>()
        var collisions = 0
        for (operand in affine.operands) {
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

    override fun remapStructuralHash(mapping: VarRemap): Int = when (storage) {
        is AllDifferentStorage.Affine -> key(mapping).hashCode()
        is AllDifferentStorage.Variables -> remap(mapping).structuralKey().hashCode()
    }

    private fun key(mapping: VarRemap? = null): StructuralKey = StructuralKey.of(FactorKind.ALL_DIFFERENT) {
        when (storage) {
            is AllDifferentStorage.Variables -> {
                bool(false)
                pairsByKey(storage.vars) { storage.presents.getOrElse(it) { -1 }.toLong() }
                longs(storage.exceptSorted)
                bool(storage.boundsConsistent)
            }
            is AllDifferentStorage.Affine -> {
                bool(true)
                // Symmetry refinement uses colors, including a negative focal marker, rather than source ids.
                bool(storage.activator != LinearRow.ALWAYS)
                if (storage.activator != LinearRow.ALWAYS) int(mapping?.bool(storage.activator) ?: storage.activator)
                int(storage.operands.size)
                for (operand in storage.operands) {
                    val terms = HashMap<Pair<Int, Int>, BigFraction>()
                    for ((reference, coefficient) in operand.references.zip(operand.coefficients)) {
                        val coordinate = when {
                            Term.isInt(reference) -> 0 to (
                                mapping?.int(Term.intVar(reference)) ?: Term.intVar(reference)
                                )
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
    }

    override fun isValueAnonymous(): Boolean = storage is AllDifferentStorage.Variables && storage.exceptSet.isEmpty()

    override fun remapValues(valueMap: (Long) -> Long): Factor? = when (storage) {
        is AllDifferentStorage.Affine -> null
        is AllDifferentStorage.Variables -> if (storage.exceptSet.isEmpty()) {
            this
        } else {
            AllDifferent(
                storage.vars,
                storage.presents,
                LongArray(storage.exceptSet.size) { valueMap(storage.exceptSet[it]) },
                storage.boundsConsistent,
            )
        }
    }

    override fun remap(mapping: VarRemap): AllDifferent = when (storage) {
        is AllDifferentStorage.Affine -> AllDifferent(
            storage.operands.map { it.remap(mapping) },
            if (storage.activator == LinearRow.ALWAYS) {
                storage.activator
            } else {
                mapping.bool(storage.activator).also { require(it >= 0) { "removed distinct activator" } }
            },
        )
        is AllDifferentStorage.Variables -> AllDifferent(
            mapping.ints(storage.vars),
            mapping.lits(storage.presents),
            storage.exceptSet,
            storage.boundsConsistent,
        )
    }

    override fun structuralReduce(domains: Array<IntDomain>): FactorReduction {
        if (storage !is AllDifferentStorage.Variables) return Unchanged
        if (storage.presents.isNotEmpty() || storage.exceptSet.isNotEmpty()) return Unchanged
        if (storage.vars.size == 2) {
            return Rewrite(
                listOf(Linear(intArrayOf(1, -1), intArrayOf(storage.vars[0], storage.vars[1]), LinearOp.NE, 0)),
            )
        }
        return splitIntoValueDisjointComponents(storage, domains)
    }

    private fun splitIntoValueDisjointComponents(
        v: AllDifferentStorage.Variables,
        domains: Array<IntDomain>,
    ): FactorReduction {
        val order = v.vars.indices.sortedBy { domains[v.vars[it]].min }
        val components = ArrayList<List<Int>>()
        var start = 0
        var runningMax: Long = domains[v.vars[order[0]]].max
        for (k in 1 until order.size) {
            val d = domains[v.vars[order[k]]]
            if (d.min <= runningMax) {
                if (d.max > runningMax) runningMax = d.max
            } else {
                components.add(order.subList(start, k).map { v.vars[it] })
                start = k
                runningMax = d.max
            }
        }
        components.add(order.subList(start, order.size).map { v.vars[it] })
        if (components.size == 1) return Unchanged
        val replacement = ArrayList<Factor>(components.size)
        for (group in components) {
            if (group.size < 2) continue
            replacement.add(AllDifferent(group.toIntArray(), boundsConsistent = v.boundsConsistent))
        }
        return Rewrite(replacement)
    }

    override val variables: VarList = when (storage) {
        is AllDifferentStorage.Affine -> {
            val references = storage.operands.flatMap { it.references.toList() }.distinct()
            MixedVars(
                boundInts = references.filter(Term::isInt).map(Term::intVar).distinct().toIntArray(),
                boolVars = (
                    references.filter(Term::isBool).map { Lit.variable(Term.lit(it)) } +
                        if (storage.activator == LinearRow.ALWAYS) emptyList() else listOf(storage.activator)
                    ).distinct().toIntArray(),
                reals = references.filter(Term::isReal).map(Term::realVar).distinct().toIntArray(),
            )
        }
        is AllDifferentStorage.Variables ->
            MixedVars(spanInts = storage.vars, boolVars = OptPresence.presenceVarIds(storage.presents))
    }
}
