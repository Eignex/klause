package com.eignex.klause.theory.smt

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.lowering.IntBitSlice
import com.eignex.klause.lowering.forEachBit
import com.eignex.klause.theory.euf.CongruenceModel
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.IdentityKey
import com.eignex.klause.util.IdentityPair
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

/** Ground sort supported natively by [SmtTermSession]. */
sealed interface SmtTermSort {
    /** Boolean sort. */
    data object Bool : SmtTermSort

    /** Exact mathematical integers. */
    data object Int : SmtTermSort

    /** Exact mathematical reals. */
    data object Real : SmtTermSort

    /** Fixed-width bitvector sort of positive [width] bits. */
    data class BitVector(
        /** Bit width (must be positive). */
        val width: kotlin.Int,
    ) : SmtTermSort {
        init {
            require(width > 0) { "bitvector width must be positive, got $width" }
        }
    }

    /** Ground uninterpreted sort (with optional ground sort arguments). */
    data class Uninterpreted(
        /** Canonical sort constructor name. */
        val name: String,
        /** Ground sort arguments. */
        val arguments: List<SmtTermSort> = emptyList(),
    ) : SmtTermSort

    /** Extensional array sort mapping [index] to [element]. */
    data class Array(
        /** Index sort. */
        val index: SmtTermSort,
        /** Element sort. */
        val element: SmtTermSort,
    ) : SmtTermSort

    /** Ground algebraic datatype sort registered on an [SmtTermSession]. */
    data class Datatype(
        /** Canonical sort constructor name. */
        val name: String,
        /** Ground sort arguments. */
        val arguments: List<SmtTermSort> = emptyList(),
    ) : SmtTermSort
}

/** Field (selector) specification in an algebraic datatype constructor. */
data class SmtDatatypeField(
    /** Selector symbol name. */
    val name: String,
    /** Ground field sort. */
    val sort: SmtTermSort,
)

/** Constructor specification in an algebraic datatype declaration. */
data class SmtDatatypeConstructor(
    /** Constructor symbol name. */
    val name: String,
    /** Constructor fields in declaration order. */
    val fields: List<SmtDatatypeField> = emptyList(),
)

/** Ground algebraic datatype declaration for [SmtTermSession.declareDatatypes]. */
data class SmtDatatypeDeclaration(
    /** Declared ground datatype sort. */
    val sort: SmtTermSort.Datatype,
    /** Non-empty constructor list in declaration order. */
    val constructors: List<SmtDatatypeConstructor>,
)

/** Recorded `selector(argument) = result` relation for model reconstruction. */
data class SmtDatatypeSelectorEntry(
    /** Result term of the selector application. */
    val result: SmtTerm,
    /** Declared datatype sort of [argument]. */
    val datatypeSort: SmtTermSort.Datatype,
    /** Zero-based constructor index owning the selector. */
    val constructorIndex: Int,
    /** Zero-based field index within the constructor. */
    val fieldIndex: Int,
    /** Selector symbol name. */
    val selectorName: String,
    /** Datatype argument term. */
    val argument: SmtTerm,
)

/** Reconstructed ground value for any [SmtTerm] in an [SmtTermModel]. */
sealed interface SmtTermValue {
    /** Boolean value. */
    data class Bool(
        /** Assigned Boolean value. */
        val value: Boolean,
    ) : SmtTermValue

    /** Exact integer value. */
    data class Int(
        /** Assigned exact integer value. */
        val value: BigInt,
    ) : SmtTermValue

    /** Exact rational real value. */
    data class Real(
        /** Assigned exact rational value. */
        val value: BigFraction,
    ) : SmtTermValue

    /** Fixed-width bitvector value in most-significant-bit-first binary form. */
    data class BitVector(
        /** Binary digits `'0'`/`'1'` in most-significant-bit order. */
        val bits: String,
    ) : SmtTermValue {
        init {
            require(bits.isNotEmpty() && bits.all { it == '0' || it == '1' }) {
                "bitvector value must be a non-empty binary string"
            }
        }

        /** Bit width of this value. */
        val width: kotlin.Int get() = bits.length
    }

    /** Uninterpreted sort equivalence-class representative. */
    data class Uninterpreted(
        /** Uninterpreted sort. */
        val sort: SmtTermSort.Uninterpreted,
        /** Canonical congruence equivalence-class representative. */
        val representative: kotlin.Int,
    ) : SmtTermValue

    /** Extensional array equivalence-class representative. */
    data class Array(
        /** Array sort. */
        val sort: SmtTermSort.Array,
        /** Canonical congruence equivalence-class representative. */
        val representative: kotlin.Int,
    ) : SmtTermValue

    /** Ground algebraic datatype constructor application. */
    data class Datatype(
        /** Ground datatype sort. */
        val sort: SmtTermSort.Datatype,
        /** Constructor symbol name. */
        val constructor: String,
        /** Reconstructed field values in constructor declaration order. */
        val arguments: List<SmtTermValue>,
    ) : SmtTermValue {
        override fun equals(other: Any?): Boolean {
            if (this === other) return true
            if (other !is Datatype) return false
            if (sort != other.sort || constructor != other.constructor ||
                arguments.size != other.arguments.size) return false
            if (arguments.isEmpty()) return true
            val left = ArrayDeque<SmtTermValue>()
            val right = ArrayDeque<SmtTermValue>()
            val seen = HashSet<IdentityPair>()
            seen.add(IdentityPair(this, other))
            for (i in arguments.lastIndex downTo 0) {
                left.addLast(arguments[i])
                right.addLast(other.arguments[i])
            }
            while (left.isNotEmpty()) {
                val a = left.removeLast()
                val b = right.removeLast()
                if (a === b) continue
                if (a is Datatype && b is Datatype) {
                    if (!seen.add(IdentityPair(a, b))) continue
                    if (a.sort != b.sort || a.constructor != b.constructor ||
                        a.arguments.size != b.arguments.size) return false
                    for (i in a.arguments.lastIndex downTo 0) {
                        left.addLast(a.arguments[i])
                        right.addLast(b.arguments[i])
                    }
                } else if (a != b) {
                    return false
                }
            }
            return true
        }

        override fun hashCode(): kotlin.Int {
            if (arguments.isEmpty()) return 31 * (31 * sort.hashCode() + constructor.hashCode())
            val hashes = HashMap<IdentityKey, kotlin.Int>()
            val stack = ArrayList<Datatype>()
            val indices = ArrayList<kotlin.Int>()
            stack.add(this)
            indices.add(0)
            while (stack.isNotEmpty()) {
                val top = stack.lastIndex
                val node = stack[top]
                val nodeKey = IdentityKey(node)
                if (nodeKey in hashes) {
                    stack.removeAt(top)
                    indices.removeAt(top)
                    continue
                }
                val idx = indices[top]
                if (idx < node.arguments.size) {
                    indices[top] = idx + 1
                    val child = node.arguments[idx]
                    if (child is Datatype && child.arguments.isNotEmpty() && IdentityKey(child) !in hashes) {
                        stack.add(child)
                        indices.add(0)
                    }
                } else {
                    stack.removeAt(top)
                    indices.removeAt(top)
                    var result = 31 * node.sort.hashCode() + node.constructor.hashCode()
                    for (arg in node.arguments) {
                        val argHash = if (arg is Datatype && arg.arguments.isNotEmpty()) {
                            hashes.getValue(IdentityKey(arg))
                        } else {
                            arg.hashCode()
                        }
                        result = 31 * result + argHash
                    }
                    hashes[nodeKey] = 31 * result + node.arguments.size
                }
            }
            return hashes.getValue(IdentityKey(this))
        }
    }
}

/** Interned typed term handle owned by one [SmtTermSession]. */
class SmtTerm internal constructor(
    /** Internal term identifier within its owning session. */
    val id: Int,
    /** Ground sort of this term. */
    val sort: SmtTermSort,
) {
    override fun equals(other: Any?): Boolean = other is SmtTerm && id == other.id && sort == other.sort
    override fun hashCode(): Int = 31 * id + sort.hashCode()
    override fun toString(): String = "SmtTerm(id=$id, sort=$sort)"
}

/** Declared uninterpreted function symbol handle owned by one [SmtTermSession]. */
class SmtFunctionSymbol internal constructor(
    /** Internal function symbol identifier within its owning session. */
    val id: Int,
    /** Symbol name. */
    val name: String,
    /** Parameter sorts in declaration order. */
    val parameterSorts: List<SmtTermSort>,
    /** Result sort. */
    val resultSort: SmtTermSort,
) {
    override fun equals(other: Any?): Boolean = other is SmtFunctionSymbol && id == other.id && name == other.name
    override fun hashCode(): Int = 31 * id + name.hashCode()
    override fun toString(): String = "SmtFunctionSymbol(id=$id, name=$name)"
}

// An application of an uninterpreted function and the term that stands for its value.
internal class SmtApplication(val symbol: SmtFunctionSymbol, val arguments: List<SmtTerm>, val result: SmtTerm)

/** Recorded `store(base, index, value) = result` relation for model reconstruction. */
data class SmtArrayStoreEntry(
    /** Result array term of the `store` expression. */
    val result: SmtTerm,
    /** Base array term before the update. */
    val base: SmtTerm,
    /** Updated index term. */
    val index: SmtTerm,
    /** Stored element term. */
    val value: SmtTerm,
)

/** Recorded `select(array, index) = result` relation for model reconstruction. */
data class SmtArraySelectEntry(
    /** Result element term of the `select` expression. */
    val result: SmtTerm,
    /** Array term being read. */
    val array: SmtTerm,
    /** Index term being read. */
    val index: SmtTerm,
)

/** Immutable interpretation captured at a satisfying leaf of [SmtTermSession.checkSat]. */
class SmtTermModel internal constructor(
    private val boolValues: BooleanArray,
    private val termBoolLiteral: IntArray,
    private val termCcNode: IntArray,
    private val termInteger: (Int) -> BigFraction?,
    private val termReal: (Int) -> SmtModelReal?,
    private val congruence: CongruenceModel,
    private val functionApps: Map<Int, List<Pair<List<SmtTerm>, SmtTerm>>>,
    /** All `select` terms recorded in the session up to this check. */
    val arraySelects: List<SmtArraySelectEntry>,
    /** All `store` terms recorded in the session up to this check. */
    val arrayStores: List<SmtArrayStoreEntry>,
    /** All datatype selector terms recorded in the session up to this check. */
    val datatypeSelectors: List<SmtDatatypeSelectorEntry> = emptyList(),
    private val datatypeRepValues: Map<Int, SmtTermValue.Datatype> = emptyMap(),
    private val termBitLiterals: Array<IntBitSlice?> = emptyArray(),
    private val arrayCanonicalReps: IntArray = IntArray(0),
    private val arrayDefaults: Map<Int, SmtTerm> = emptyMap(),
    // What the datatype terms of a recording session are, by representative.
    internal val datatypeClasses: Map<Int, SmtDatatypeValue> = emptyMap(),
) {
    /** Boolean truth value assigned to a `Bool`-sorted [term]. */
    fun boolValue(term: SmtTerm): Boolean {
        require(term.sort == SmtTermSort.Bool) { "expected Bool term, got ${term.sort}" }
        val lit = termBoolLiteral[term.id]
        require(lit >= 0) { "term ${term.id} has no Boolean literal" }
        return boolValues.truth(lit)
    }

    /** Exact integer value assigned to an `Int`-sorted [term]. */
    fun intValue(term: SmtTerm): BigInt {
        require(term.sort == SmtTermSort.Int) { "expected Int term, got ${term.sort}" }
        val value = termInteger(term.id) ?: error("no exact integer value for term ${term.id}")
        check(value.isInteger) { "non-integral value $value for Int term ${term.id}" }
        return value.num
    }

    /** Exact rational value assigned to a `Real`-sorted [term]. */
    fun realValue(term: SmtTerm): BigFraction = when (val number = realNumber(term)) {
        is SmtModelReal.Rational -> number.value
        is SmtModelReal.Irrational -> error("the value of term ${term.id} may be irrational")
    }

    // The value of a real [term], which is irrational only in the model of a recorded problem.
    internal fun realNumber(term: SmtTerm): SmtModelReal {
        require(term.sort == SmtTermSort.Real) { "expected Real term, got ${term.sort}" }
        return termReal(term.id) ?: error("no exact real value for term ${term.id}")
    }

    /** Bitstring (MSB-first `'0'`/`'1'`) assigned to a `BitVector`-sorted [term]. */
    fun bitVectorValue(term: SmtTerm): String {
        require(term.sort is SmtTermSort.BitVector) { "expected BitVector term, got ${term.sort}" }
        val bits = termBitLiterals.getOrNull(term.id)
            ?: error("term ${term.id} has no bitvector literals")
        return boolValues.bitString(bits)
    }

    /** Canonical congruence equivalence-class representative for [term], or `-1` when not in EUF. */
    fun representative(term: SmtTerm): Int {
        val ccNode = termCcNode[term.id]
        return if (ccNode >= 0 && ccNode < congruence.termCount) congruence.representative(ccNode) else -1
    }

    // The element that the array of a class holds at every index without a select, or null for the default of its sort.
    internal fun arrayDefault(representative: Int): SmtTerm? = arrayDefaults[representative]

    private fun canonicalArrayRepresentative(term: SmtTerm): Int {
        val rep = representative(term)
        return if (rep in arrayCanonicalReps.indices) arrayCanonicalReps[rep] else rep
    }

    /** True when [a] and [b] evaluate to the same value in this model. */
    fun areEqual(a: SmtTerm, b: SmtTerm): Boolean {
        if (a.sort != b.sort) return false
        return when (a.sort) {
            SmtTermSort.Bool -> boolValue(a) == boolValue(b)
            SmtTermSort.Int -> intValue(a) == intValue(b)
            SmtTermSort.Real -> realNumber(a) == realNumber(b)
            is SmtTermSort.BitVector -> bitVectorValue(a) == bitVectorValue(b)
            is SmtTermSort.Array -> {
                val repA = canonicalArrayRepresentative(a)
                val repB = canonicalArrayRepresentative(b)
                repA >= 0 && repA == repB
            }

            is SmtTermSort.Uninterpreted, is SmtTermSort.Datatype -> {
                val repA = representative(a)
                val repB = representative(b)
                repA >= 0 && repA == repB
            }
        }
    }

    /** Reconstructed ground constructor application assigned to a datatype-sorted [term]. */
    fun datatypeValue(term: SmtTerm): SmtTermValue.Datatype {
        require(term.sort is SmtTermSort.Datatype) { "expected Datatype term, got ${term.sort}" }
        val rep = representative(term)
        return datatypeRepValues[rep]
            ?: error("no reconstructed datatype value for term ${term.id} (rep $rep)")
    }

    /** Reconstructed ground value for [term] of any supported [SmtTermSort]. */
    fun value(term: SmtTerm): SmtTermValue = when (val s = term.sort) {
        SmtTermSort.Bool -> SmtTermValue.Bool(boolValue(term))
        SmtTermSort.Int -> SmtTermValue.Int(intValue(term))
        SmtTermSort.Real -> SmtTermValue.Real(realValue(term))
        is SmtTermSort.BitVector -> SmtTermValue.BitVector(bitVectorValue(term))
        is SmtTermSort.Uninterpreted -> SmtTermValue.Uninterpreted(s, representative(term))
        is SmtTermSort.Array -> SmtTermValue.Array(s, canonicalArrayRepresentative(term))
        is SmtTermSort.Datatype -> datatypeValue(term)
    }

    /** Recorded ground applications `(arguments -> result)` of uninterpreted [symbol]. */
    fun functionApplications(symbol: SmtFunctionSymbol): List<Pair<List<SmtTerm>, SmtTerm>> =
        functionApps[symbol.id].orEmpty()
}

/** Verdict returned by [SmtTermSession.checkSat]. */
sealed interface SmtTermCheckResult {
    /**
     * Active assertions and assumptions are jointly satisfiable.
     *
     * @property model Checked interpretation captured at the satisfying leaf.
     */
    data class Satisfiable(val model: SmtTermModel) : SmtTermCheckResult

    /**
     * Active assertions and assumptions are unsatisfiable.
     *
     * @property unsatCore Named assertion labels participating in the refutation.
     * @property unsatAssumptionIndices Zero-based indices into the `assumptions` list participating in the refutation.
     */
    data class Unsatisfiable(
        val unsatCore: List<String>,
        val unsatAssumptionIndices: List<Int>,
    ) : SmtTermCheckResult

    /**
     * Satisfiability could not be decided within the active execution controls.
     *
     * @property reason Human-readable explanation of why search stopped.
     */
    data class Unknown(val reason: String) : SmtTermCheckResult
}

/** Per-query execution controls passed from a caller or CLI into incremental SMT checking. */
data class SmtIncrementalQueryControls(
    /** Per-query cancellation and work-accounting control. */
    val cancellation: ExecutionControl = ExecutionControl.Never,
    /** Shared or per-query decision node budget, or `null` when unlimited. */
    val nodeBudget: NodeBudget? = null,
    /** Per-query decision limit (`Long.MAX_VALUE` when unlimited). */
    val maxDecisions: Long = Long.MAX_VALUE,
    /** Deterministic per-query work limit (`0L` when unlimited). */
    val workLimit: Long = 0L,
)

// The truth of a literal under the values by variable. A variable beyond them is false.
internal fun BooleanArray.truth(literal: Int): Boolean {
    val variable = literal ushr 1
    return (variable < size && this[variable]) == ((literal and 1) == 0)
}

// Most significant bit first, from literals with the least significant one first.
internal fun BooleanArray.bitString(bits: IntArray): String =
    CharArray(bits.size) { if (truth(bits[bits.lastIndex - it])) '1' else '0' }.concatToString()

internal fun BooleanArray.bitString(bits: IntBitSlice): String {
    val chars = CharArray(bits.size)
    var index = bits.size
    bits.forEachBit { literal -> chars[--index] = if (truth(literal)) '1' else '0' }
    return chars.concatToString()
}
