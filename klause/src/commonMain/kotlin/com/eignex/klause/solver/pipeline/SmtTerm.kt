package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.theory.euf.CongruenceModel
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ZERO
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
    private val intValues: Array<BigInt?>,
    private val realValues: Array<BigFraction?>,
    private val termCcNode: IntArray,
    private val termAffineEvaluator: (Int) -> BigFraction?,
    private val congruence: CongruenceModel,
    private val functionApps: Map<Int, List<Pair<List<SmtTerm>, SmtTerm>>>,
    /** All `select` terms recorded in the session up to this check. */
    val arraySelects: List<SmtArraySelectEntry>,
    /** All `store` terms recorded in the session up to this check. */
    val arrayStores: List<SmtArrayStoreEntry>,
) {
    /** Boolean truth value assigned to a `Bool`-sorted [term]. */
    fun boolValue(term: SmtTerm): Boolean {
        require(term.sort == SmtTermSort.Bool) { "expected Bool term, got ${term.sort}" }
        val lit = termBoolLiteral[term.id]
        require(lit >= 0) { "term ${term.id} has no Boolean literal" }
        val variable = lit ushr 1
        val assigned = if (variable < boolValues.size) boolValues[variable] else false
        return if ((lit and 1) == 0) assigned else !assigned
    }

    /** Exact integer value assigned to an `Int`-sorted [term]. */
    fun intValue(term: SmtTerm): BigInt {
        require(term.sort == SmtTermSort.Int) { "expected Int term, got ${term.sort}" }
        val value = termAffineEvaluator(term.id) ?: error("no exact integer value for term ${term.id}")
        check(value.isInteger) { "non-integral value $value for Int term ${term.id}" }
        return value.num
    }

    /** Exact rational value assigned to a `Real`-sorted [term]. */
    fun realValue(term: SmtTerm): BigFraction {
        require(term.sort == SmtTermSort.Real) { "expected Real term, got ${term.sort}" }
        return termAffineEvaluator(term.id) ?: error("no exact real value for term ${term.id}")
    }

    /** Canonical congruence equivalence-class representative for [term], or `-1` when not in EUF. */
    fun representative(term: SmtTerm): Int {
        val ccNode = termCcNode[term.id]
        return if (ccNode >= 0 && ccNode < congruence.termCount) congruence.representative(ccNode) else -1
    }

    /** True when [a] and [b] evaluate to the same value in this model. */
    fun areEqual(a: SmtTerm, b: SmtTerm): Boolean {
        if (a.sort != b.sort) return false
        return when (a.sort) {
            SmtTermSort.Bool -> boolValue(a) == boolValue(b)
            SmtTermSort.Int -> intValue(a) == intValue(b)
            SmtTermSort.Real -> realValue(a) == realValue(b)
            is SmtTermSort.Uninterpreted, is SmtTermSort.Array -> {
                val repA = representative(a)
                val repB = representative(b)
                repA >= 0 && repA == repB
            }
        }
    }

    /** Recorded ground applications `(arguments -> result)` of uninterpreted [symbol]. */
    fun functionApplications(symbol: SmtFunctionSymbol): List<Pair<List<SmtTerm>, SmtTerm>> =
        functionApps[symbol.id].orEmpty()

    internal fun rawIntVarValue(varId: Int): BigInt = intValues.getOrNull(varId) ?: BIG_ZERO
    internal fun rawRealVarValue(varId: Int): BigFraction = realValues.getOrNull(varId) ?: BigFraction.ZERO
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
