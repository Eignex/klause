package com.eignex.klause.factor.bool

import com.eignex.klause.factor.areStrictlyIncreasing
import com.eignex.klause.factor.sortedLitVars
import com.eignex.klause.ir.BoolVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.UnitConsts
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import kotlin.concurrent.Volatile

/**
 * Disjunction of Boolean [literals].
 *
 * Local search scores it with two watched literals (Moskewicz et al., "Chaff: engineering an
 * efficient SAT solver", DAC 2001, https://doi.org/10.1145/378239.379017).
 *
 * Repeated literals are folded at construction. A variable occurring with both polarities makes the
 * clause tautological.
 */
class Clause(literals: IntArray) :
    Factor,
    LinearRow {

    // Watch selection is a propagation preference. Structural readers only need the canonical literals.
    private val firstWatch = literals.firstOrNull() ?: Lit.NONE
    private val secondWatch = literals.firstOrNull { it != firstWatch } ?: Lit.NONE

    // Factors may outlive a frontend's scratch buffer.
    val literals: IntArray = distinctLiterals(literals.copyOf())

    internal val tautological: Boolean = hasComplementaryLiterals(this.literals)

    init {
        require(literals.isNotEmpty()) { "Clause must have at least one literal" }
    }

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.CLAUSE) { it.boolLits(literals) }

    override fun remapStructuralHash(mapping: VarRemap): Int = hashRemappedKey(FactorKind.CLAUSE, mapping) {
        it.constInts(distinctLiterals(mapping.lits(literals)))
    }

    internal fun propagationLiterals(): IntArray {
        if (literals.size < 2 || (literals[0] == firstWatch && literals[1] == secondWatch)) return literals
        return IntArray(literals.size).also { copyPropagationLiterals(it, 0) }
    }

    internal fun copyPropagationLiterals(destination: IntArray, offset: Int) {
        if (literals.size < 2 || (literals[0] == firstWatch && literals[1] == secondWatch)) {
            literals.copyInto(destination, offset)
            return
        }
        destination[offset] = firstWatch
        destination[offset + 1] = secondWatch
        var next = offset + 2
        for (lit in literals) {
            if (lit != firstWatch && lit != secondWatch) destination[next++] = lit
        }
    }

    override fun remap(mapping: VarRemap): Factor = Clause(mapping.lits(propagationLiterals()))

    override val variables: VarList = BoolVars(literals.sortedLitVars())

    // −1 unknown, 0 contains atom literals, 1 only Boolean variables. A pure-Boolean clause fires at the
    // current decision level, so dispatch can skip its level scan; atom literals may fire below it.
    private var pureBoolMemo: Int = -1

    /** True iff every literal is a plain bool var (variable id `< numBoolVars`), memoised. */
    fun allLiteralsBool(numBoolVars: Int): Boolean {
        val m = pureBoolMemo
        if (m >= 0) return m == 1
        var allBool = true
        for (lit in literals) {
            if (Lit.variable(lit) >= numBoolVars) {
                allBool = false
                break
            }
        }
        pureBoolMemo = if (allBool) 1 else 0
        return allBool
    }

    // The clause *is* its own exact linear row `Σ literals ≥ 1`, read by presolve with no allocation.
    override val relation: LinearOp get() = LinearOp.GE
    override val bound: Long get() = 1L
    override val size: Int get() = literals.size
    override fun ref(k: Int): Int = Term.ofLit(literals[k])
    override fun coeff(k: Int): Long = 1L
    override val isIntegerOnly: Boolean get() = false

    @Volatile
    private var cachedConstants: IntegerConstants? = null

    @Volatile
    private var cachedForm: LinearForm? = null

    override val constants: IntegerConstants
        get() = cachedConstants ?: IntegerConstants(UnitConsts(size), 1L).also { cachedConstants = it }
    override val linearForm: LinearForm
        get() = cachedForm ?: LinearForm.Conjunction(listOf(this)).also { cachedForm = it }

    private companion object {
        fun distinctLiterals(literals: IntArray): IntArray {
            if (literals.areStrictlyIncreasing()) return literals
            literals.sort()
            var size = 1
            for (index in 1 until literals.size) {
                if (literals[index] != literals[size - 1]) literals[size++] = literals[index]
            }
            return if (size == literals.size) literals else literals.copyOf(size)
        }

        fun hasComplementaryLiterals(literals: IntArray): Boolean {
            for (index in 1 until literals.size) {
                if (Lit.negate(literals[index - 1]) == literals[index]) return true
            }
            return false
        }
    }
}
