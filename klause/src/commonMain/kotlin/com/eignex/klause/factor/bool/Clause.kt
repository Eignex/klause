package com.eignex.klause.factor.bool

import com.eignex.klause.factor.areStrictlyIncreasing
import com.eignex.klause.factor.litVars
import com.eignex.klause.factor.sortedLitVars
import com.eignex.klause.ir.BoolVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.StreamingKeySink
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.UnitConsts
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.emptyIntArray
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

    /** Distinct literals in the order used to seed and traverse watches. */
    val literals: IntArray

    internal val tautological: Boolean

    private val sorted: Boolean

    @Volatile
    private var sortedCache: IntArray? = null

    // Maximum variable id across `literals`; -1 until computed. A pure-Boolean clause fires at the
    // current decision level, so dispatch can skip its level scan; atom literals may fire below it.
    private var maxVarMemo: Int = -1

    init {
        require(literals.isNotEmpty()) { "Clause must have at least one literal" }
        val size = literals.size
        when {
            size == 1 -> {
                this.literals = literals.copyOf()
                this.sorted = true
                this.tautological = false
            }

            size == 2 -> {
                val a = literals[0]
                val b = literals[1]
                if (a == b) {
                    this.literals = intArrayOf(a)
                    this.sorted = true
                    this.tautological = false
                } else {
                    this.literals = literals.copyOf()
                    this.sorted = a < b
                    this.tautological = Lit.negate(a) == b
                }
            }

            size == 3 && literals[0] != literals[1] && literals[0] != literals[2] && literals[1] != literals[2] -> {
                val a = literals[0]
                val b = literals[1]
                val c = literals[2]
                this.literals = literals.copyOf()
                this.sorted = a < b && b < c
                this.tautological = Lit.negate(a) == b || Lit.negate(a) == c || Lit.negate(b) == c
            }

            size == 4 &&
                literals[0] != literals[1] && literals[0] != literals[2] && literals[0] != literals[3] &&
                literals[1] != literals[2] && literals[1] != literals[3] && literals[2] != literals[3] -> {
                val a = literals[0]
                val b = literals[1]
                val c = literals[2]
                val d = literals[3]
                this.literals = literals.copyOf()
                this.sorted = a < b && b < c && c < d
                this.tautological = Lit.negate(a) == b || Lit.negate(a) == c || Lit.negate(a) == d ||
                    Lit.negate(b) == c || Lit.negate(b) == d || Lit.negate(c) == d
            }

            else -> {
                val canonical = distinctLiterals(literals.copyOf())
                val ordered = inSourceOrder(literals, canonical)
                this.literals = ordered
                this.sorted = ordered === canonical
                this.tautological = hasComplementaryLiterals(canonical)
            }
        }
    }

    private fun sortedLiterals(): IntArray {
        if (sorted) return literals
        return sortedCache ?: literals.copyOf().apply { sort() }.also { sortedCache = it }
    }

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.CLAUSE) { key ->
        if (!sorted && literals.size == 2) {
            key.int(2)
            key.boolLit(literals[1])
            key.boolLit(literals[0])
        } else {
            key.boolLits(sortedLiterals())
        }
    }

    internal fun writeStructuralKey(sink: StreamingKeySink) {
        val n = literals.size
        sink.header(FactorKind.CLAUSE, 1 + n)
        when {
            sorted -> sink.constInts(literals)

            n == 2 -> {
                sink.int(2)
                sink.int(literals[1])
                sink.int(literals[0])
            }

            n == 3 -> {
                var x = literals[0]
                var y = literals[1]
                var z = literals[2]
                if (x > y) {
                    val t = x
                    x = y
                    y = t
                }
                if (y > z) {
                    val t = y
                    y = z
                    z = t
                }
                if (x > y) {
                    val t = x
                    x = y
                    y = t
                }
                sink.int(3)
                sink.int(x)
                sink.int(y)
                sink.int(z)
            }

            else -> sink.constInts(sortedLiterals())
        }
    }

    override fun remapStructuralHash(mapping: VarRemap): Int = hashRemappedKey(FactorKind.CLAUSE, mapping) {
        it.constInts(distinctLiterals(mapping.lits(literals)))
    }

    override fun remap(mapping: VarRemap): Factor = Clause(mapping.lits(literals))

    // Occurrence scans ask for integer columns even on Boolean-only factors. Keep the compact
    // literal payload without decoding a Boolean scope just to report an empty integer scope.
    override val intVars: IntArray get() = emptyIntArray()
    override val boolVars: IntArray get() = clauseVariables(literals, sorted, tautological)
    override val variables: VarList get() = BoolVars(boolVars)

    /** True iff every literal is a plain bool var (variable id `< numBoolVars`), memoised. */
    fun allLiteralsBool(numBoolVars: Int): Boolean {
        var maxVar = maxVarMemo
        if (maxVar < 0) {
            for (lit in literals) {
                val variable = Lit.variable(lit)
                if (variable > maxVar) maxVar = variable
            }
            maxVarMemo = maxVar
        }
        return maxVar < numBoolVars
    }

    // The clause *is* its own exact linear row `Σ literals ≥ 1`, read by presolve with no allocation.
    override val relation: LinearOp get() = LinearOp.GE
    override val bound: Long get() = 1L
    override val size: Int get() = literals.size
    override fun ref(k: Int): Int {
        val lit = when {
            sorted -> literals[k]
            literals.size == 2 -> literals[1 - k]
            literals.size == 3 -> kthOfThree(literals[0], literals[1], literals[2], k)
            else -> sortedLiterals()[k]
        }
        return Term.ofLit(lit)
    }
    override fun coeff(k: Int): Long = 1L
    override val isIntegerOnly: Boolean get() = false

    override val constants: IntegerConstants
        get() = IntegerConstants(UnitConsts(size), 1L)
    override val linearForm: LinearForm
        get() = LinearForm.Conjunction(listOf(this))

    private companion object {
        fun kthOfThree(a: Int, b: Int, c: Int, k: Int): Int {
            var x = a
            var y = b
            var z = c
            if (x > y) {
                val t = x
                x = y
                y = t
            }
            if (y > z) {
                val t = y
                y = z
                z = t
            }
            if (x > y) {
                val t = x
                x = y
                y = t
            }
            return when (k) {
                0 -> x
                1 -> y
                2 -> z
                else -> throw IndexOutOfBoundsException("Index $k out of bounds for length 3")
            }
        }

        fun clauseVariables(literals: IntArray, sorted: Boolean, tautological: Boolean): IntArray {
            if (literals.size == 2) {
                val first = Lit.variable(literals[0])
                val second = Lit.variable(literals[1])
                return if (first == second) intArrayOf(first) else intArrayOf(first, second)
            }
            if (!tautological) return IntArray(literals.size) { Lit.variable(literals[it]) }
            return if (sorted) literals.sortedLitVars() else literals.litVars()
        }

        fun inSourceOrder(source: IntArray, canonical: IntArray): IntArray {
            if (source.size == canonical.size) {
                return if (source.contentEquals(canonical)) canonical else source.copyOf()
            }
            val used = BooleanArray(canonical.size)
            val ordered = IntArray(canonical.size)
            var size = 0
            for (literal in source) {
                val index = canonical.binarySearchInt(literal)
                if (used[index]) continue
                used[index] = true
                ordered[size++] = literal
            }
            return if (ordered.contentEquals(canonical)) canonical else ordered
        }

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

/** Whether [this] is Boolean columns under clauses alone, at least one of each: the native-SAT lane's model. */
fun Problem.isClausal(): Boolean =
    numIntVars == 0 && numRealVars == 0 && numBoolVars > 0 && factors.isNotEmpty() && factors.all { it is Clause }
