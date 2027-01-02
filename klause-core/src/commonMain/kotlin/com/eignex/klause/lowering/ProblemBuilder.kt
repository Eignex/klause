package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.defaultIrSemantics
import com.eignex.util.collections.MutableLongIntMap

// Source names stay available to callers that render a solution; the built problem is name-free.
@InternalKlauseApi
open class ProblemBuilder(
    protected val settings: ProblemSettings = ProblemSettings(),
    val semantics: EffectiveSourceSemantics = defaultIrSemantics,
) : CnfLowering {
    final override val factors = mutableListOf<Factor>()
    final override var trueLitCache: Int = -1

    private val allocatedIntDomains = mutableListOf<IntDomain>()
    private val realLowerBounds = mutableListOf<Double>()
    private val realUpperBounds = mutableListOf<Double>()

    val boolVarIdByName = mutableMapOf<String, Int>()
    val intVarIdByName = mutableMapOf<String, Int>()
    val realVarIdByName = mutableMapOf<String, Int>()

    val intDomains: List<IntDomain> get() = allocatedIntDomains
    val numBoolVars: Int get() = nextBool
    val numIntVars: Int get() = allocatedIntDomains.size
    val numRealVars: Int get() = realLowerBounds.size

    private var constants: MutableLongIntMap? = null
    private var nextBool = 0

    final override fun newBool(): Int = newBool(name = null)

    fun newBool(name: String?): Int {
        check(nextBool <= Lit.MAX_VARIABLE) { "Boolean variable count exceeds supported literal range" }
        val id = nextBool++
        if (name != null) bindBoolName(name, id)
        return id
    }

    fun newFixedBool(value: Boolean): Int = newBool().also {
        factors.add(Clause(intArrayOf(Lit.make(it, value))))
    }

    fun reserveBoolVars(count: Int) {
        require(count in nextBool..Lit.MAX_BOOL_VARS) {
            "cannot reserve $count Boolean variables after allocating $nextBool"
        }
        nextBool = count
    }

    fun constInt(value: Long): Int {
        val columns = constants ?: MutableLongIntMap().also { constants = it }
        val existing = columns.getOrDefault(value, -1)
        if (existing >= 0) return existing
        return newInt(value, value).also { columns.put(value, it) }
    }

    fun newInt(lo: Long, hi: Long, name: String? = null): Int = newInt(IntDomain(lo, hi, settings.storage), name)

    fun newInt(domain: IntDomain, name: String? = null): Int {
        val id = allocatedIntDomains.size
        allocatedIntDomains += domain.withStorage(settings.storage)
        if (name != null) bindIntName(name, id)
        return id
    }

    private val openLower = HashSet<Int>()
    private val openUpper = HashSet<Int>()

    // The allocated domain on an open side is a fallback box for finite lanes, not a declaration.
    fun markOpen(id: Int, lower: Boolean, upper: Boolean) {
        require(id in 0 until numIntVars) { "integer column $id has not been allocated" }
        if (lower) openLower += id
        if (upper) openUpper += id
    }

    fun isOpenLower(id: Int): Boolean = id in openLower

    fun isOpenUpper(id: Int): Boolean = id in openUpper

    fun isOpen(id: Int): Boolean = isOpenLower(id) || isOpenUpper(id)

    fun restrictInt(id: Int, domain: IntDomain) {
        allocatedIntDomains[id] = domain.withStorage(settings.storage)
        openLower.remove(id)
        openUpper.remove(id)
    }

    fun newReal(lower: Double, upper: Double, name: String? = null): Int {
        val id = realLowerBounds.size
        realLowerBounds += lower
        realUpperBounds += upper
        if (name != null) bindRealName(name, id)
        return id
    }

    fun narrowReal(id: Int, lower: Double, upper: Double): FloatCoordinate? {
        val lo = maxOf(realLowerBounds[id], lower)
        val hi = minOf(realUpperBounds[id], upper)
        if (lo > hi) return null
        realLowerBounds[id] = lo
        realUpperBounds[id] = hi
        return FloatCoordinate(id, lo, hi)
    }

    fun bindBoolName(name: String, id: Int): Int {
        require(id in 0 until nextBool) { "Boolean variable $id has not been allocated" }
        boolVarIdByName[name] = id
        return id
    }

    fun bindIntName(name: String, id: Int): Int {
        require(id in allocatedIntDomains.indices) { "integer variable $id has not been allocated" }
        intVarIdByName[name] = id
        return id
    }

    fun bindRealName(name: String, id: Int): Int {
        require(id in realLowerBounds.indices) { "real variable $id has not been allocated" }
        realVarIdByName[name] = id
        return id
    }

    fun continuousProduct(a: Int, b: Int, result: Int) {
        require(listOf(a, b, result).all { it in 0 until numRealVars }) {
            "Continuous product references an unallocated real variable"
        }
        factors += Product.real(a, b, result)
    }

    fun build(impliedFactorMask: BooleanArray? = null, hasSymmetryBreaking: Boolean = false): Problem = Problem(
        settings = settings,
        semantics = semantics,
        numBoolVars = numBoolVars,
        numIntVars = numIntVars,
        intDomains = allocatedIntDomains.toTypedArray(),
        factors = factors.toTypedArray(),
        impliedFactorMask = impliedFactorMask,
        hasSymmetryBreaking = hasSymmetryBreaking,
        numRealVars = numRealVars,
        realLower = realLowerBounds.toDoubleArray(),
        realUpper = realUpperBounds.toDoubleArray(),
        openIntLo = if (openLower.isEmpty()) null else BooleanArray(numIntVars) { it in openLower },
        openIntHi = if (openUpper.isEmpty()) null else BooleanArray(numIntVars) { it in openUpper },
    )
}
