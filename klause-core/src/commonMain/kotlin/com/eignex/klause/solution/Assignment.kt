package com.eignex.klause.solution

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.BooleanSourceLayout
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.indices
import com.eignex.klause.ir.requireMatchingSemantics
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.numeric.nearestDouble
import com.eignex.klause.util.work.paused
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.collections.Bits
import com.eignex.util.collections.storage.copyWordsFrom
import com.eignex.util.collections.storage.setWord
import com.eignex.util.collections.storage.wordCount
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import kotlin.random.Random

/**
 * Mutable mixed assignment over `numBoolVars` Boolean variables (packed into a [LongArray]),
 * `numIntVars` integer variables (a plain [LongArray]) and `numRealVars` continuous variables held
 * approximately as [Double]s. Each kind lives in its own id space; a factor that touches several names
 * them through `boolVars` / `intVars` / its real variables.
 */
class Assignment private constructor(
    /** Number of Boolean variables. */
    val numBoolVars: Int,
    /** Number of integer variables. */
    val numIntVars: Int,
    /** Number of continuous (real) variables. */
    val numRealVars: Int,
    private val bits: Bits,
    private val ints: LongArray,
    private val reals: DoubleArray,
) {
    constructor(numBoolVars: Int, numIntVars: Int, numRealVars: Int = 0) : this(
        numBoolVars, numIntVars, numRealVars, Bits(numBoolVars), LongArray(numIntVars),
        if (numRealVars == 0) emptyDoubleArray() else DoubleArray(numRealVars),
    )

    @InternalKlauseApi
    companion object {
        fun preparation(numBoolVars: Int, numIntVars: Int, numRealVars: Int): Sequence<Assignment?> = sequence {
            val bits = paused(Bits(numBoolVars))
            val ints = paused(LongArray(numIntVars))
            val reals = if (numRealVars == 0) emptyDoubleArray() else DoubleArray(numRealVars)
            yield(Assignment(numBoolVars, numIntVars, numRealVars, bits, ints, reals))
        }
    }

    /** Current value of Boolean variable [varId]. */
    fun boolValue(varId: Int): Boolean = bits.get(varId)

    /** Set Boolean variable [varId] to [value]. */
    fun setBool(varId: Int, value: Boolean) {
        if (value) bits.set(varId) else bits.clear(varId)
    }

    /** Flip Boolean variable [varId]'s current value. */
    fun flipBool(varId: Int) {
        if (bits.get(varId)) bits.clear(varId) else bits.set(varId)
    }

    /** Current value of integer variable [varId]. */
    fun intValue(varId: Int): Long = ints[varId]

    /** Set integer variable [varId] to [value]. */
    fun setInt(varId: Int, value: Long) {
        ints[varId] = value
    }

    /** Current approximate value of real variable [varId]. */
    fun realValue(varId: Int): Double = reals[varId]

    /** Set real variable [varId] to [value]. */
    fun setReal(varId: Int, value: Double) {
        reals[varId] = value
    }

    @InternalKlauseApi
    val boolWordCount: Int get() = bits.wordCount

    @InternalKlauseApi
    fun randomizeBoolWords(rng: Random, from: Int, end: Int) {
        for (i in from until end) bits.setWord(i, rng.nextLong())
    }

    /** Capture the assignment as an immutable [Sample]. */
    fun snapshot(): Sample = Sample.fromOwned(
        bools = BooleanArray(numBoolVars) { bits.get(it) },
        ints = ints.copyOf(),
        reals = if (numRealVars == 0) emptyDoubleArray() else reals.copyOf(),
    )

    @InternalKlauseApi
    fun copySteps(target: Assignment, batch: Int): Sequence<Unit> = sequence {
        require(
            numBoolVars == target.numBoolVars && numIntVars == target.numIntVars && numRealVars == target.numRealVars,
        )
        for (from in 0 until bits.wordCount step batch) {
            target.bits.copyWordsFrom(bits, from, minOf(from + batch, bits.wordCount))
            yield(Unit)
        }
        for (from in ints.indices step batch) {
            ints.copyInto(target.ints, from, from, minOf(from + batch, ints.size))
            yield(Unit)
        }
        for (from in reals.indices step batch) {
            reals.copyInto(target.reals, from, from, minOf(from + batch, reals.size))
            yield(Unit)
        }
    }

    @InternalKlauseApi
    fun copyInto(target: Assignment) {
        require(
            numBoolVars == target.numBoolVars && numIntVars == target.numIntVars && numRealVars == target.numRealVars,
        )
        target.bits.copyFrom(bits)
        ints.copyInto(target.ints)
        reals.copyInto(target.reals)
    }
}

// Evidence a sample carries without knowing what it certifies; its owner reads it back at its own type.
@InternalKlauseApi
interface SampleCertificate {
    val semantics: EffectiveSourceSemantics?
}

/**
 * Owned immutable assignment snapshot. Constructor inputs and exported arrays are copied;
 * scalar accessors read the snapshot without allocation. [exactInts], [exactReals], [algebraicReals]
 * and [symbolicReals] carry exact coordinate authority.
 */
class Sample private constructor(
    bools: BooleanArray,
    ints: LongArray,
    reals: DoubleArray,
    exactReals: List<BigFraction>?,
    exactInts: List<BigInt>?,
    algebraicReals: List<AlgebraicReal>?,
    symbolicReals: List<ExactRealValue>?,
    owned: Boolean,
) {
    /** Capture caller-owned coordinates, preserving exact authority when supplied. */
    constructor(
        bools: BooleanArray,
        ints: LongArray,
        reals: DoubleArray = emptyDoubleArray(),
        exactReals: List<BigFraction>? = null,
        exactInts: List<BigInt>? = null,
        algebraicReals: List<AlgebraicReal>? = null,
        symbolicReals: List<ExactRealValue>? = null,
    ) : this(bools, ints, reals, exactReals, exactInts, algebraicReals, symbolicReals, owned = false)

    /** Arbitrary-precision integer coordinates, when supplied by an exact open theory. */
    val exactInts: List<BigInt>? = exactInts?.let { snapshotValues(it) }
    private val booleanValues = if (owned) bools else bools.copyOf()

    @InternalKlauseApi
    var numbered: NumberedBooleans? = null
        private set

    @InternalKlauseApi
    fun inSourceOrder(
        layout: BooleanSourceLayout,
        extraTrue: IntArray,
        randomGap: ((Int) -> Boolean)? = null,
    ): Sample = copy().also {
        it.numbered = NumberedBooleans(layout, this, extraTrue, randomGap)
        it.certificateSlot = null
    }

    private val integerValues = if (owned) ints else ints.copyOf()

    /** Independent copy of the Boolean coordinates. */
    val bools: BooleanArray get() = numbered?.let { values ->
        BooleanArray(values.layout.declared).also { values.copyInto(it, it.size) }
    } ?: booleanValues.copyOf()

    /** Finite integer coordinates. Throws when an authoritative coordinate lies outside Long. */
    val ints: LongArray get() {
        check(exactInts == null || integerValues.size == exactInts.size) {
            "an arbitrary-precision witness needs an explicit finite projection"
        }
        return integerValues.copyOf()
    }

    /** Number of Boolean coordinates. */
    val numBoolVars: Int get() = numbered?.layout?.declared ?: booleanValues.size

    /** Number of integer coordinates, including arbitrary-precision coordinates. */
    val numIntVars: Int get() = exactInts?.size ?: integerValues.size

    @InternalKlauseApi
    var certificateSlot: SampleCertificate? = null

    @InternalKlauseApi
    var completedSourceWitness: Sample? = null
    private var capturedSemantics: EffectiveSourceSemantics? = null
    private var capturedFrame: Any? = null

    /** Coordinate namespace identity, without feasibility or proof authority. */
    val coordinateFrame: Any? get() = capturedFrame

    @InternalKlauseApi
    fun withCoordinateFrame(frame: Any): Sample = copy().also { it.capturedFrame = frame }

    /**
     * Effective source policy retained by a source-bound result, or null for an unbound sample.
     * The policy describes interpretation; it establishes no additional proof authority.
     */
    val semantics: EffectiveSourceSemantics? get() = capturedSemantics ?: certificateSlot?.semantics

    @InternalKlauseApi
    fun withSourceSemantics(semantics: EffectiveSourceSemantics): Sample {
        requireMatchingSemantics("sample", this.semantics, semantics)
        if (capturedSemantics === semantics) return this
        return copy().also { it.capturedSemantics = semantics }
    }

    /** Certified real values indexed by real variable id, when a residual LP supplied them. */
    val exactReals: List<BigFraction>? = exactReals?.let { snapshotValues(it) }

    /** Exact rational or algebraic coordinates certified by a polynomial theory component. */
    val algebraicReals: List<AlgebraicReal>? = algebraicReals?.let { snapshotValues(it) }

    /** Authoritative exact real expression coordinates, when supplied by a source owner. */
    val symbolicReals: List<ExactRealValue>? = symbolicReals?.let { snapshotValues(it) }
    private val approximateReals = if (owned) reals else reals.copyOf()

    /** Independent copy of the approximate real coordinates. */
    val reals: DoubleArray get() = approximateReals.copyOf()

    /** Number of approximate real coordinates. */
    val numRealVars: Int get() = approximateReals.size

    /** Approximate real value at [id], without exporting the mutable array. */
    fun approximateRealValue(id: Int): Double = approximateReals[id]

    /**
     * Indices of algebraic coordinates whose isolating interval still spans more than one binary64 rounding cell,
     * so [approximateRealValue] is not the nearest binary64 value of the root in [algebraicReals].
     */
    fun undeterminedReals(): List<Int> {
        val algebraic = algebraicReals ?: return emptyList()
        val exact = exactReals
        return algebraic.indices.filter { exact?.get(it) == null && algebraic[it].nearestDouble == null }
    }

    init {
        this.exactInts?.let { values ->
            if (values.all { it.fitsLong() }) {
                require(values.size == integerValues.size && values.indices.all {
                    values[it].toLongExact() == integerValues[it]
                }) { "exact and finite integer coordinates differ" }
            } else {
                require(integerValues.isEmpty()) { "a wide witness has no finite integer coordinates" }
            }
        }
        require(this.symbolicReals == null || this.symbolicReals.size == approximateReals.size) {
            "symbolic and approximate real coordinates differ"
        }
        require(this.algebraicReals == null || this.algebraicReals.size == approximateReals.size) {
            "algebraic and approximate real coordinates differ"
        }
        require(this.exactReals == null || this.exactReals.size == approximateReals.size) {
            "exact and approximate real coordinates differ"
        }
        this.exactReals?.forEachIndexed { index, exact ->
            require(exact.toDouble().toBits() == approximateReals[index].toBits()) {
                "approximate real coordinate $index differs from its exact value"
            }
        }
    }

    /** Copy this assignment; replacing a finite view discards its exact authority unless supplied. */
    fun copy(
        bools: BooleanArray = booleanValues,
        ints: LongArray = integerValues,
        reals: DoubleArray = approximateReals,
        exactReals: List<BigFraction>? = if (reals === approximateReals) this.exactReals else null,
        exactInts: List<BigInt>? = if (ints === integerValues) this.exactInts else null,
        algebraicReals: List<AlgebraicReal>? = if (reals === approximateReals) this.algebraicReals else null,
        symbolicReals: List<ExactRealValue>? = if (reals === approximateReals) this.symbolicReals else null,
    ): Sample = fromOwned(
        if (bools === booleanValues) bools else bools.copyOf(),
        if (ints === integerValues) ints else ints.copyOf(),
        if (reals === approximateReals) reals else reals.copyOf(),
        exactReals,
        exactInts,
        algebraicReals,
        symbolicReals,
    ).also {
        if (bools === booleanValues) it.numbered = numbered
        if ((bools === booleanValues || (numbered == null && bools.contentEquals(booleanValues))) &&
            ints.contentEquals(integerValues) &&
            reals.contentEquals(approximateReals) && exactInts == this.exactInts && exactReals == this.exactReals &&
            algebraicReals == this.algebraicReals && symbolicReals == this.symbolicReals
        ) {
            it.certificateSlot = certificateSlot
            it.capturedSemantics = capturedSemantics
            it.capturedFrame = capturedFrame
        }
    }

    // The same point with its algebraic coordinates restated over narrower isolating intervals and the approximations
    // they round to. The exact values are unchanged, so the source and frame bindings carry over, and so does a witness
    // certificate; one that names this sample as its witness is the caller's to rebind.
    @InternalKlauseApi
    fun withNarrowedReals(reals: DoubleArray, algebraicReals: List<AlgebraicReal>): Sample =
        fromOwned(booleanValues, integerValues, reals, exactReals, exactInts, algebraicReals, symbolicReals).also {
            it.numbered = numbered
            it.certificateSlot = certificateSlot
            it.capturedSemantics = capturedSemantics
            it.capturedFrame = capturedFrame
        }

    /** Number of Boolean and integer values that differ from [other]. */
    fun hammingDistanceTo(other: Sample): Int {
        var d = booleanDistance(other)
        if (exactInts == null && other.exactInts == null) {
            for (i in integerValues.indices) if (integerValues[i] != other.integerValues[i]) d++
        } else {
            for (i in 0 until numIntVars) if (exactIntValue(i) != other.exactIntValue(i)) d++
        }
        return d
    }

    private fun booleanDistance(other: Sample): Int {
        val left = numbered
        val right = other.numbered
        if (left != null && right != null) return left.distance(right)
        var distance = 0
        for (i in 0 until numBoolVars) if (boolValue(i) != other.boolValue(i)) distance++
        return distance
    }

    private fun sameBooleans(other: Sample): Boolean = if (numbered == null && other.numbered == null) {
        booleanValues.contentEquals(other.booleanValues)
    } else {
        numBoolVars == other.numBoolVars && booleanDistance(other) == 0
    }

    private fun booleanHash(): Int = numbered?.contentHash() ?: booleanValues.contentHashCode()

    override fun equals(other: Any?): Boolean {
        if (other !is Sample) return false
        return sameBooleans(other) && integerValues.contentEquals(other.integerValues) &&
            exactInts == other.exactInts && approximateReals.contentEquals(other.approximateReals) &&
            exactReals == other.exactReals && algebraicReals == other.algebraicReals &&
            symbolicReals == other.symbolicReals
    }
    override fun hashCode(): Int =
        31 * (31 * (31 * (31 * (31 * booleanHash() + integerValues.contentHashCode()) +
            (exactInts?.hashCode() ?: 0)) + approximateReals.contentHashCode()) +
            (exactReals?.hashCode() ?: 0)) + (algebraicReals?.hashCode() ?: 0) + 31 * (symbolicReals?.hashCode() ?: 0)

    /** Authoritative integer coordinate, widened on demand for finite samples. */
    fun exactIntValue(id: Int): BigInt = exactInts?.get(id) ?: bigIntOf(integerValues[id])

    /** Boolean coordinate without exporting its buffer. */
    fun boolValue(id: Int): Boolean = numbered?.value(id) ?: booleanValues[id]

    /** Finite integer coordinate; a wide exact witness requires [exactIntValue]. */
    fun intValue(id: Int): Long {
        check(exactInts == null || integerValues.size == exactInts.size) {
            "an arbitrary-precision witness needs an explicit finite projection"
        }
        return integerValues[id]
    }

    @InternalKlauseApi
    fun copyBoolsInto(target: BooleanArray, endIndex: Int) {
        numbered?.copyInto(target, endIndex) ?: booleanValues.copyInto(target, endIndex = endIndex)
    }

    @InternalKlauseApi
    fun copyIntsInto(target: LongArray, endIndex: Int) {
        integerValues.copyInto(target, endIndex = endIndex)
    }

    @InternalKlauseApi
    companion object {
        // Fresh publication buffers have no remaining mutable owner.
        @InternalKlauseApi
        fun fromOwned(
            bools: BooleanArray,
            ints: LongArray,
            reals: DoubleArray = emptyDoubleArray(),
            exactReals: List<BigFraction>? = null,
            exactInts: List<BigInt>? = null,
            algebraicReals: List<AlgebraicReal>? = null,
            symbolicReals: List<ExactRealValue>? = null,
        ): Sample = Sample(bools, ints, reals, exactReals, exactInts, algebraicReals, symbolicReals, owned = true)
    }
}

// The point read as exact coordinates at its binary64 values, or null when one is not finite. An exact zero has no
// sign, so a negative zero reads as the positive one.
@InternalKlauseApi
fun Sample.exactly(): Sample? {
    val values = DoubleArray(numRealVars) { approximateRealValue(it) + 0.0 }
    return copy(reals = values, exactReals = values.map { BigFraction.ofDouble(it) ?: return null })
}

private class SnapshotValues<T>(values: List<T>) : AbstractList<T>() {
    private val snapshot = values.toList()
    override val size: Int get() = snapshot.size
    override fun get(index: Int): T = snapshot[index]
}

@InternalKlauseApi
fun <T> snapshotValues(values: List<T>): List<T> =
    if (values is SnapshotValues<*>) values else SnapshotValues(values)

// The finite projection of [values], empty as soon as one of them leaves Long.
@InternalKlauseApi
fun finiteIntegers(values: List<BigInt>): LongArray =
    if (values.all { it.fitsLong() }) LongArray(values.size) { values[it].toLongExact() } else longArrayOf()

@InternalKlauseApi
fun rationalSample(bools: BooleanArray, integers: List<BigInt>, reals: List<BigFraction>): Sample = Sample(
    bools, finiteIntegers(integers), DoubleArray(reals.size) { reals[it].toDouble() },
    exactReals = reals, exactInts = integers,
)
