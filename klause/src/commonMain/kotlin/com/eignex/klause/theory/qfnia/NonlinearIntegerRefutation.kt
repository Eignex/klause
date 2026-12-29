package com.eignex.klause.theory.qfnia

import com.eignex.klause.arithmetic.floorRoot
import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.ExactRowActivity
import com.eignex.klause.arithmetic.nonlinear.IntegerBoxArithmetic
import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.powerWithin
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.theory.qfnra.PolynomialAtom
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PureIntegerAtomTightening
import com.eignex.klause.theory.qfnra.integerForm
import com.eignex.klause.theory.qfnra.isPureInteger
import com.eignex.klause.theory.qfnra.tighten
import com.eignex.klause.theory.qfnra.tightenPureIntegerAtom
import com.eignex.klause.util.LocalCoordinates
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.signum

private val EXACT_SPAN = BigFraction.ofLong(INTEGER_INTERVAL_EXACT_SPAN)
private val DIVISOR_SCAN_SPAN = BigFraction.ofLong(INTEGER_DIVISOR_SCAN_SPAN)

internal class NonlinearIntegerRefutation(
    val infeasible: Boolean,
    val lower: Map<Int, BigFraction> = emptyMap(),
    val upper: Map<Int, BigFraction> = emptyMap(),
)

// A resumable refutation of the pure-integer atoms that hold at a node.
internal fun interface IntegerRefuter {
    // True on refutation, false once there is nothing left to try, or null while work remains.
    fun step(): Boolean?

    // The bounds proved since the last call.
    fun drainTightened(): NonlinearIntegerRefutation = NonlinearIntegerRefutation(infeasible = false)
}

private class PureIntTerm(monomial: Monomial, coeff: BigInt, locals: LocalCoordinates) {
    val vars = IntArray(monomial.variableCount) { locals.local(monomial.variableAt(it)) }
    val exps = IntArray(monomial.variableCount) { monomial.degreeAt(it) }
    val coeff: BigFraction = BigFraction.ofInteger(coeff)
    val inverse: BigFraction = this.coeff.reciprocal()

    fun degreeOf(v: Int): Int = vars.indexOf(v).let { if (it < 0) 0 else exps[it] }
}

// The terms add up to a value in [relation] to [rhs].
private class PureIntAtom(
    val rhs: BigFraction,
    val terms: List<PureIntTerm>,
    val relation: PolynomialRelation,
    val variables: IntArray,
)

// Resumable exact nonlinear-integer refuter and bound tightener over mandatory pure-integer atoms.
// Retains its pending atom worklist across cooperative pauses so solve-funded quanta resume without
// dropping deductions or skipping trailing atoms.
@Suppress("TooManyFunctions")
internal class NonlinearIntegerRefuter private constructor(
    private val coordinates: IntArrayList,
    private val atoms: List<PureIntAtom>,
    private val boxes: Array<ExactBox>,
    private val arithmetic: PolynomialArithmetic,
    private var refuted: Boolean = false,
) : IntegerRefuter {
    private val integers = IntegerBoxArithmetic(INTEGER_INTERVAL_MAX_BITS, arithmetic::step)
    private val emitted = boxes.copyOf()
    private val varToAtoms = Array(boxes.size) { IntArrayList() }
    private val inQueue = BooleanArray(atoms.size)
    private val inDeferred = BooleanArray(atoms.size)
    private val dirty = BooleanArray(atoms.size)
    private val queue = IntArrayDeque(atoms.size.coerceAtLeast(8))
    private val deferred = IntArrayDeque(atoms.size.coerceAtLeast(8))
    private var initIndex = 0
    private var finished = refuted || atoms.isEmpty()

    init {
        for (aIdx in atoms.indices) {
            for (v in atoms[aIdx].variables) {
                arithmetic.step()
                varToAtoms[v].add(aIdx)
            }
        }
    }

    val hasPriorityWork: Boolean
        get() = !finished && (initIndex < atoms.size || !queue.isEmpty())

    private fun enqueueAtom(aIdx: Int) {
        dirty[aIdx] = true
        if (!inQueue[aIdx]) {
            inQueue[aIdx] = true
            queue.addLast(aIdx)
        }
    }

    private fun deferAtom(aIdx: Int) {
        dirty[aIdx] = true
        if (!inQueue[aIdx] && !inDeferred[aIdx]) {
            inDeferred[aIdx] = true
            deferred.addLast(aIdx)
        }
    }

    private fun pollDirty(deque: IntArrayDeque, inFlag: BooleanArray): Int {
        while (!deque.isEmpty()) {
            val aIdx = deque.removeFirst()
            inFlag[aIdx] = false
            if (dirty[aIdx]) {
                dirty[aIdx] = false
                return aIdx
            }
        }
        return -1
    }

    private fun popNextAtom(): Int {
        val next = pollDirty(queue, inQueue)
        return if (next >= 0) next else pollDirty(deferred, inDeferred)
    }

    // Keeps the integers of [v] that lie in [image], and answers false when none is left.
    @Suppress("ReturnCount")
    private fun narrow(v: Int, image: ExactBox): Boolean {
        val old = boxes[v]
        val next = old.intersect(integers.clamp(image))
        if (next.isEmpty) return false
        if (next == old) return true
        boxes[v] = next
        val meaningful = isMeaningfulMove(old, next)
        val neighbors = varToAtoms[v]
        for (i in 0 until neighbors.size) if (meaningful) enqueueAtom(neighbors[i]) else deferAtom(neighbors[i])
        return true
    }

    // Advances one initialization or worklist propagation step, down to the fixpoint of the worklist.
    @Suppress("ReturnCount")
    override fun step(): Boolean? {
        if (refuted) return true
        if (finished) return false
        arithmetic.step()
        if (initIndex < atoms.size) {
            val aIdx = initIndex++
            if (!narrowDivisors(atoms[aIdx])) return refute()
            enqueueAtom(aIdx)
            return null
        }
        val aIdx = popNextAtom()
        if (aIdx < 0) {
            finished = true
            return false
        }
        if (!propagate(atoms[aIdx]) || !narrowDivisors(atoms[aIdx])) return refute()
        if (queue.isEmpty() && deferred.isEmpty()) {
            finished = true
            return false
        }
        return null
    }

    private fun refute(): Boolean {
        refuted = true
        finished = true
        return true
    }

    override fun drainTightened(): NonlinearIntegerRefutation {
        if (refuted) return NonlinearIntegerRefutation(infeasible = true)
        val lower = LinkedHashMap<Int, BigFraction>()
        val upper = LinkedHashMap<Int, BigFraction>()
        for (v in boxes.indices) {
            arithmetic.step()
            val box = boxes[v]
            if (box.lower != null && box.lower != emitted[v].lower) lower[coordinates[v]] = box.lower
            if (box.upper != null && box.upper != emitted[v].upper) upper[coordinates[v]] = box.upper
            emitted[v] = box
        }
        return NonlinearIntegerRefutation(infeasible = false, lower, upper)
    }

    private fun power(term: PureIntTerm, k: Int): ExactBox =
        integers.positivePower(boxes[term.vars[k]], term.exps[k])

    private fun value(term: PureIntTerm): ExactBox {
        var product = ExactBox.ONE
        for (k in term.vars.indices) {
            if (product.isZero) break
            product = integers.multiply(product, power(term, k))
        }
        return integers.clamp(product.scaledBy(term.coeff))
    }

    @Suppress("ReturnCount")
    private fun propagate(atom: PureIntAtom): Boolean {
        val terms = atom.terms
        val activity = ExactRowActivity(terms.size)
        for (i in terms.indices) {
            arithmetic.step()
            activity.add(i, value(terms[i]))
        }
        if (atom.relation == PolynomialRelation.NE) return propagateDisequality(atom, activity)
        val equal = atom.relation == PolynomialRelation.EQ
        val lower = atom.rhs.takeIf { equal || atom.relation == PolynomialRelation.GE }
        val upper = atom.rhs.takeIf { equal || atom.relation == PolynomialRelation.LE }
        if (!activity.reaches(lower, upper)) return false
        for (i in terms.indices) {
            arithmetic.step()
            val image = activity.remainder(i, lower, upper)
            if (image.lower == null && image.upper == null) continue
            if (!narrowTerm(terms[i], image.scaledBy(terms[i].inverse).integers())) return false
        }
        return true
    }

    // Narrows each factor to what the others leave it when the monomial lies in [image].
    @Suppress("ReturnCount")
    private fun narrowTerm(term: PureIntTerm, image: ExactBox): Boolean {
        if (image.isEmpty) return false
        val count = term.vars.size
        if (count == 1) return narrowBase(term.vars[0], term.exps[0], image)
        val suffixes = Array(count) { ExactBox.ONE }
        for (k in count - 1 downTo 1) suffixes[k - 1] = integers.multiply(power(term, k), suffixes[k])
        var prefix = ExactBox.ONE
        for (k in 0 until count) {
            val own = power(term, k)
            val narrowed = integers.productOperand(own, integers.multiply(prefix, suffixes[k]), image)
            if (narrowed != own && !narrowBase(term.vars[k], term.exps[k], narrowed)) return false
            if (k < count - 1) prefix = integers.multiply(prefix, power(term, k))
        }
        return true
    }

    private fun narrowBase(v: Int, exponent: Int, power: ExactBox): Boolean = when {
        power.isEmpty -> false
        exponent > INTEGER_ROOT_MAX_DEGREE -> true
        else -> narrow(v, integers.positivePowerPreimage(boxes[v], exponent, power))
    }

    // Once every other term is fixed, the last one must miss a single value.
    @Suppress("ReturnCount")
    private fun propagateDisequality(atom: PureIntAtom, activity: ExactRowActivity): Boolean {
        val range = activity.range
        if (atom.rhs !in range) return true
        if (range.isPoint) return false
        for (i in atom.terms.indices) {
            arithmetic.step()
            val term = atom.terms[i]
            val forbidden = activity.remainder(i, atom.rhs, atom.rhs)
            if (!forbidden.isPoint) continue
            val allowed = if (forbidden.isZero) {
                term.vars.all { forbid(it, BigFraction.ZERO) }
            } else {
                term.vars.size != 1 || forbidPower(term, forbidden.scaledBy(term.inverse).integers())
            }
            if (!allowed) return false
        }
        return true
    }

    @Suppress("ReturnCount")
    private fun forbidPower(term: PureIntTerm, power: ExactBox): Boolean {
        if (power.isEmpty || term.exps[0] > INTEGER_ROOT_MAX_DEGREE) return true
        val v = term.vars[0]
        val roots = integers.positivePowerPreimage(boxes[v], term.exps[0], power)
        if (roots.isEmpty) return true
        return forbid(v, checkNotNull(roots.lower)) && forbid(v, checkNotNull(roots.upper))
    }

    // A value between the ends of the box stays, because a box has no holes.
    private fun forbid(v: Int, value: BigFraction): Boolean =
        (boxes[v].lower != value || narrow(v, ExactBox(value + BigFraction.ONE, null))) &&
            (boxes[v].upper != value || narrow(v, ExactBox(null, value - BigFraction.ONE)))

    // `v^e` divides the constant of an equation when it divides every other term, so `v` is nonzero and at most the
    // `e`-th root of the constant.
    @Suppress("ReturnCount")
    private fun narrowDivisors(atom: PureIntAtom): Boolean {
        val terms = atom.terms
        if (atom.relation != PolynomialRelation.EQ || atom.rhs.isZero) return true
        // Inverting the power already finds the roots of a lone variable.
        if (terms.size == 1 && terms[0].vars.size == 1) return true
        val constant = atom.rhs.num.abs()
        for (v in terms[0].vars) {
            arithmetic.step()
            val exponent = terms.minOf { it.degreeOf(v) }
            if (exponent == 0 || exponent > INTEGER_ROOT_MAX_DEGREE) continue
            val reach = BigFraction.ofInteger(floorRoot(constant, exponent, arithmetic::step))
            if (!narrow(v, integers.withMagnitude(boxes[v], ExactBox(BigFraction.ONE, reach)))) return false
            val box = boxes[v]
            if (box.lower == null || box.upper == null || box.upper - box.lower > DIVISOR_SCAN_SPAN) continue
            if (!narrow(v, divisorsIn(box.lower.num, box.upper.num, exponent, constant))) return false
        }
        return true
    }

    // The least box around the integers from [first] to [last] whose power divides [constant].
    private fun divisorsIn(first: BigInt, last: BigInt, exponent: Int, constant: BigInt): ExactBox {
        var least: BigInt? = null
        var greatest: BigInt? = null
        var candidate = first
        while (candidate <= last) {
            arithmetic.step()
            val power = if (candidate.isZero()) null
            else powerWithin(candidate.abs(), exponent, constant, arithmetic::step)
            if (power != null && constant.remainderOf(power).isZero()) {
                if (least == null) least = candidate
                greatest = candidate
            }
            candidate += BIG_ONE
        }
        if (least == null || greatest == null) return ExactBox.EMPTY
        return ExactBox(BigFraction.ofInteger(least), BigFraction.ofInteger(greatest))
    }

    companion object {
        @Suppress("ReturnCount")
        fun prepare(
            atoms: List<PolynomialAtom>,
            integerCoordinates: Set<Int>,
            condition: PolynomialCondition,
            arithmetic: PolynomialArithmetic,
        ): NonlinearIntegerRefuter {
            val locals = LocalCoordinates()
            val pureAtoms = ArrayList<PureIntAtom>(atoms.size)
            for (rawAtom in atoms) {
                arithmetic.step()
                val atom = when (val step = tightenPureIntegerAtom(
                    rawAtom, integerCoordinates, arithmetic, INTEGER_INTERVAL_MAX_BITS,
                )) {
                    PureIntegerAtomTightening.Infeasible -> return infeasible(arithmetic)
                    PureIntegerAtomTightening.Tautology -> continue
                    PureIntegerAtomTightening.Unchanged -> rawAtom
                    is PureIntegerAtomTightening.Tightened -> step.atom
                }
                if (!atom.polynomial.isPureInteger(integerCoordinates, arithmetic)) continue
                val form = atom.polynomial.integerForm(arithmetic, INTEGER_INTERVAL_MAX_BITS) ?: continue
                if (form.terms.isEmpty()) {
                    if (!atom.holds(form.constant.signum())) return infeasible(arithmetic)
                    continue
                }
                val rhs = BigFraction.ofInteger(form.constant).negated()
                val terms = form.terms.map { (monomial, coeff) -> PureIntTerm(monomial, coeff, locals) }
                pureAtoms.add(PureIntAtom(rhs, terms, atom.relation, locals.all(atom.polynomial.variables)))
            }
            val coordinates = locals.coordinates
            val boxes = Array(coordinates.size) {
                arithmetic.step()
                ExactBox(condition.lower[coordinates[it]], condition.upper[coordinates[it]]).integers()
            }
            if (boxes.any { it.isEmpty }) return infeasible(arithmetic)
            return NonlinearIntegerRefuter(coordinates, pureAtoms, boxes, arithmetic)
        }

        private fun infeasible(arithmetic: PolynomialArithmetic) =
            NonlinearIntegerRefuter(IntArrayList(0), emptyList(), emptyArray(), arithmetic, refuted = true)
    }
}

// Fast combined nonlinear-integer refutation for a single Boolean region inside CAD:
// runs the priority bound/interval/divisibility pass (exact LP and CAD follow immediately on the region,
// while node-level refutation drains deferred small-move propagation resumably) and passes tightened bounds
// into fast congruence refutation.
internal fun refuteFastNonlinearIntegerRegion(
    atoms: List<PolynomialAtom>,
    integerCoordinates: Set<Int>,
    condition: PolynomialCondition,
    arithmetic: PolynomialArithmetic,
): Boolean {
    val refuter = NonlinearIntegerRefuter.prepare(atoms, integerCoordinates, condition, arithmetic)
    while (refuter.hasPriorityWork) {
        if (refuter.step() == true) break
    }
    val cheap = refuter.drainTightened()
    if (cheap.infeasible) return true
    val effectiveCondition = if (cheap.lower.isEmpty() && cheap.upper.isEmpty()) {
        condition
    } else {
        val nextLo = condition.lower.toMutableMap()
        val nextHi = condition.upper.toMutableMap()
        for ((coord, bound) in cheap.lower) nextLo.tighten(coord, bound, upper = false)
        for ((coord, bound) in cheap.upper) nextHi.tighten(coord, bound, upper = true)
        PolynomialCondition(condition.bools, nextLo, nextHi)
    }
    return refuteFastIntegerCongruence(atoms, integerCoordinates, effectiveCondition, arithmetic)
}

// Whether the atoms over a variable are worth revisiting before the small moves that are waiting.
private fun isMeaningfulMove(old: ExactBox, next: ExactBox): Boolean =
    (next.lower != null && next.upper != null && next.upper - next.lower <= EXACT_SPAN) ||
        isMeaningfulEndMove(old.lower, next.lower) || isMeaningfulEndMove(old.upper, next.upper)

private fun isMeaningfulEndMove(old: BigFraction?, next: BigFraction?): Boolean = when {
    next == null || next == old -> false
    old == null || old.signum() != next.signum() -> true
    else -> (next - old).num.abs() > (old.num.abs() shr INTEGER_INTERVAL_REENQUEUE_SHIFT)
}
