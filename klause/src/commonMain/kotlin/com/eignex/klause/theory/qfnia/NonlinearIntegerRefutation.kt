@file:Suppress("TooManyFunctions")

package com.eignex.klause.theory.qfnia

import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.theory.qfnra.PolynomialAtom
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PureIntegerAtomTightening
import com.eignex.klause.theory.qfnra.tightenPureIntegerAtom
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal class NonlinearIntegerRefutation(
    val infeasible: Boolean,
    val lower: Map<Int, BigInt> = emptyMap(),
    val upper: Map<Int, BigInt> = emptyMap(),
)

private class IntInterval(val lo: BigInt?, val hi: BigInt?) {
    val isZeroPoint: Boolean get() = lo != null && hi != null && lo == hi && lo.isZero()
}

private class PureIntTerm(
    val vars: IntArray,
    val exps: IntArray,
    val coeff: BigInt,
)

private class PureIntAtom(
    val constant: BigInt,
    val terms: List<PureIntTerm>,
    val relation: PolynomialRelation,
    val activeVars: IntArray,
)

// Resumable exact nonlinear-integer refuter and bound tightener over mandatory pure-integer atoms.
// Retains its pending atom worklist across cooperative pauses so solve-funded quanta resume without
// dropping deductions or skipping trailing atoms.
@Suppress("LongParameterList")
internal class NonlinearIntegerRefuter private constructor(
    immediateInfeasible: Boolean,
    private val localToVar: IntArrayList,
    private val pureAtoms: List<PureIntAtom>,
    private val lo: Array<BigInt?>,
    private val hi: Array<BigInt?>,
    private val emittedLo: Array<BigInt?>,
    private val emittedHi: Array<BigInt?>,
    private val varToAtoms: Array<IntArrayList>,
    private val arithmetic: PolynomialArithmetic,
) {
    private val inQueue = BooleanArray(pureAtoms.size)
    private val inDeferred = BooleanArray(pureAtoms.size)
    private val dirty = BooleanArray(pureAtoms.size)
    private val queue = IntArrayDeque(pureAtoms.size.coerceAtLeast(8))
    private val deferred = IntArrayDeque(pureAtoms.size.coerceAtLeast(8))
    private var initIndex = 0
    private var finished = immediateInfeasible || pureAtoms.isEmpty() || localToVar.size == 0
    private var refuted = immediateInfeasible

    val hasPriorityWork: Boolean
        get() = !finished && (initIndex < pureAtoms.size || !queue.isEmpty())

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

    private fun enqueueNeighbors(v: Int) {
        val adj = varToAtoms[v]
        for (i in 0 until adj.size) enqueueAtom(adj[i])
    }

    private fun deferNeighbors(v: Int) {
        val adj = varToAtoms[v]
        for (i in 0 until adj.size) deferAtom(adj[i])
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

    // Returns -1 on conflict, 1 if tightened, 0 otherwise.
    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun tightenVar(v: Int, newLo: BigInt?, newHi: BigInt?): Int {
        val oldLo = lo[v]
        val oldHi = hi[v]
        var curLo = oldLo
        var curHi = oldHi
        var changed = false
        var shouldEnqueue = false
        if (newLo != null && newLo.magnitudeBitLength() <= INTEGER_INTERVAL_MAX_BITS &&
            (curLo == null || newLo > curLo)
        ) {
            curLo = newLo
            changed = true
            if (isMeaningfulBoundMove(oldLo, newLo, oldHi, lower = true)) shouldEnqueue = true
        }
        if (newHi != null && newHi.magnitudeBitLength() <= INTEGER_INTERVAL_MAX_BITS &&
            (curHi == null || newHi < curHi)
        ) {
            curHi = newHi
            changed = true
            if (isMeaningfulBoundMove(oldHi, newHi, curLo, lower = false)) shouldEnqueue = true
        }
        if (curLo != null && curHi != null && curLo > curHi) return -1
        if (changed) {
            lo[v] = curLo
            hi[v] = curHi
            if (shouldEnqueue || (curLo != null && curHi != null && curLo == curHi)) {
                enqueueNeighbors(v)
            } else {
                deferNeighbors(v)
            }
            return 1
        }
        return 0
    }

    // Advances one initialization or worklist propagation step.
    // Returns true on refutation, false once the worklist reaches fixpoint, or null while work remains.
    @Suppress("ReturnCount")
    fun step(): Boolean? {
        if (refuted) return true
        if (finished) return false
        arithmetic.step()
        if (initIndex < pureAtoms.size) {
            val aIdx = initIndex++
            val atom = pureAtoms[aIdx]
            if (atom.relation == PolynomialRelation.EQ &&
                !applyEquationDivisibility(atom, lo, hi, ::tightenVar, arithmetic)
            ) {
                refuted = true
                finished = true
                return true
            }
            enqueueAtom(aIdx)
            return null
        }
        val aIdx = popNextAtom()
        if (aIdx < 0) {
            finished = true
            return false
        }
        val atom = pureAtoms[aIdx]
        if (!propagatePureIntAtom(atom, lo, hi, ::tightenVar, arithmetic)) {
            refuted = true
            finished = true
            return true
        }
        if (atom.relation == PolynomialRelation.EQ &&
            !applyEquationDivisibility(atom, lo, hi, ::tightenVar, arithmetic)
        ) {
            refuted = true
            finished = true
            return true
        }
        if (queue.isEmpty() && deferred.isEmpty()) {
            finished = true
            return false
        }
        return null
    }

    fun drainTightened(): NonlinearIntegerRefutation {
        if (refuted) return NonlinearIntegerRefutation(infeasible = true)
        val tightenedLo = LinkedHashMap<Int, BigInt>()
        val tightenedHi = LinkedHashMap<Int, BigInt>()
        for (lv in 0 until localToVar.size) {
            arithmetic.step()
            val coord = localToVar[lv]
            val curLo = lo[lv]
            val curHi = hi[lv]
            val prevLo = emittedLo[lv]
            val prevHi = emittedHi[lv]
            if (curLo != null && (prevLo == null || curLo > prevLo)) {
                tightenedLo[coord] = curLo
                emittedLo[lv] = curLo
            }
            if (curHi != null && (prevHi == null || curHi < prevHi)) {
                tightenedHi[coord] = curHi
                emittedHi[lv] = curHi
            }
        }
        return NonlinearIntegerRefutation(
            infeasible = false,
            lower = tightenedLo,
            upper = tightenedHi,
        )
    }

    companion object {
        @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
        fun prepare(
            atoms: List<PolynomialAtom>,
            integerCoordinates: Set<Int>,
            condition: PolynomialCondition,
            arithmetic: PolynomialArithmetic,
        ): NonlinearIntegerRefuter {
            if (atoms.isEmpty() || integerCoordinates.isEmpty()) {
                return empty(infeasible = false, arithmetic = arithmetic)
            }
            val varToLocal = MutableIntIntMap()
            val localToVar = IntArrayList()
            fun localVar(coord: Int): Int {
                val existing = varToLocal.getOrDefault(coord, -1)
                if (existing >= 0) return existing
                val id = localToVar.size
                localToVar.add(coord)
                varToLocal.put(coord, id)
                return id
            }

            val pureAtoms = ArrayList<PureIntAtom>(atoms.size)
            for (rawAtom in atoms) {
                arithmetic.step()
                if (rawAtom.relation == PolynomialRelation.NE) {
                    val neAtom = preparePureIntDisequality(
                        rawAtom, integerCoordinates, ::localVar, arithmetic,
                    )
                    when (neAtom) {
                        PreparedDisequality.Infeasible -> return empty(infeasible = true, arithmetic = arithmetic)
                        PreparedDisequality.Skip -> continue
                        is PreparedDisequality.Keep -> pureAtoms.add(neAtom.atom)
                    }
                    continue
                }
                val atom = when (val step = tightenPureIntegerAtom(
                    rawAtom, integerCoordinates, arithmetic, INTEGER_INTERVAL_MAX_BITS,
                )) {
                    PureIntegerAtomTightening.Infeasible -> return empty(infeasible = true, arithmetic = arithmetic)
                    PureIntegerAtomTightening.Tautology -> continue
                    PureIntegerAtomTightening.Unchanged -> rawAtom
                    is PureIntegerAtomTightening.Tightened -> step.atom
                }
                val polyVars = atom.polynomial.variables
                var allInt = true
                for (v in polyVars) {
                    arithmetic.step()
                    if (v !in integerCoordinates) {
                        allInt = false
                        break
                    }
                }
                if (!allInt) continue
                var constant = BIG_ZERO
                val terms = ArrayList<PureIntTerm>(atom.polynomial.terms.size)
                var exact = true
                for (term in atom.polynomial.terms) {
                    arithmetic.step()
                    if (term.coefficient.den != BIG_ONE) {
                        exact = false
                        break
                    }
                    val c = term.coefficient.num
                    if (c.magnitudeBitLength() > INTEGER_INTERVAL_MAX_BITS) {
                        exact = false
                        break
                    }
                    if (term.monomial == Monomial.ONE) {
                        constant = c
                    } else if (!c.isZero()) {
                        val m = term.monomial
                        val vars = IntArray(m.variableCount)
                        val exps = IntArray(m.variableCount)
                        for (k in 0 until m.variableCount) {
                            vars[k] = localVar(m.variableAt(k))
                            exps[k] = m.degreeAt(k)
                        }
                        terms.add(PureIntTerm(vars, exps, c))
                    }
                }
                if (!exact) continue
                if (terms.isEmpty()) {
                    val holds = when (atom.relation) {
                        PolynomialRelation.EQ -> constant.isZero()
                        PolynomialRelation.GE -> constant.signum() >= 0
                        PolynomialRelation.GT -> constant.signum() > 0
                        PolynomialRelation.LE -> constant.signum() <= 0
                        PolynomialRelation.LT -> constant.signum() < 0
                        PolynomialRelation.NE -> true
                    }
                    if (!holds) return empty(infeasible = true, arithmetic = arithmetic)
                    continue
                }
                val activeVars = IntArray(polyVars.size) { localVar(polyVars[it]) }
                pureAtoms.add(PureIntAtom(constant, terms, atom.relation, activeVars))
            }

            val numVars = localToVar.size
            if (pureAtoms.isEmpty() || numVars == 0) {
                return empty(infeasible = false, arithmetic = arithmetic)
            }

            val lo = arrayOfNulls<BigInt>(numVars)
            val hi = arrayOfNulls<BigInt>(numVars)
            val emittedLo = arrayOfNulls<BigInt>(numVars)
            val emittedHi = arrayOfNulls<BigInt>(numVars)
            for (lv in 0 until numVars) {
                arithmetic.step()
                val coord = localToVar[lv]
                val l = condition.lower[coord]?.ceilInteger()
                val u = condition.upper[coord]?.floorInteger()
                if (l != null && u != null && l > u) return empty(infeasible = true, arithmetic = arithmetic)
                lo[lv] = l
                hi[lv] = u
                emittedLo[lv] = l
                emittedHi[lv] = u
            }

            val varToAtoms = Array(numVars) { IntArrayList() }
            for (aIdx in pureAtoms.indices) {
                for (v in pureAtoms[aIdx].activeVars) {
                    arithmetic.step()
                    varToAtoms[v].add(aIdx)
                }
            }

            return NonlinearIntegerRefuter(
                immediateInfeasible = false,
                localToVar = localToVar,
                pureAtoms = pureAtoms,
                lo = lo,
                hi = hi,
                emittedLo = emittedLo,
                emittedHi = emittedHi,
                varToAtoms = varToAtoms,
                arithmetic = arithmetic,
            )
        }

        private fun empty(infeasible: Boolean, arithmetic: PolynomialArithmetic) = NonlinearIntegerRefuter(
            immediateInfeasible = infeasible,
            localToVar = IntArrayList(0),
            pureAtoms = emptyList(),
            lo = emptyArray(),
            hi = emptyArray(),
            emittedLo = emptyArray(),
            emittedHi = emptyArray(),
            varToAtoms = emptyArray(),
            arithmetic = arithmetic,
        )
    }
}

// Runs exact nonlinear-integer refutation and bound tightening to fixpoint.
internal fun refuteAndTightenNonlinearIntegers(
    atoms: List<PolynomialAtom>,
    integerCoordinates: Set<Int>,
    condition: PolynomialCondition,
    arithmetic: PolynomialArithmetic,
): NonlinearIntegerRefutation {
    val refuter = NonlinearIntegerRefuter.prepare(atoms, integerCoordinates, condition, arithmetic)
    while (true) {
        val verdict = refuter.step()
        if (verdict != null) {
            return if (verdict) NonlinearIntegerRefutation(infeasible = true) else refuter.drainTightened()
        }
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
        for ((coord, bound) in cheap.lower) {
            val frac = BigFraction.of(bound, BIG_ONE)
            if (nextLo[coord]?.let { frac > it } != false) nextLo[coord] = frac
        }
        for ((coord, bound) in cheap.upper) {
            val frac = BigFraction.of(bound, BIG_ONE)
            if (nextHi[coord]?.let { frac < it } != false) nextHi[coord] = frac
        }
        PolynomialCondition(condition.bools, nextLo, nextHi)
    }
    return refuteFastIntegerCongruence(atoms, integerCoordinates, effectiveCondition, arithmetic)
}

@Suppress("ReturnCount")
private fun isMeaningfulBoundMove(old: BigInt?, next: BigInt, otherSide: BigInt?, lower: Boolean): Boolean {
    if (old == null) return true
    if (lower && old.signum() <= 0 && next.signum() > 0) return true
    if (!lower && old.signum() >= 0 && next.signum() < 0) return true
    if (otherSide != null) {
        val span = if (lower) otherSide - next else next - otherSide
        if (span.fitsLong() && span.toLongExact() <= INTEGER_INTERVAL_EXACT_SPAN) return true
    }
    val delta = if (lower) next - old else old - next
    val scale = old.abs() shr INTEGER_INTERVAL_REENQUEUE_SHIFT
    return delta > scale
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
private fun applyEquationDivisibility(
    atom: PureIntAtom,
    lo: Array<BigInt?>,
    hi: Array<BigInt?>,
    tightenVar: (Int, BigInt?, BigInt?) -> Int,
    arithmetic: PolynomialArithmetic,
): Boolean {
    val c = atom.constant
    val terms = atom.terms
    if (terms.size == 1 && terms[0].vars.size == 1) {
        // Univariate pure-power equation `a * v^e + c = 0`.
        val term = terms[0]
        val v = term.vars[0]
        val e = term.exps[0]
        val a = term.coeff
        if (!c.remainderOf(a.abs()).isZero()) return false
        val rhs = (-c) / a
        if (e == 1) {
            return tightenVar(v, rhs, rhs) >= 0
        }
        if (e <= INTEGER_ROOT_MAX_DEGREE) {
            val even = (e and 1) == 0
            if (even && rhs.signum() < 0) return false
            val mag = rhs.abs()
            val root = floorKthRoot(mag, e, arithmetic)
            if (powBounded(root, e, mag, arithmetic) != mag) return false
            if (!even) {
                val signed = if (rhs.signum() < 0) -root else root
                return tightenVar(v, signed, signed) >= 0
            }
            if (root.isZero()) return tightenVar(v, BIG_ZERO, BIG_ZERO) >= 0
            if (tightenVar(v, -root, root) < 0) return false
            val curLo = lo[v]
            val curHi = hi[v]
            if (curLo != null && curLo > -root && tightenVar(v, root, null) < 0) return false
            if (curHi != null && curHi < root && tightenVar(v, null, -root) < 0) return false
            return true
        }
    }
    if (c.isZero()) return true
    val absC = c.abs()
    val first = terms[0]
    for (k in first.vars.indices) {
        arithmetic.step()
        val v = first.vars[k]
        var minExp = first.exps[k]
        for (tIdx in 1 until terms.size) {
            val other = terms[tIdx]
            var foundExp = 0
            for (j in other.vars.indices) {
                if (other.vars[j] == v) {
                    foundExp = other.exps[j]
                    break
                }
            }
            if (foundExp < minExp) minExp = foundExp
            if (minExp == 0) break
        }
        if (minExp <= 0 || minExp > INTEGER_ROOT_MAX_DEGREE) continue
        // `v^minExp` divides every non-constant term, so `v != 0` and `v^minExp | c`.
        val maxMag = floorKthRoot(absC, minExp, arithmetic)
        if (tightenVar(v, -maxMag, maxMag) < 0) return false
        if (lo[v]?.isZero() == true && tightenVar(v, BIG_ONE, null) < 0) return false
        if (hi[v]?.isZero() == true && tightenVar(v, null, -BIG_ONE) < 0) return false
        val curLo = lo[v]
        val curHi = hi[v]
        if (curLo != null && curHi != null) {
            if (curLo == curHi) {
                if (curLo.isZero()) return false
                val p = powBounded(curLo.abs(), minExp, absC, arithmetic) ?: return false
                if (!absC.remainderOf(p).isZero()) return false
            } else {
                val span = curHi - curLo
                if (span.fitsLong() && span.toLongExact() <= INTEGER_DIVISOR_SCAN_SPAN) {
                    var firstValid: BigInt? = null
                    var lastValid: BigInt? = null
                    var d = curLo
                    while (d <= curHi) {
                        arithmetic.step()
                        if (!d.isZero()) {
                            val p = powBounded(d.abs(), minExp, absC, arithmetic)
                            if (p != null && absC.remainderOf(p).isZero()) {
                                if (firstValid == null) firstValid = d
                                lastValid = d
                            }
                        }
                        d += BIG_ONE
                    }
                    if (firstValid == null || lastValid == null) return false
                    if (tightenVar(v, firstValid, lastValid) < 0) return false
                }
            }
        }
    }
    return true
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
private fun propagatePureIntAtom(
    atom: PureIntAtom,
    lo: Array<BigInt?>,
    hi: Array<BigInt?>,
    tightenVar: (Int, BigInt?, BigInt?) -> Int,
    arithmetic: PolynomialArithmetic,
): Boolean {
    val m = atom.terms.size
    val termLo = arrayOfNulls<BigInt>(m)
    val termHi = arrayOfNulls<BigInt>(m)
    var sumLo = atom.constant
    var sumHi = atom.constant
    var infLo = 0
    var infHi = 0
    for (i in 0 until m) {
        arithmetic.step()
        val iv = evaluateTermInterval(atom.terms[i], lo, hi, arithmetic)
        termLo[i] = iv.lo
        termHi[i] = iv.hi
        if (iv.lo != null) {
            val next = sumLo + iv.lo
            if (next.magnitudeBitLength() <= INTEGER_INTERVAL_MAX_BITS) {
                sumLo = next
            } else {
                termLo[i] = null
                infLo++
            }
        } else {
            infLo++
        }
        if (iv.hi != null) {
            val next = sumHi + iv.hi
            if (next.magnitudeBitLength() <= INTEGER_INTERVAL_MAX_BITS) {
                sumHi = next
            } else {
                termHi[i] = null
                infHi++
            }
        } else {
            infHi++
        }
    }

    if (atom.relation == PolynomialRelation.NE) {
        return propagatePureIntDisequality(
            atom, termLo, termHi, sumLo, sumHi, infLo, infHi, lo, hi, tightenVar, arithmetic,
        )
    }

    val needGeZero = atom.relation == PolynomialRelation.EQ || atom.relation == PolynomialRelation.GE
    val needLeZero = atom.relation == PolynomialRelation.EQ || atom.relation == PolynomialRelation.LE
    if (needGeZero && infHi == 0 && sumHi.signum() < 0) return false
    if (needLeZero && infLo == 0 && sumLo.signum() > 0) return false

    for (i in 0 until m) {
        arithmetic.step()
        val curTermLo = termLo[i]
        val curTermHi = termHi[i]
        val restLo = when {
            infLo == 0 && curTermLo != null -> sumLo - curTermLo
            infLo == 1 && curTermLo == null -> sumLo
            else -> null
        }
        val restHi = when {
            infHi == 0 && curTermHi != null -> sumHi - curTermHi
            infHi == 1 && curTermHi == null -> sumHi
            else -> null
        }
        val reqTermLo = if (needGeZero && restHi != null) -restHi else null
        val reqTermHi = if (needLeZero && restLo != null) -restLo else null
        if (reqTermLo == null && reqTermHi == null) continue
        if (!tightenTermBackward(atom.terms[i], reqTermLo, reqTermHi, lo, hi, tightenVar, arithmetic)) {
            return false
        }
    }
    return true
}

private sealed interface PreparedDisequality {
    data object Skip : PreparedDisequality
    data object Infeasible : PreparedDisequality
    class Keep(val atom: PureIntAtom) : PreparedDisequality
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
private fun preparePureIntDisequality(
    rawAtom: PolynomialAtom,
    integerCoordinates: Set<Int>,
    localVar: (Int) -> Int,
    arithmetic: PolynomialArithmetic,
): PreparedDisequality {
    val polyVars = rawAtom.polynomial.variables
    for (v in polyVars) {
        arithmetic.step()
        if (v !in integerCoordinates) return PreparedDisequality.Skip
    }
    var lcm = BIG_ONE
    for (term in rawAtom.polynomial.terms) {
        arithmetic.step()
        val den = term.coefficient.den
        if (den != BIG_ONE) {
            val g = lcm.gcd(den)
            lcm = (lcm / g) * den
            if (lcm.magnitudeBitLength() > INTEGER_INTERVAL_MAX_BITS) return PreparedDisequality.Skip
        }
    }
    var constant = BIG_ZERO
    val rawTerms = ArrayList<Pair<Monomial, BigInt>>(rawAtom.polynomial.terms.size)
    for (term in rawAtom.polynomial.terms) {
        arithmetic.step()
        val scale = if (lcm == term.coefficient.den) BIG_ONE else lcm / term.coefficient.den
        val c = term.coefficient.num * scale
        if (c.magnitudeBitLength() > INTEGER_INTERVAL_MAX_BITS) return PreparedDisequality.Skip
        if (term.monomial == Monomial.ONE) {
            constant = c
        } else if (!c.isZero()) {
            rawTerms.add(term.monomial to c)
        }
    }
    if (rawTerms.isEmpty()) {
        return if (constant.isZero()) PreparedDisequality.Infeasible else PreparedDisequality.Skip
    }
    var content = BIG_ZERO
    for ((_, c) in rawTerms) {
        arithmetic.step()
        content = content.gcd(c.abs())
    }
    if (content > BIG_ONE && !constant.remainderOf(content).isZero()) {
        return PreparedDisequality.Skip
    }
    val reducedConstant = if (content > BIG_ONE) constant / content else constant
    val terms = ArrayList<PureIntTerm>(rawTerms.size)
    for ((m, c) in rawTerms) {
        arithmetic.step()
        val reducedCoeff = if (content > BIG_ONE) c / content else c
        val vars = IntArray(m.variableCount)
        val exps = IntArray(m.variableCount)
        for (k in 0 until m.variableCount) {
            vars[k] = localVar(m.variableAt(k))
            exps[k] = m.degreeAt(k)
        }
        terms.add(PureIntTerm(vars, exps, reducedCoeff))
    }
    val activeVars = IntArray(polyVars.size) { localVar(polyVars[it]) }
    return PreparedDisequality.Keep(PureIntAtom(reducedConstant, terms, PolynomialRelation.NE, activeVars))
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
private fun propagatePureIntDisequality(
    atom: PureIntAtom,
    termLo: Array<BigInt?>,
    termHi: Array<BigInt?>,
    sumLo: BigInt,
    sumHi: BigInt,
    infLo: Int,
    infHi: Int,
    lo: Array<BigInt?>,
    hi: Array<BigInt?>,
    tightenVar: (Int, BigInt?, BigInt?) -> Int,
    arithmetic: PolynomialArithmetic,
): Boolean {
    if (infLo == 0 && infHi == 0 && sumLo.isZero() && sumHi.isZero()) return false
    if ((infLo == 0 && sumLo.signum() > 0) || (infHi == 0 && sumHi.signum() < 0)) return true

    fun forbidValue(v: Int, value: BigInt): Boolean {
        val curLo = lo[v]
        val curHi = hi[v]
        if (curLo == value && curHi == value) return false
        if (curLo == value && tightenVar(v, value + BIG_ONE, null) < 0) return false
        if (curHi == value && tightenVar(v, null, value - BIG_ONE) < 0) return false
        return true
    }

    for (i in atom.terms.indices) {
        arithmetic.step()
        val curTermLo = termLo[i]
        val curTermHi = termHi[i]
        val restLo = when {
            infLo == 0 && curTermLo != null -> sumLo - curTermLo
            infLo == 1 && curTermLo == null -> sumLo
            else -> null
        }
        val restHi = when {
            infHi == 0 && curTermHi != null -> sumHi - curTermHi
            infHi == 1 && curTermHi == null -> sumHi
            else -> null
        }
        if (restLo == null || restHi == null || restLo != restHi) continue
        val term = atom.terms[i]
        if (restLo.isZero()) {
            for (v in term.vars) {
                if (!forbidValue(v, BIG_ZERO)) return false
            }
            continue
        }
        if (term.vars.size != 1) continue
        val a = term.coeff
        if (!restLo.remainderOf(a.abs()).isZero()) continue
        val rhs = (-restLo) / a
        val v = term.vars[0]
        val e = term.exps[0]
        if (e == 1) {
            if (!forbidValue(v, rhs)) return false
        } else if (e <= INTEGER_ROOT_MAX_DEGREE) {
            val even = (e and 1) == 0
            if (even) {
                if (rhs.signum() < 0) continue
                val r = floorKthRoot(rhs, e, arithmetic)
                if (powBounded(r, e, rhs, arithmetic) == rhs) {
                    if (!forbidValue(v, r) || !forbidValue(v, -r)) return false
                }
            } else {
                val mag = rhs.abs()
                val r = floorKthRoot(mag, e, arithmetic)
                if (powBounded(r, e, mag, arithmetic) == mag) {
                    val signed = if (rhs.signum() < 0) -r else r
                    if (!forbidValue(v, signed)) return false
                }
            }
        }
    }
    return true
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
private fun tightenTermBackward(
    term: PureIntTerm,
    reqTermLo: BigInt?,
    reqTermHi: BigInt?,
    lo: Array<BigInt?>,
    hi: Array<BigInt?>,
    tightenVar: (Int, BigInt?, BigInt?) -> Int,
    arithmetic: PolynomialArithmetic,
): Boolean {
    val a = term.coeff
    val mLo: BigInt?
    val mHi: BigInt?
    if (a.signum() > 0) {
        mLo = reqTermLo?.let { BigFraction.of(it, a).ceilInteger() }
        mHi = reqTermHi?.let { BigFraction.of(it, a).floorInteger() }
    } else {
        mLo = reqTermHi?.let { BigFraction.of(it, a).ceilInteger() }
        mHi = reqTermLo?.let { BigFraction.of(it, a).floorInteger() }
    }
    if (mLo != null && mHi != null && mLo > mHi) return false

    if (term.vars.size == 1) {
        val v = term.vars[0]
        val e = term.exps[0]
        if (e == 1) return tightenVar(v, mLo, mHi) >= 0
        if (e > INTEGER_ROOT_MAX_DEGREE) return true
        val even = (e and 1) == 0
        if (even) {
            if (mHi != null) {
                if (mHi.signum() < 0) return false
                val r = floorKthRoot(mHi, e, arithmetic)
                if (tightenVar(v, -r, r) < 0) return false
            }
            if (mLo != null && mLo.signum() > 0) {
                val r = ceilKthRoot(mLo, e, arithmetic)
                val curLo = lo[v]
                val curHi = hi[v]
                if (curLo != null && curLo > -r && tightenVar(v, r, null) < 0) return false
                if (curHi != null && curHi < r && tightenVar(v, null, -r) < 0) return false
            }
            return true
        }
        val nextLo = mLo?.let {
            if (it.signum() >= 0) ceilKthRoot(it, e, arithmetic) else -floorKthRoot(-it, e, arithmetic)
        }
        val nextHi = mHi?.let {
            if (it.signum() >= 0) floorKthRoot(it, e, arithmetic) else -ceilKthRoot(-it, e, arithmetic)
        }
        return tightenVar(v, nextLo, nextHi) >= 0
    }

    if (term.vars.size == 2 && term.exps[0] == 1 && term.exps[1] == 1) {
        val x = term.vars[0]
        val y = term.vars[1]
        if (!tightenProductFactor(x, y, mLo, mHi, lo, hi, tightenVar)) return false
        if (!tightenProductFactor(y, x, mLo, mHi, lo, hi, tightenVar)) return false
    }
    return true
}

@Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
private fun tightenProductFactor(
    target: Int,
    other: Int,
    mLo: BigInt?,
    mHi: BigInt?,
    lo: Array<BigInt?>,
    hi: Array<BigInt?>,
    tightenVar: (Int, BigInt?, BigInt?) -> Int,
): Boolean {
    val oLo = lo[other]
    val oHi = hi[other]
    // If `target * other >= 1` or `<= -1` and `other` is nonnegative/nonpositive, `other != 0` too.
    if ((mLo != null && mLo.signum() > 0) || (mHi != null && mHi.signum() < 0)) {
        if (oLo?.isZero() == true && tightenVar(other, BIG_ONE, null) < 0) return false
        if (oHi?.isZero() == true && tightenVar(other, null, -BIG_ONE) < 0) return false
    }
    val curOtherLo = lo[other]
    val curOtherHi = hi[other]
    return when {
        curOtherLo != null && curOtherLo.signum() > 0 ->
            tightenByPositiveFactor(target, curOtherLo, curOtherHi, mLo, mHi, tightenVar)
        curOtherHi != null && curOtherHi.signum() < 0 ->
            tightenByPositiveFactor(target, -curOtherHi, curOtherLo?.let { -it }, mHi?.let { -it }, mLo?.let { -it },
                tightenVar)
        else -> true
    }
}

@Suppress("LongParameterList")
private fun tightenByPositiveFactor(
    target: Int,
    posLo: BigInt,
    posHi: BigInt?,
    prodLo: BigInt?,
    prodHi: BigInt?,
    tightenVar: (Int, BigInt?, BigInt?) -> Int,
): Boolean {
    val nextLo: BigInt? = when {
        prodLo == null -> null
        prodLo.signum() > 0 -> if (posHi != null) BigFraction.of(prodLo, posHi).ceilInteger() else BIG_ONE
        prodLo.isZero() -> BIG_ZERO
        else -> BigFraction.of(prodLo, posLo).ceilInteger()
    }
    val nextHi: BigInt? = when {
        prodHi == null -> null
        prodHi.signum() < 0 -> if (posHi != null) BigFraction.of(prodHi, posHi).floorInteger() else -BIG_ONE
        prodHi.isZero() -> BIG_ZERO
        else -> BigFraction.of(prodHi, posLo).floorInteger()
    }
    return tightenVar(target, nextLo, nextHi) >= 0
}

private fun evaluateTermInterval(
    term: PureIntTerm,
    lo: Array<BigInt?>,
    hi: Array<BigInt?>,
    arithmetic: PolynomialArithmetic,
): IntInterval {
    var acc = powerInterval(IntInterval(lo[term.vars[0]], hi[term.vars[0]]), term.exps[0], arithmetic)
    for (k in 1 until term.vars.size) {
        if (acc.isZeroPoint) return acc
        val v = term.vars[k]
        val factor = powerInterval(IntInterval(lo[v], hi[v]), term.exps[k], arithmetic)
        acc = mulInterval(acc, factor, arithmetic)
    }
    return scaleInterval(term.coeff, acc)
}

private fun scaleInterval(coeff: BigInt, iv: IntInterval): IntInterval {
    if (coeff.isZero() || iv.isZeroPoint) return IntInterval(BIG_ZERO, BIG_ZERO)
    return if (coeff.signum() > 0) {
        clampInterval(iv.lo?.let { mulClamped(coeff, it) }, iv.hi?.let { mulClamped(coeff, it) })
    } else {
        clampInterval(iv.hi?.let { mulClamped(coeff, it) }, iv.lo?.let { mulClamped(coeff, it) })
    }
}

@Suppress("ReturnCount")
private fun powerInterval(iv: IntInterval, exp: Int, arithmetic: PolynomialArithmetic): IntInterval {
    if (exp == 1) return iv
    val even = (exp and 1) == 0
    if (even) {
        val l = iv.lo
        val u = iv.hi
        if (l != null && l.signum() >= 0) {
            return clampInterval(
                powClamped(l, exp, arithmetic),
                u?.let { powClamped(it, exp, arithmetic) },
            )
        }
        if (u != null && u.signum() <= 0) {
            return clampInterval(
                powClamped(-u, exp, arithmetic),
                l?.let { powClamped(-it, exp, arithmetic) },
            )
        }
        val maxAbs = if (l != null && u != null) maxOf(-l, u) else null
        return clampInterval(BIG_ZERO, maxAbs?.let { powClamped(it, exp, arithmetic) })
    }
    val nextLo = iv.lo?.let { powSignedClamped(it, exp, arithmetic) }
    val nextHi = iv.hi?.let { powSignedClamped(it, exp, arithmetic) }
    return clampInterval(nextLo, nextHi)
}

@Suppress("CyclomaticComplexMethod", "ReturnCount")
private fun mulInterval(a: IntInterval, b: IntInterval, arithmetic: PolynomialArithmetic): IntInterval {
    arithmetic.step()
    if (a.isZeroPoint || b.isZeroPoint) return IntInterval(BIG_ZERO, BIG_ZERO)
    val aLo = a.lo
    val aHi = a.hi
    val bLo = b.lo
    val bHi = b.hi
    if (aLo != null && aHi != null && bLo != null && bHi != null) {
        val p1 = mulClamped(aLo, bLo)
        val p2 = mulClamped(aLo, bHi)
        val p3 = mulClamped(aHi, bLo)
        val p4 = mulClamped(aHi, bHi)
        if (p1 == null || p2 == null || p3 == null || p4 == null) return IntInterval(null, null)
        return clampInterval(minOf(minOf(p1, p2), minOf(p3, p4)), maxOf(maxOf(p1, p2), maxOf(p3, p4)))
    }
    var resLo: BigInt? = null
    var resHi: BigInt? = null
    if (aLo != null && aHi != null && aLo.signum() >= 0) {
        if (bLo != null) resLo = mulClamped(if (bLo.signum() >= 0) aLo else aHi, bLo)
        if (bHi != null) resHi = mulClamped(if (bHi.signum() >= 0) aHi else aLo, bHi)
        return clampInterval(resLo, resHi)
    }
    if (aLo != null && aHi != null && aHi.signum() <= 0) {
        if (bHi != null) resLo = mulClamped(if (bHi.signum() >= 0) aLo else aHi, bHi)
        if (bLo != null) resHi = mulClamped(if (bLo.signum() >= 0) aHi else aLo, bLo)
        return clampInterval(resLo, resHi)
    }
    if (bLo != null && bHi != null && bLo.signum() >= 0) {
        if (aLo != null) resLo = mulClamped(if (aLo.signum() >= 0) bLo else bHi, aLo)
        if (aHi != null) resHi = mulClamped(if (aHi.signum() >= 0) bHi else bLo, aHi)
        return clampInterval(resLo, resHi)
    }
    if (bLo != null && bHi != null && bHi.signum() <= 0) {
        if (aHi != null) resLo = mulClamped(if (aHi.signum() >= 0) bLo else bHi, aHi)
        if (aLo != null) resHi = mulClamped(if (aLo.signum() >= 0) bHi else bLo, aLo)
        return clampInterval(resLo, resHi)
    }
    if (aLo != null && aLo.signum() >= 0) {
        if (bLo != null && bLo.signum() >= 0) resLo = mulClamped(aLo, bLo)
        if (bHi != null && bHi.signum() <= 0) resHi = mulClamped(aLo, bHi)
    }
    if (aHi != null && aHi.signum() <= 0) {
        if (bHi != null && bHi.signum() <= 0) resLo = mulClamped(aHi, bHi)
        if (bLo != null && bLo.signum() >= 0) resHi = mulClamped(aHi, bLo)
    }
    return clampInterval(resLo, resHi)
}

private fun clampInterval(lo: BigInt?, hi: BigInt?): IntInterval = IntInterval(
    lo = lo?.takeIf { it.magnitudeBitLength() <= INTEGER_INTERVAL_MAX_BITS },
    hi = hi?.takeIf { it.magnitudeBitLength() <= INTEGER_INTERVAL_MAX_BITS },
)

private fun mulClamped(a: BigInt, b: BigInt): BigInt? {
    if (a.isZero() || b.isZero()) return BIG_ZERO
    if (a.magnitudeBitLength() + b.magnitudeBitLength() - 1 > INTEGER_INTERVAL_MAX_BITS) return null
    val prod = a * b
    return prod.takeIf { it.magnitudeBitLength() <= INTEGER_INTERVAL_MAX_BITS }
}

@Suppress("ReturnCount")
private fun powClamped(base: BigInt, exp: Int, arithmetic: PolynomialArithmetic): BigInt? {
    if (base.isZero()) return BIG_ZERO
    if (base == BIG_ONE) return BIG_ONE
    if (exp == 1) return base.takeIf { it.magnitudeBitLength() <= INTEGER_INTERVAL_MAX_BITS }
    val minBits = (base.magnitudeBitLength() - 1).toLong() * exp + 1L
    if (minBits > INTEGER_INTERVAL_MAX_BITS.toLong()) return null
    var result = BIG_ONE
    var factor = base
    var e = exp
    while (e > 0) {
        arithmetic.step()
        if ((e and 1) != 0) {
            result = mulClamped(result, factor) ?: return null
        }
        e = e ushr 1
        if (e > 0) {
            factor = mulClamped(factor, factor) ?: return null
        }
    }
    return result
}

private fun powSignedClamped(base: BigInt, exp: Int, arithmetic: PolynomialArithmetic): BigInt? {
    val mag = powClamped(base.abs(), exp, arithmetic) ?: return null
    return if (base.signum() < 0 && (exp and 1) != 0) -mag else mag
}

// Returns `base^exp` when `<= limit`, or null if it exceeds `limit`.
@Suppress("ReturnCount")
private fun powBounded(base: BigInt, exp: Int, limit: BigInt, arithmetic: PolynomialArithmetic): BigInt? {
    if (base.isZero()) return BIG_ZERO
    if (base == BIG_ONE) return if (BIG_ONE <= limit) BIG_ONE else null
    if (exp == 1) return if (base <= limit) base else null
    var result = BIG_ONE
    var factor = base
    var e = exp
    while (e > 0) {
        arithmetic.step()
        if ((e and 1) != 0) {
            if (result > limit / factor) return null
            result *= factor
        }
        e = e ushr 1
        if (e > 0) {
            if (factor > limit / factor) return null
            factor *= factor
        }
    }
    return result
}

private fun floorKthRoot(n: BigInt, k: Int, arithmetic: PolynomialArithmetic): BigInt {
    if (n.isZero() || k <= 1) return n
    if (n == BIG_ONE) return BIG_ONE
    val rootBits = (n.magnitudeBitLength() + k - 1) / k
    var lo = BIG_ONE
    var hi = BIG_ONE shl rootBits
    while (lo + BIG_ONE < hi) {
        arithmetic.step()
        val mid = (lo + hi) shr 1
        if (powBounded(mid, k, n, arithmetic) != null) {
            lo = mid
        } else {
            hi = mid
        }
    }
    return lo
}

private fun ceilKthRoot(n: BigInt, k: Int, arithmetic: PolynomialArithmetic): BigInt {
    val r = floorKthRoot(n, k, arithmetic)
    val exact = powBounded(r, k, n, arithmetic)
    return if (exact != null && exact == n) r else r + BIG_ONE
}
