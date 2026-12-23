package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.klause.lowering.FloatingPointBits
import com.eignex.klause.lowering.FloatingPointFormat
import com.eignex.klause.lowering.RoundingModeValue
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.pipeline.SourceWitnessValidator
import com.eignex.klause.util.ExecutionControl
import kotlin.coroutines.cancellation.CancellationException

/** A source sort, independent of the scalar coordinates used to solve its encoding. */
sealed interface SmtSort {
    /** Boolean values. */
    data object Bool : SmtSort

    /** Unbounded mathematical integers. */
    data object Int : SmtSort

    /** Exact mathematical reals. */
    data object Real : SmtSort

    /** Fixed-width words. */
    data class BitVector(
        /** Positive number of bits. */
        val width: kotlin.Int,
    ) : SmtSort {
        init {
            require(width > 0)
        }
    }

    /** IEEE 754 floating-point values with [exponentBits] exponent bits and [significandBits] significand bits. */
    data class FloatingPoint(
        /** Exponent bit width (strictly greater than 1). */
        val exponentBits: kotlin.Int,
        /** Significand bit width including the hidden bit (strictly greater than 1). */
        val significandBits: kotlin.Int,
    ) : SmtSort {
        init {
            require(exponentBits > 1 && significandBits > 1)
        }
    }

    /** IEEE 754 rounding mode sort. */
    data object RoundingMode : SmtSort

    /** Extensional arrays. */
    data class Array(
        /** Index sort. */
        val index: SmtSort,
        /** Stored value sort. */
        val element: SmtSort,
    ) : SmtSort {
        override fun equals(other: Any?): kotlin.Boolean = other is Array && smtSortsEqual(this, other)
        override fun hashCode(): kotlin.Int = smtSortHashCode(this)
    }

    /** A named source sort and its sort arguments. */
    data class Uninterpreted(
        /** Source spelling of the sort constructor. */
        val name: String,
        /** Applied sort arguments. */
        val arguments: List<SmtSort> = emptyList(),
    ) : SmtSort {
        override fun equals(other: Any?): kotlin.Boolean = other is Uninterpreted && smtSortsEqual(this, other)
        override fun hashCode(): kotlin.Int = smtSortHashCode(this)
    }
}

/** An original declaration, including functions with nonempty [parameters]. */
data class SmtSourceDeclaration(
    /** Original source spelling. */
    val name: String,
    /** Function argument sorts; empty for constants. */
    val parameters: List<SmtSort>,
    /** Constant or function result sort. */
    val result: SmtSort,
)

/** A reconstructed value in the source language. Real terms retain certified SMT syntax. */
sealed interface SmtValue {
    /** Compare composite values through their source semantics; null withholds an unavailable comparison. */
    fun semanticEquals(other: SmtValue, values: SmtModelValues): kotlin.Boolean? = null

    /** A Boolean value. */
    data class Boolean(
        /** Mathematical truth value. */
        val value: kotlin.Boolean,
    ) : SmtValue

    /** An arbitrary-precision integer in decimal notation. */
    data class Integer(
        /** Exact signed decimal digits. */
        val value: String,
    ) : SmtValue

    /** An exact rational, algebraic or symbolic real term in SMT syntax. */
    data class Real(
        /** Certified exact SMT term. */
        val term: String,
    ) : SmtValue

    /** Most-significant bit first. */
    data class BitVector(
        /** Binary digits in most-significant-bit order. */
        val bits: String,
    ) : SmtValue {
        init {
            require(bits.isNotEmpty() && bits.all { it == '0' || it == '1' })
        }
    }

    /** An IEEE 754 floating-point value in `(fp sign exp sig)` form (MSB-first bit strings). */
    data class FloatingPoint(
        /** Sign bit (`true` for negative). */
        val sign: kotlin.Boolean,
        /** Exponent bits in most-significant-bit order (length `eb > 1`). */
        val exponentBits: String,
        /** Stored trailing significand bits in most-significant-bit order (length `sb - 1 >= 1`). */
        val significandBits: String,
    ) : SmtValue {
        init {
            require(exponentBits.length > 1 && exponentBits.all { it == '0' || it == '1' })
            require(significandBits.isNotEmpty() && significandBits.all { it == '0' || it == '1' })
        }
    }

    /** An IEEE 754 rounding mode constant (`RNE`, `RNA`, `RTP`, `RTN`, or `RTZ`). */
    data class RoundingMode(
        /** Short SMT-LIB rounding mode symbol. */
        val mode: String,
    ) : SmtValue {
        init {
            require(RoundingModeValue.fromName(mode) != null)
        }
    }

    /** A value of a free source sort. */
    data class Uninterpreted(
        /** Declared free sort. */
        val sort: SmtSort,
        /** Abstract model-domain symbol. */
        val identity: String,
    ) : SmtValue

    /** A finite function table with its value outside the table. */
    data class Function(
        /** Function argument sorts. */
        val parameters: List<SmtSort>,
        /** Argument tuples and their results. */
        val entries: List<Pair<List<SmtValue>, SmtValue>>,
        /** Result for tuples absent from [entries]. */
        val default: SmtValue,
    ) : SmtValue

    /** A constructor application for a composite source value. */
    data class Application(
        /** Source constructor symbol. */
        val constructor: String,
        /** Constructor field values. */
        val arguments: List<SmtValue>,
    ) : SmtValue {
        override fun equals(other: Any?): kotlin.Boolean {
            if (this === other) return true
            if (other !is Application) return false
            val left = ArrayDeque<SmtValue>()
            val right = ArrayDeque<SmtValue>()
            left.addLast(this)
            right.addLast(other)
            while (left.isNotEmpty()) {
                val a = left.removeLast()
                val b = right.removeLast()
                if (a === b) continue
                if (a is Application && b is Application) {
                    if (a.constructor != b.constructor || a.arguments.size != b.arguments.size) return false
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

        override fun hashCode(): Int {
            var result = 1
            val work = ArrayDeque<SmtValue>()
            work.addLast(this)
            while (work.isNotEmpty()) {
                when (val node = work.removeLast()) {
                    is Application -> {
                        result = 31 * result + node.constructor.hashCode()
                        result = 31 * result + node.arguments.size
                        for (i in node.arguments.lastIndex downTo 0) {
                            work.addLast(node.arguments[i])
                        }
                    }

                    else -> result = 31 * result + node.hashCode()
                }
            }
            return result
        }
    }

    /** A total extensional array represented by a default and finite updates. */
    data class Array(
        /** Index and element sorts. */
        val sort: SmtSort.Array,
        /** Value at indexes absent from [entries]. */
        val default: SmtValue,
        /** Finite updates in source store order. */
        val entries: List<Pair<SmtValue, SmtValue>>,
    ) : SmtValue {
        override fun semanticEquals(other: SmtValue, values: SmtModelValues): kotlin.Boolean? =
            if (other is Array) smtArraysEqual(this, other, values) else false
    }
}

/** Named access to retained coordinates and composed reconstruction bindings. */
interface SmtModelValues {
    /** Current solve or reconstruction allowance, shared by all source checks. */
    val cancellation: ExecutionControl get() = ExecutionControl.Never

    /** Charge and poll the current witness-check allowance, independent of admission. */
    fun checkpoint(units: Long = 1)

    /** Read a retained Boolean coordinate by its encoding name. */
    fun boolean(name: String): Boolean

    /** Read a retained integer coordinate as an exact decimal. */
    fun integer(name: String): String

    /** Read a retained real coordinate as a certified SMT term. */
    fun real(name: String): String

    /** Reconstruct another named source or encoding binding. */
    fun value(name: String): SmtValue

    /** Native certified real authority, or null when a callback supplies no exact representation. */
    fun exactReal(name: String): ExactRealValue? = (value(name) as? SmtValue.Real)?.let { exactReal(it) }

    /** Native authority for a reconstructed real, with exact rational syntax as a fallback. */
    fun exactReal(value: SmtValue.Real): ExactRealValue? = smtRationalValue(value.term, cancellation)

    /** Certified semantic equality; null withholds an undecided comparison. */
    fun equal(left: String, right: String): Boolean? = equal(value(left), value(right))

    /** Certified equality including reconstructed composite fields. */
    fun equal(left: SmtValue, right: SmtValue): Boolean? = smtValuesEqual(this, left, right)
}

internal interface SmtSortCardinalities {
    fun cardinality(sort: SmtSort, cap: Int): Int?
}

/** A source-owned recipe which never depends on a mutable compiler environment. */
fun interface SmtReconstruction {
    /** Reconstruct a value from one checked solver assignment. */
    fun reconstruct(values: SmtModelValues): SmtValue

    /** A scalar coordinate retained by name. */
    data class Scalar(
        /** Retained encoding coordinate name. */
        val name: String,
        /** Coordinate's scalar sort. */
        val sort: SmtSort,
    ) : SmtReconstruction {
        override fun reconstruct(values: SmtModelValues): SmtValue = when (sort) {
            SmtSort.Bool -> SmtValue.Boolean(values.boolean(name))
            SmtSort.Int -> SmtValue.Integer(values.integer(name))
            SmtSort.Real -> SmtValue.Real(values.real(name))
            else -> values.value(name)
        }
    }

    /** Boolean coordinates in least-significant-bit order. */
    data class Bits(
        /** Retained Boolean names in least-significant-bit order. */
        val names: List<String>,
    ) : SmtReconstruction {
        init {
            require(names.isNotEmpty())
        }
        override fun reconstruct(values: SmtModelValues): SmtValue = SmtValue.BitVector(
            names.asReversed().joinToString("") { if (values.boolean(it)) "1" else "0" },
        )
    }

    /** Packed IEEE 754 floating-point Boolean coordinates in least-significant-bit order. */
    data class FloatingPoint(
        /** Exponent bit width (`eb > 1`). */
        val exponentBits: Int,
        /** Significand bit width including the hidden bit (`sb > 1`). */
        val significandBits: Int,
        /** Retained Boolean names in least-significant-bit order (`eb + sb` bits). */
        val names: List<String>,
    ) : SmtReconstruction {
        init {
            require(exponentBits > 1 && significandBits > 1)
            require(names.size == exponentBits + significandBits)
        }
        override fun reconstruct(values: SmtModelValues): SmtValue {
            val bits = FloatingPointBits.fromLsbBooleanList(
                FloatingPointFormat(exponentBits, significandBits),
                names.map { values.boolean(it) },
            )
            val (_, expStr, sigStr) = bits.toMsbBitStrings()
            return SmtValue.FloatingPoint(bits.sign, expStr, sigStr)
        }
    }

    /** Three-bit rounding mode Boolean coordinates in least-significant-bit order. */
    data class RoundingMode(
        /** Three retained Boolean names in least-significant-bit order. */
        val names: List<String>,
    ) : SmtReconstruction {
        init {
            require(names.size == 3)
        }
        override fun reconstruct(values: SmtModelValues): SmtValue =
            SmtValue.RoundingMode(RoundingModeValue.fromLsbBits(names.map { values.boolean(it) }).shortName)
    }
}

/** An original declaration and its private encoding recipe. */
data class SmtSourceBinding(
    /** Original declaration being reconstructed. */
    val declaration: SmtSourceDeclaration,
    /** Owned encoding recipe. */
    val reconstruction: SmtReconstruction,
    /** Encoding identity, distinct for each instantiated source signature. */
    val key: String = declaration.name,
)

/** An original-source obligation with immutable captures, evaluated under each candidate's allowance. */
fun interface SmtSourceCheck {
    /** Return whether the original obligation holds for the reconstructed source values. */
    fun check(values: SmtModelValues): Boolean
}

/** A model containing only original declarations, in source order. */
data class SmtSourceModel(
    /** Original declarations paired with their values in source order. */
    val values: List<Pair<SmtSourceDeclaration, SmtValue>>,
)

/** The original typed source, retained through all encoding passes and solving. */
class SmtSourceSnapshot internal constructor(
    internal val typed: SmtTypedSource,
    internal val polymorphicModel: SmtPolymorphicModel? = null,
) {
    /** Original declarations, in source order. */
    val declarations: List<SmtSourceDeclaration> get() = typed.declarations.toList()
}

internal fun scalarSmtBindings(
    integers: Map<String, Int>,
    booleans: Map<String, Int>,
    reals: Map<String, Int>,
): List<SmtSourceBinding> = buildList {
    for ((sort, names) in listOf(SmtSort.Int to integers, SmtSort.Bool to booleans, SmtSort.Real to reals)) {
        for (name in names.keys) {
            add(SmtSourceBinding(SmtSourceDeclaration(name, emptyList(), sort),
                SmtReconstruction.Scalar(name, sort)))
        }
    }
}

internal fun <T> withSmtModelValues(
    problem: SmtLibProblem,
    boolean: (Int) -> Boolean,
    integer: (Int) -> String,
    real: (Int) -> String,
    cancellation: ExecutionControl,
    exactReal: ((Int) -> ExactRealValue?)? = null,
    action: (SmtModelValues, () -> Unit) -> T,
): T {
    fun checkpoint(units: Long = 1) {
        cancellation.charge(units)
        if (cancellation()) throw CancellationException("SMT model reconstruction interrupted")
    }
    val booleans = problem.encodingBoolVarNames.mapKeys {
        checkpoint()
        polynomialSymbol(it.key)
    }
    val integers = problem.encodingIntVarNames.mapKeys {
        checkpoint()
        polynomialSymbol(it.key)
    }
    val reals = problem.encodingRealVarNames.mapKeys {
        checkpoint()
        polynomialSymbol(it.key)
    }
    val recipes = problem.privateBindings.mapKeys { polynomialSymbol(it.key) }.toMutableMap()
    for (binding in problem.sourceBindings) recipes[polynomialSymbol(binding.key)] = binding.reconstruction
    val cache = HashMap<String, SmtValue>()
    val realAuthorities = HashMap<String, ExactRealValue>()
    val active = HashSet<String>()
    val sourceCancellation = cancellation
    val nativeReal = exactReal
    val values = object : SmtModelValues, SmtSortCardinalities {
        override fun cardinality(sort: SmtSort, cap: Int): Int? =
            problem.originalSource?.typed?.datatypes?.cardinality(sort, cap, sourceCancellation)
        override val cancellation: ExecutionControl = sourceCancellation
        override fun checkpoint(units: Long) {
            require(units >= 0)
            cancellation.charge(units)
            if (cancellation()) throw CancellationException("SMT model reconstruction interrupted")
        }
        override fun boolean(name: String): Boolean {
            checkpoint()
            return boolean(booleans.getValue(polynomialSymbol(name)))
        }
        override fun integer(name: String): String {
            checkpoint()
            return integer(integers.getValue(polynomialSymbol(name)))
        }
        override fun real(name: String): String {
            checkpoint()
            val id = reals.getValue(polynomialSymbol(name))
            val term = real(id)
            nativeReal?.invoke(id)?.let { realAuthorities[term] = it }
            return term
        }
        override fun exactReal(name: String): ExactRealValue? {
            checkpoint()
            val id = reals[polynomialSymbol(name)]
            if (id != null) nativeReal?.invoke(id)?.let { return it }
            return (value(name) as? SmtValue.Real)?.let { exactReal(it) }
        }
        override fun exactReal(value: SmtValue.Real): ExactRealValue? =
            realAuthorities[value.term] ?: smtRationalValue(value.term, cancellation)
        override fun value(name: String): SmtValue {
            checkpoint()
            val canonical = polynomialSymbol(name)
            cache[canonical]?.let { return it }
            check(active.add(canonical)) { "cyclic SMT reconstruction for '$name'" }
            val result = try {
                recipes[canonical]?.reconstruct(this) ?: when (canonical) {
                    in booleans -> SmtValue.Boolean(boolean(name))
                    in integers -> SmtValue.Integer(integer(name))
                    in reals -> SmtValue.Real(real(name))
                    else -> error("missing SMT reconstruction for '$name'")
                }
            } finally {
                active.remove(canonical)
            }
            cache[canonical] = result
            return result
        }
    }
    return action(values) { checkpoint() }
}

internal fun reconstructSmtModel(
    problem: SmtLibProblem,
    boolean: (Int) -> Boolean,
    integer: (Int) -> String,
    real: (Int) -> String,
    cancellation: ExecutionControl,
    exactReal: ((Int) -> ExactRealValue?)? = null,
): SmtSourceModel = withSmtModelValues(problem, boolean, integer, real, cancellation, exactReal) { values, checkpoint ->
    val model = SmtSourceModel(problem.sourceBindings.map { binding ->
        checkpoint()
        binding.declaration to values.value(binding.key)
    })
    checkSmtSource(problem, values, checkpoint)
    model
}

private fun checkSmtSource(problem: SmtLibProblem, values: SmtModelValues, checkpoint: () -> Unit) {
    for (check in problem.sourceChecks) {
        checkpoint()
        if (!check.check(values)) throw SmtSourceWitnessRejected()
    }
    checkpoint()
}

internal class SmtSourceWitnessRejected : IllegalArgumentException(
    "reconstructed SMT model failed original-source checking",
)

internal fun SmtLibProblem.withSourceWitnessValidation(): SmtLibProblem {
    if (sourceChecks.isEmpty()) return this
    val validator = SourceWitnessValidator { assignment, cancellation ->
        try {
            withSmtModelValues(this, assignment::boolValue, assignment::intValue,
                { assignment.smtRealValue(it, cancellation) },
                cancellation, { assignment.smtExactRealValue(it, cancellation) }) { values, checkpoint ->
                checkSmtSource(this, values, checkpoint)
            }
            SourceEvidenceCheck.Checked
        } catch (_: SmtSourceWitnessRejected) {
            SourceEvidenceCheck.Rejected("SMT reconstructed value violates its original source")
        } catch (_: SmtSourceCheckingUnavailable) {
            SourceEvidenceCheck.Unavailable("SMT original-source comparison is not certified")
        }
    }
    return copy(source = source.withWitnessValidator(validator))
}

/** Render a source sort using SMT-LIB syntax. */
fun SmtSort.toSmtLib(): String {
    val root = this
    return buildString {
        val work = ArrayDeque<Any>()
        work.addLast(root)
        while (work.isNotEmpty()) {
            when (val item = work.removeLast()) {
                is String -> append(item)
                SmtSort.Bool -> append("Bool")
                SmtSort.Int -> append("Int")
                SmtSort.Real -> append("Real")
                is SmtSort.BitVector -> append("(_ BitVec ${item.width})")
                is SmtSort.FloatingPoint -> append("(_ FloatingPoint ${item.exponentBits} ${item.significandBits})")
                SmtSort.RoundingMode -> append("RoundingMode")
                is SmtSort.Array -> {
                    append("(Array ")
                    work.addLast(")")
                    work.addLast(item.element)
                    work.addLast(" ")
                    work.addLast(item.index)
                }
                is SmtSort.Uninterpreted -> {
                    if (item.arguments.isEmpty()) append(item.name) else {
                        append('(').append(item.name)
                        work.addLast(")")
                        for (argument in item.arguments.asReversed()) {
                            work.addLast(argument)
                            work.addLast(" ")
                        }
                    }
                }
            }
        }
    }
}

/** Render one reconstructed value using SMT-LIB syntax. */
fun SmtValue.toSmtLib(): String {
    val root = this
    return buildString {
        val work = ArrayDeque<Any>()
        work.addLast(root)
        while (work.isNotEmpty()) {
            when (val item = work.removeLast()) {
                is String -> append(item)
                is SmtValue.Boolean -> append(item.value)
                is SmtValue.Integer ->
                    append(if (item.value.startsWith('-')) "(- ${item.value.drop(1)})" else item.value)
                is SmtValue.Real -> append(item.term)
                is SmtValue.BitVector -> append("#b${item.bits}")
                is SmtValue.FloatingPoint -> {
                    val signBit = if (item.sign) "1" else "0"
                    append("(fp #b$signBit #b${item.exponentBits} #b${item.significandBits})")
                }
                is SmtValue.RoundingMode -> append(item.mode)
                is SmtValue.Uninterpreted -> append("(as ${item.identity} ${item.sort.toSmtLib()})")
                is SmtValue.Application -> if (item.arguments.isEmpty()) append(item.constructor) else {
                    append('(').append(item.constructor)
                    work.addLast(")")
                    for (argument in item.arguments.asReversed()) {
                        work.addLast(argument)
                        work.addLast(" ")
                    }
                }
                is SmtValue.Array -> {
                    repeat(item.entries.size) { append("(store ") }
                    append("((as const ${item.sort.toSmtLib()}) ")
                    for ((index, value) in item.entries.asReversed()) {
                        work.addLast(")")
                        work.addLast(value)
                        work.addLast(" ")
                        work.addLast(index)
                        work.addLast(" ")
                    }
                    work.addLast(")")
                    work.addLast(item.default)
                }
                is SmtValue.Function -> error("a function value requires its declaration")
            }
        }
    }
}

/** Render original declarations without exposing private encoding names. */
fun SmtSourceModel.toSmtLib(): String = buildString {
    val usedNames = values.mapTo(HashSet()) { polynomialSymbol(it.first.name) }
    val pending = ArrayDeque<SmtValue>()
    for ((_, value) in values) pending.addLast(value)
    while (pending.isNotEmpty()) {
        val value = pending.removeLast()
        if (value is SmtValue.Function) {
            pending.addLast(value.default)
            for ((arguments, result) in value.entries) {
                pending.addLast(result)
                for (argument in arguments) pending.addLast(argument)
            }
        } else {
            val expressions = ArrayDeque<SExpr>()
            for (expression in SExprReader(value.toSmtLib()).readAll()) expressions.addLast(expression)
            while (expressions.isNotEmpty()) {
                when (val expression = expressions.removeLast()) {
                    is SExpr.Atom -> usedNames += polynomialSymbol(expression.text)
                    is SExpr.SList -> for (item in expression.items) expressions.addLast(item)
                }
            }
        }
    }
    var nextFormal = 0
    fun formal(): String {
        var name: String
        do {
            name = ".klause.argument.${nextFormal++}"
        } while (!usedNames.add(name))
        return name
    }
    append("(\n")
    for ((declaration, value) in values) {
        val formals = declaration.parameters.map { formal() }
        append("  (define-fun ${declaration.name} (")
        declaration.parameters.forEachIndexed { index, sort ->
            if (index > 0) append(' ')
            append("(${formals[index]} ${sort.toSmtLib()})")
        }
        append(") ${declaration.result.toSmtLib()} ")
        if (value is SmtValue.Function) {
            for ((arguments, result) in value.entries) {
                append("(ite ")
                if (arguments.isEmpty()) append("true")
                val conjunction = arguments.size > 1
                if (conjunction) append("(and ")
                for ((index, argument) in arguments.withIndex()) {
                    if (index > 0) append(' ')
                    append("(= ${formals[index]} ${argument.toSmtLib()})")
                }
                if (conjunction) append(')')
                append(" ${result.toSmtLib()} ")
            }
            append(value.default.toSmtLib())
            repeat(value.entries.size) { append(')') }
        } else append(value.toSmtLib())
        append(")\n")
    }
    append(')')
}
