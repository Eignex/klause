package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.BitVectorCircuit
import com.eignex.klause.lowering.BitVectorGates
import com.eignex.klause.lowering.FloatingPointBits
import com.eignex.klause.lowering.FloatingPointCircuit
import com.eignex.klause.lowering.FloatingPointFormat
import com.eignex.klause.lowering.FloatingPointMath
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.lowering.RoundingModeValue
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal data class SmtBitVectorReduction(
    val commands: List<SExpr>,
    val bitNames: Map<String, List<String>>,
    val checks: List<SmtBitVectorCheck> = emptyList(),
    val fpRecipes: Map<String, SmtReconstruction> = emptyMap(),
    val fpPrivateBindings: Map<String, SmtReconstruction> = emptyMap(),
    val fpChecks: List<SmtFloatingPointCheck> = emptyList(),
)

internal fun reduceSmtBitVectors(commands: List<SExpr>, cancellation: ExecutionControl): SmtBitVectorReduction =
    SmtBitVectorReducer(commands, cancellation).reduce()

internal fun lowerSmtBitVectors(source: SmtReduction, cancellation: ExecutionControl): SmtReduction {
    val lowered = reduceSmtBitVectors(source.commands, cancellation)
    val recipes = lowered.bitNames.mapValues { SmtReconstruction.Bits(it.value) }
        .mapKeys { polynomialSymbol(it.key) } + lowered.fpRecipes
    val bindings = source.bindings.map { binding ->
        val recipe = recipes[polynomialSymbol(binding.key)]
        if (recipe == null) binding else binding.copy(reconstruction = recipe)
    }
    return source.copy(commands = lowered.commands, bindings = bindings,
        privateBindings = source.privateBindings + recipes + lowered.fpPrivateBindings,
        checks = source.checks + lowered.checks.map { check ->
            SmtSourceCheck { values -> check.check(values::boolean, values::integer, values::checkpoint) }
        } + lowered.fpChecks.map { check ->
            SmtSourceCheck { values -> check.check(values) }
        })
}

private class SmtBitVectorReducer(private val source: List<SExpr>, private val cancellation: ExecutionControl) {
    private sealed interface Type {
        data class Bits(val width: Int) : Type
        data class FloatingPoint(val eb: Int, val sb: Int) : Type
        data object RoundingMode : Type
        data class Scalar(val name: String) : Type
    }

    private sealed interface Value {
        val type: Type
        data class Bits(val bits: List<SExpr>, val domains: List<SExpr> = emptyList()) : Value {
            override val type = Type.Bits(bits.size)
        }
        data class FloatingPoint(
            val eb: Int,
            val sb: Int,
            val bits: List<SExpr>,
            val domains: List<SExpr> = emptyList(),
        ) : Value {
            override val type = Type.FloatingPoint(eb, sb)
        }
        data class RoundingMode(val bits: List<SExpr>, val domains: List<SExpr> = emptyList()) : Value {
            override val type = Type.RoundingMode
        }
        data class Scalar(
            val expression: SExpr, override val type: Type.Scalar,
        ) : Value
    }

    private data class Macro(
        val parameters: List<Pair<String, Type>>,
        val result: Type,
        val body: SExpr,
        val values: Map<String, Value>,
        val macros: Map<String, Macro>,
    )

    private data class Environment(val values: Map<String, Value>, val macros: Map<String, Macro>)

    private sealed interface Frame {
        data class Eval(val expression: SExpr, val environment: Environment, val activation: SExpr? = null) : Frame
        data class Combine(val expression: SExpr.SList, val count: Int, val activation: SExpr?) : Frame
        data class IteCondition(
            val expression: SExpr.SList, val environment: Environment, val activation: SExpr?,
        ) : Frame
        data class BindLet(
            val names: List<String>, val body: SExpr, val environment: Environment, val activation: SExpr?,
        ) : Frame
        data class Call(val macro: Macro, val count: Int, val activation: SExpr?) : Frame
        data class Check(val expected: Type) : Frame
        data class Retain(val arguments: List<Value>) : Frame
    }

    private data class WordOpKey(val operator: String, val operands: List<List<SExpr>>)

    private val boolType = Type.Scalar("Bool")
    private val intType = Type.Scalar("Int")
    private val realType = Type.Scalar("Real")
    private val values = LinkedHashMap<String, Value>()
    private val macros = LinkedHashMap<String, Macro>()
    private val output = ArrayList<SExpr>()
    private val bitNames = LinkedHashMap<String, List<String>>()
    private val fpRecipes = LinkedHashMap<String, SmtReconstruction>()
    private val fpPrivateBindings = LinkedHashMap<String, SmtReconstruction>()
    private val fpChecks = ArrayList<SmtFloatingPointCheck>()
    private val fpMinMaxZeroBools = HashMap<String, SExpr.Atom>()
    private val fpToRealSpecials = HashMap<String, SExpr.Atom>()
    private data class FpToBvTableKey(val signed: Boolean, val eb: Int, val sb: Int, val width: Int)
    private data class FpToBvCall(val rmBits: List<SExpr>, val fpBits: List<SExpr>, val unspecBits: List<SExpr>)
    private val fpToBvCalls = LinkedHashMap<FpToBvTableKey, ArrayList<FpToBvCall>>()
    private val reserved = HashSet<String>()
    private var hasLog = false
    private var nextName = 0
    private val checks = ArrayList<SmtBitVectorCheck>()
    private val gateCache = HashMap<SExpr, SExpr>()
    private val negated = HashMap<SExpr, SExpr>()
    private val wordOpCache = HashMap<WordOpKey, Value>()
    private val zero = atom("false")
    private val one = atom("true")
    private val gates = object : BitVectorGates<SExpr> {
        override val zero get() = this@SmtBitVectorReducer.zero
        override val one get() = this@SmtBitVectorReducer.one
        override fun step() {
            chargeEncodingWork(1)
        }
        override fun not(value: SExpr): SExpr = checked {
            when (value) {
                zero -> one
                one -> zero
                else -> negated[value] ?: if (head(value) == "not") {
                    (value as SExpr.SList).items[1]
                } else {
                    gate("not", value).also { result -> negated[result] = value }
                }
            }
        }
        override fun and(left: SExpr, right: SExpr): SExpr = checked {
            when {
                left == zero || right == zero || isComplement(left, right) -> zero
                left == one -> right
                right == one || left == right -> left
                else -> commutativeGate("and", left, right)
            }
        }
        override fun or(left: SExpr, right: SExpr): SExpr = checked {
            when {
                left == one || right == one || isComplement(left, right) -> one
                left == zero -> right
                right == zero || left == right -> left
                else -> commutativeGate("or", left, right)
            }
        }
        override fun xor(left: SExpr, right: SExpr): SExpr = checked {
            when {
                left == right -> zero
                isComplement(left, right) -> one
                left == zero -> right
                right == zero -> left
                left == one -> not(right)
                right == one -> not(left)
                else -> commutativeGate("xor", left, right)
            }
        }
        override fun ite(condition: SExpr, yes: SExpr, no: SExpr): SExpr = checked {
            when {
                condition == one -> yes
                condition == zero -> no
                yes == no -> yes
                yes == one && no == zero -> condition
                yes == zero && no == one -> not(condition)
                else -> gate("ite", condition, yes, no)
            }
        }
    }
    private val circuit = BitVectorCircuit(gates)
    private val fpCircuit = FloatingPointCircuit(circuit, gates)

    fun reduce(): SmtBitVectorReduction {
        val pending = ArrayDeque<SExpr>()
        pending.addAll(source)
        var active = false
        while (pending.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1)
            when (val expression = pending.removeLast()) {
                is SExpr.Atom -> {
                    val symbol = polynomialSymbol(expression.text)
                    reserved.add(symbol)
                    if (symbol == "log") hasLog = true
                    if (symbol == "BitVec" || expression.text.startsWith("#b") ||
                        expression.text.startsWith("#x") || isFloatingPointToken(symbol)
                    ) active = true
                }
                is SExpr.SList -> {
                    pending.addAll(expression.items)
                    if (head(expression) == "_" && (expression.items.getOrNull(1) as? SExpr.Atom)
                            ?.text?.let(::polynomialSymbol)?.let {
                                it.startsWith("bv") || it in FP_INDEXED_TOKENS
                            } == true
                    ) active = true
                }
            }
        }
        if (!active) return SmtBitVectorReduction(source, emptyMap())
        for (expression in source) {
            cancellation.polynomialSourceCheckpoint(1)
            val command = expression as? SExpr.SList ?: smtUnsupported("expected SMT command")
            when (head(command)) {
                "declare-const" -> declaration(command, false)
                "declare-fun" -> declaration(command, true)
                "define-fun" -> definition(command, false)
                "define-const" -> definition(command, true)
                "assert", "minimize", "maximize" -> {
                    if (command.items.size != 2) smtUnsupported("malformed SMT expression command")
                    val value = evaluate(command.items[1], Environment(values.toMap(), macros.toMap()))
                    output.add(form(head(command)!!, scalar(value)))
                }
                "check-sat-assuming" -> {
                    val assumptions = command.items.getOrNull(1) as? SExpr.SList
                        ?: smtUnsupported("malformed check-sat-assuming")
                    val environment = Environment(values.toMap(), macros.toMap())
                    val reduced = assumptions.items.map { scalar(evaluate(it, environment)) }
                    output.add(form("check-sat-assuming", SExpr.SList(reduced)))
                }
                else -> output.add(command)
            }
        }
        for ((key, calls) in fpToBvCalls) {
            val tableKey = smtFpToBvTableKey(key.signed, key.eb, key.sb, key.width)
            fpPrivateBindings[tableKey] = SmtFpToBvTableReconstruction(
                eb = key.eb,
                sb = key.sb,
                entries = calls.map { call ->
                    SmtFpToBvTableEntry(
                        rmBitNames = call.rmBits.map(::symbol),
                        fpBitNames = call.fpBits.map(::symbol),
                        unspecBitNames = call.unspecBits.map(::symbol),
                    )
                },
                width = key.width,
            )
        }
        return SmtBitVectorReduction(
            commands = output.toList(),
            bitNames = bitNames.toMap(),
            checks = checks.toList(),
            fpRecipes = fpRecipes.toMap(),
            fpPrivateBindings = fpPrivateBindings.toMap(),
            fpChecks = fpChecks.toList(),
        )
    }

    private fun declaration(command: SExpr.SList, function: Boolean) {
        val name = symbol(command.items.getOrNull(1))
        val key = polynomialSymbol(name)
        if (values.containsKey(key) || macros.containsKey(key)) smtUnsupported("duplicate declaration '$name'")
        val sortNode = command.items.getOrNull(if (function) 3 else 2) ?: smtUnsupported("missing declaration sort")
        if (function) {
            val parameters = command.items.getOrNull(2) as? SExpr.SList ?: smtUnsupported("missing parameter sorts")
            if (parameters.items.isNotEmpty()) {
                smtUnsupported("uninterpreted functions must be reduced before bitvectors")
            }
        }
        val type = type(sortNode)
        values[key] = when (type) {
            is Type.Bits -> {
                val names = ArrayList<String>()
                val bits = ArrayList<SExpr>()
                repeat(type.width) {
                    val bit = fresh("Bool")
                    names.add(bit.text)
                    bits.add(bit)
                }
                bitNames[name] = names
                Value.Bits(bits)
            }
            is Type.FloatingPoint -> {
                val width = type.eb + type.sb
                val names = ArrayList<String>(width)
                val bits = ArrayList<SExpr>(width)
                repeat(width) {
                    val bit = fresh("Bool")
                    names.add(bit.text)
                    bits.add(bit)
                }
                output.add(form("assert", fpCircuit.isValidCanonicalFp(type.eb, type.sb, bits)))
                fpRecipes[key] = SmtReconstruction.FloatingPoint(type.eb, type.sb, names)
                Value.FloatingPoint(type.eb, type.sb, bits)
            }
            Type.RoundingMode -> {
                val names = ArrayList<String>(3)
                val bits = ArrayList<SExpr>(3)
                repeat(3) {
                    val bit = fresh("Bool")
                    names.add(bit.text)
                    bits.add(bit)
                }
                output.add(form("assert", fpCircuit.isValidRoundingMode(bits)))
                fpRecipes[key] = SmtReconstruction.RoundingMode(names)
                Value.RoundingMode(bits)
            }
            is Type.Scalar -> {
                output.add(command)
                Value.Scalar(atom(name), type)
            }
        }
    }

    private fun definition(command: SExpr.SList, constant: Boolean) {
        val name = polynomialSymbol(symbol(command.items.getOrNull(1)))
        if (values.containsKey(name) || macros.containsKey(name)) smtUnsupported("duplicate definition '$name'")
        val parameters = if (constant) emptyList() else {
            val parameters = command.items.getOrNull(2) as? SExpr.SList ?: smtUnsupported("missing parameters")
            parameters.items.map { parameter ->
                val pair = parameter as? SExpr.SList ?: smtUnsupported("malformed parameter")
                if (pair.items.size != 2) smtUnsupported("malformed parameter")
                polynomialSymbol(symbol(pair.items[0])) to type(pair.items[1])
            }
        }
        if (parameters.map { it.first }.toSet().size != parameters.size) smtUnsupported("duplicate parameter")
        val result = type(command.items.getOrNull(if (constant) 2 else 3) ?: smtUnsupported("missing result sort"))
        val body = command.items.getOrNull(if (constant) 3 else 4) ?: smtUnsupported("missing definition body")
        macros[name] = Macro(parameters, result, body, values.toMap(), macros.toMap())
    }

    private fun evaluate(root: SExpr, environment: Environment): Value {
        val work = ArrayDeque<Frame>()
        val results = ArrayList<Value>()
        work.addLast(Frame.Eval(root, environment))
        while (work.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1)
            when (val frame = work.removeLast()) {
                is Frame.Check -> requireType(results.last(), frame.expected)
                is Frame.Retain -> results[results.lastIndex] = retainDomains(results.last(), frame.arguments, true)
                is Frame.BindLet -> {
                    val args = take(results, frame.names.size)
                    val bindings = frame.environment.values + frame.names.zip(args)
                    work.addLast(Frame.Retain(args))
                    work.addLast(Frame.Eval(frame.body, frame.environment.copy(values = bindings), frame.activation))
                }
                is Frame.Call -> {
                    val arguments = take(results, frame.count)
                    val macro = frame.macro
                    for (i in arguments.indices) requireType(arguments[i], macro.parameters[i].second)
                    val bindings = macro.values + macro.parameters.map { it.first }.zip(arguments)
                    work.addLast(Frame.Check(macro.result))
                    work.addLast(Frame.Retain(arguments))
                    work.addLast(Frame.Eval(macro.body, Environment(bindings, macro.macros), frame.activation))
                }
                is Frame.IteCondition -> {
                    val condition = results.removeAt(results.lastIndex)
                    requireType(condition, boolType)
                    val observed = observeScalar(condition, frame.activation)
                    val condExpr = scalar(observed)
                    val whenTrue = activate(frame.activation, condExpr)
                    val whenFalse = activate(frame.activation, gates.not(condExpr))
                    results.add(observed)
                    work.addLast(Frame.Combine(frame.expression, 3, frame.activation))
                    work.addLast(Frame.Eval(frame.expression.items[3], frame.environment, whenFalse))
                    work.addLast(Frame.Eval(frame.expression.items[2], frame.environment, whenTrue))
                }
                is Frame.Combine -> {
                    val arguments = take(results, frame.count)
                    val result = combine(frame.expression, arguments, frame.activation)
                    val retained = if (head(frame.expression) == "ite" && result !is Value.Scalar) {
                        val branches = arguments.drop(1).map { retainDomains(bool(one), listOf(it), false) }
                        retainDomains(result, listOf(Value.Scalar(form("ite", scalar(arguments[0]),
                            scalar(branches[0]), scalar(branches[1])), boolType)), true)
                    } else retainDomains(result, arguments, false)
                    results.add(retained)
                }
                is Frame.Eval -> {
                    when (val expression = frame.expression) {
                        is SExpr.Atom -> {
                            val text = expression.text
                            val key = polynomialSymbol(expression.text)
                            val bound = frame.environment.values[key]
                            val macro = frame.environment.macros[key]
                            when {
                                text in setOf("true", "false") || text.startsWith("#b") ||
                                    text.startsWith("#x") || text.firstOrNull()?.isDigit() == true ->
                                    results.add(literal(expression))
                                bound != null -> results.add(bound)
                                macro != null && macro.parameters.isEmpty() -> {
                                    work.addLast(Frame.Check(macro.result))
                                    val macroEnv = Environment(macro.values, macro.macros)
                                    work.addLast(Frame.Eval(macro.body, macroEnv, frame.activation))
                                }
                                else -> results.add(literal(expression))
                            }
                        }
                        is SExpr.SList -> {
                            val qualified = expression.items.firstOrNull() as? SExpr.SList
                            if (qualified != null && head(qualified) == "as") {
                                if (qualified.items.size != 3) smtUnsupported("malformed qualified identifier")
                                val identifier = qualified.items[1]
                                if (identifier is SExpr.SList && head(identifier) != "_") {
                                    smtUnsupported("qualification requires an identifier")
                                }
                                work.addLast(Frame.Check(type(qualified.items[2])))
                                val normalized = SExpr.SList(listOf(identifier) + expression.items.drop(1))
                                work.addLast(Frame.Eval(normalized, frame.environment, frame.activation))
                                continue
                            }
                            val operator = head(expression)
                            when {
                                operator == "let" -> {
                                    val bindings = expression.items.getOrNull(1) as? SExpr.SList
                                        ?: smtUnsupported("malformed let")
                                    val pairs = bindings.items.map {
                                        it as? SExpr.SList ?: smtUnsupported("malformed let binding")
                                    }
                                    val names = pairs.map { polynomialSymbol(symbol(it.items.getOrNull(0))) }
                                    if (names.toSet().size != names.size || expression.items.size != 3) {
                                        smtUnsupported("malformed let")
                                    }
                                    work.addLast(
                                        Frame.BindLet(names, expression.items[2], frame.environment, frame.activation),
                                    )
                                    for (pair in pairs.asReversed()) {
                                        if (pair.items.size != 2) smtUnsupported("malformed let binding")
                                        work.addLast(Frame.Eval(pair.items[1], frame.environment, frame.activation))
                                    }
                                }
                                operator == "!" -> work.addLast(Frame.Eval(expression.items.getOrNull(1)
                                    ?: smtUnsupported("malformed annotation"), frame.environment, frame.activation))
                                operator == "as" -> {
                                    if (expression.items.size != 3) smtUnsupported("malformed qualified identifier")
                                    val identifier = expression.items[1]
                                    if (identifier is SExpr.SList && head(identifier) != "_") {
                                        smtUnsupported("qualification requires an identifier")
                                    }
                                    work.addLast(Frame.Check(type(expression.items[2])))
                                    work.addLast(Frame.Eval(identifier, frame.environment, frame.activation))
                                }
                                frame.environment.macros.containsKey(operator) -> {
                                    val macro = frame.environment.macros.getValue(operator!!)
                                    if (expression.items.size - 1 != macro.parameters.size) {
                                        smtUnsupported("wrong helper arity")
                                    }
                                    work.addLast(Frame.Call(macro, macro.parameters.size, frame.activation))
                                    for (arg in expression.items.drop(1).asReversed()) {
                                        work.addLast(Frame.Eval(arg, frame.environment, frame.activation))
                                    }
                                }
                                operator == "ite" && hasLog && expression.items.size == 4 -> {
                                    work.addLast(Frame.IteCondition(expression, frame.environment, frame.activation))
                                    work.addLast(Frame.Eval(expression.items[1], frame.environment, frame.activation))
                                }
                                operator == "_" -> results.add(indexedLiteral(expression))
                                else -> {
                                    val args = expression.items.drop(1)
                                    work.addLast(Frame.Combine(expression, args.size, frame.activation))
                                    for (arg in args.asReversed()) {
                                        work.addLast(Frame.Eval(arg, frame.environment, frame.activation))
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        return results.single()
    }

    private fun combine(expression: SExpr.SList, arguments: List<Value>, activation: SExpr?): Value {
        val indexed = expression.items.firstOrNull() as? SExpr.SList
        if (indexed != null && head(indexed) == "as") {
            if (indexed.items.size != 3) smtUnsupported("malformed qualified identifier")
            val identifier = indexed.items[1]
            if (identifier is SExpr.SList && head(identifier) != "_") {
                smtUnsupported("qualification requires an identifier")
            }
            val result = combine(SExpr.SList(listOf(identifier) + expression.items.drop(1)), arguments, activation)
            requireType(result, type(indexed.items[2]))
            return result
        }
        if (indexed != null) return indexedOperation(indexed, arguments, activation)
        val operator = head(expression) ?: smtUnsupported("missing operator")
        if (operator.startsWith("bv") || operator in setOf("concat", "ubv_to_int", "sbv_to_int", "bv2nat", "bv2int")) {
            return bitVectorOperation(operator, arguments)
        }
        if (operator == "fp" || operator.startsWith("fp.")) {
            return floatingPointOperation(operator, arguments)
        }
        if (operator in setOf("=", "distinct") && arguments.any { it !is Value.Scalar }) {
            if (arguments.size < 2) smtUnsupported("equality requires at least two arguments")
            return when (val first = arguments[0]) {
                is Value.Bits -> {
                    val bits = arguments.map(::bits)
                    if (bits.any { it.size != first.bits.size }) smtUnsupported("bitvector width mismatch")
                    val cacheKey = if (bits.size == 2) {
                        WordOpKey(operator, canonicalOperands(operator, bits))
                    } else null
                    if (cacheKey != null) {
                        wordOpCache[cacheKey]?.let { cached ->
                            chargeEncodingWork(1)
                            return cached
                        }
                    }
                    val comparisons = ArrayList<SExpr>()
                    if (operator == "=") {
                        for (i in 1 until bits.size) comparisons.add(equalBits(bits[i - 1], bits[i]))
                    } else {
                        for (i in bits.indices) {
                            for (j in i + 1 until bits.size) {
                                comparisons.add(gates.not(equalBits(bits[i], bits[j])))
                            }
                        }
                    }
                    val result = bool(comparisons.fold(one, gates::and))
                    record(operator, emptyList(), arguments, result)
                    if (cacheKey != null) wordOpCache[cacheKey] = result
                    result
                }
                is Value.FloatingPoint -> {
                    val fps = arguments.map { fpValue(it, first.eb, first.sb) }
                    val comparisons = ArrayList<SExpr>()
                    if (operator == "=") {
                        for (i in 1 until fps.size) comparisons.add(equalBits(fps[i - 1].bits, fps[i].bits))
                    } else {
                        for (i in fps.indices) {
                            for (j in i + 1 until fps.size) {
                                comparisons.add(gates.not(equalBits(fps[i].bits, fps[j].bits)))
                            }
                        }
                    }
                    val result = bool(comparisons.fold(one, gates::and))
                    recordFp(operator, emptyList(), arguments, result)
                    result
                }
                is Value.RoundingMode -> {
                    val rms = arguments.map(::rmBits)
                    val comparisons = ArrayList<SExpr>()
                    if (operator == "=") {
                        for (i in 1 until rms.size) comparisons.add(equalBits(rms[i - 1], rms[i]))
                    } else {
                        for (i in rms.indices) {
                            for (j in i + 1 until rms.size) {
                                comparisons.add(gates.not(equalBits(rms[i], rms[j])))
                            }
                        }
                    }
                    val result = bool(comparisons.fold(one, gates::and))
                    recordFp(operator, emptyList(), arguments, result)
                    result
                }
                is Value.Scalar -> smtUnsupported("incompatible equality sorts")
            }
        }
        if (operator == "ite" && arguments.any { it !is Value.Scalar }) {
            arity(arguments, 3)
            requireType(arguments[0], boolType)
            val condition = observeScalar(arguments[0], activation)
            val observedArguments = listOf(condition) + arguments.drop(1)
            return when (val yes = arguments[1]) {
                is Value.Bits -> {
                    if (bits(arguments[2]).size != yes.bits.size) smtUnsupported("bitvector width mismatch")
                    val result = Value.Bits(circuit.ite(scalar(condition), yes.bits, bits(arguments[2])))
                    record(operator, emptyList(), observedArguments, result)
                    result
                }
                is Value.FloatingPoint -> {
                    val no = fpValue(arguments[2], yes.eb, yes.sb)
                    val result = Value.FloatingPoint(yes.eb, yes.sb, circuit.ite(scalar(condition), yes.bits, no.bits))
                    recordFp(operator, emptyList(), observedArguments, result)
                    result
                }
                is Value.RoundingMode -> {
                    val no = rmBits(arguments[2])
                    val result = Value.RoundingMode(circuit.ite(scalar(condition), yes.bits, no))
                    recordFp(operator, emptyList(), observedArguments, result)
                    result
                }
                is Value.Scalar -> smtUnsupported("incompatible ite branch sorts")
            }
        }
        val args = arguments.map(::scalar)
        val resultType = when (operator) {
            "and", "or", "not", "xor", "=>", "=", "distinct", "<", "<=", ">", ">=", "is_int" -> boolType
            "to_int", "div", "mod", "abs", "ubv_to_int", "sbv_to_int" -> intType
            "to_real", "/", "exp", "log", "sin", "cos" -> realType
            "ite" -> if (arguments.drop(1).any { it.type == realType }) realType
            else arguments.getOrNull(1)?.type as? Type.Scalar ?: smtUnsupported("malformed ite")
            else -> if (arguments.any { it.type == realType }) realType else intType
        }
        return Value.Scalar(form(operator, *args.toTypedArray()), resultType)
    }

    private fun bitVectorOperation(operator: String, arguments: List<Value>): Value {
        if (operator in setOf("ubv_to_int", "sbv_to_int", "bv2nat", "bv2int")) {
            arity(arguments, 1)
            val result = observeScalar(
                Value.Scalar(integerValue(bits(arguments[0]), operator == "sbv_to_int"), intType),
                activation = null,
            )
            record(operator, emptyList(), arguments, result)
            return result
        }
        val operands = arguments.map(::bits)
        val unary = operator in setOf("bvnot", "bvneg", "bvnego", "bvredor", "bvredand")
        val associative = operator in setOf("bvand", "bvor", "bvxor", "bvadd", "bvmul")
        if (unary) arity(arguments, 1) else if (associative) {
            if (arguments.size < 2) smtUnsupported("'$operator' requires at least two operands")
        } else arity(arguments, 2)
        val left = operands[0]
        val right = operands.getOrNull(1) ?: left
        if (operator != "concat" && operands.any { it.size != left.size }) smtUnsupported("bitvector width mismatch")
        val cacheKey = WordOpKey(operator, canonicalOperands(operator, operands))
        wordOpCache[cacheKey]?.let { cached ->
            chargeEncodingWork(1)
            return cached
        }
        val result = when (operator) {
            "concat" -> {
                checkWidth(left.size.toLong() + right.size)
                circuit.concat(left, right)
            }
            "bvnot" -> circuit.not(left)
            "bvneg" -> circuit.negate(left)
            "bvand" -> operands.reduce(circuit::and)
            "bvor" -> operands.reduce(circuit::or)
            "bvxor" -> operands.reduce(circuit::xor)
            "bvnand" -> circuit.not(circuit.and(left, right))
            "bvnor" -> circuit.not(circuit.or(left, right))
            "bvxnor" -> circuit.not(circuit.xor(left, right))
            "bvadd" -> operands.reduce(circuit::add)
            "bvsub" -> circuit.subtract(left, right)
            "bvmul" -> operands.reduce(circuit::multiply)
            "bvudiv" -> circuit.unsignedDivRem(left, right).first
            "bvurem" -> circuit.unsignedDivRem(left, right).second
            "bvsdiv" -> circuit.signedDivide(left, right)
            "bvsrem" -> circuit.signedRemainder(left, right)
            "bvsmod" -> circuit.signedModulo(left, right)
            "bvshl" -> circuit.shiftLeft(left, right)
            "bvlshr" -> circuit.logicalShiftRight(left, right)
            "bvashr" -> circuit.arithmeticShiftRight(left, right)
            "bvcomp" -> listOf(circuit.equal(left, right))
            "bvredor" -> listOf(left.fold(zero, gates::or))
            "bvredand" -> listOf(left.fold(one, gates::and))
            else -> {
                val result = bool(when (operator) {
                    "bvult" -> circuit.unsignedLess(left, right)
                    "bvule" -> gates.not(circuit.unsignedLess(right, left))
                    "bvugt" -> circuit.unsignedLess(right, left)
                    "bvuge" -> gates.not(circuit.unsignedLess(left, right))
                    "bvslt" -> circuit.signedLess(left, right)
                    "bvsle" -> gates.not(circuit.signedLess(right, left))
                    "bvsgt" -> circuit.signedLess(right, left)
                    "bvsge" -> gates.not(circuit.signedLess(left, right))
                    "bvnego" -> circuit.negateOverflow(left)
                    "bvuaddo" -> circuit.unsignedAddOverflow(left, right)
                    "bvsaddo" -> circuit.signedAddOverflow(left, right)
                    "bvusubo" -> circuit.unsignedSubtractOverflow(left, right)
                    "bvssubo" -> circuit.signedSubtractOverflow(left, right)
                    "bvsdivo" -> circuit.signedDivideOverflow(left, right)
                    "bvumulo" -> circuit.unsignedMultiplyOverflow(left, right)
                    "bvsmulo" -> circuit.signedMultiplyOverflow(left, right)
                    else -> smtUnsupported("unknown bitvector operator '$operator'")
                })
                record(operator, emptyList(), arguments, result)
                wordOpCache[cacheKey] = result
                return result
            }
        }
        return Value.Bits(result).also {
            record(operator, emptyList(), arguments, it)
            wordOpCache[cacheKey] = it
        }
    }

    private fun indexedOperation(indexed: SExpr.SList, arguments: List<Value>, activation: SExpr?): Value {
        if (head(indexed) != "_") smtUnsupported("malformed indexed operator")
        val operator = polynomialSymbol(symbol(indexed.items.getOrNull(1)))
        val rawIndices = indexed.items.drop(2)
        if (operator in setOf("to_fp", "to_fp_unsigned", "fp.to_ubv", "fp.to_sbv")) {
            return indexedFloatingPointOperation(operator, rawIndices.map(::index), arguments, activation)
        }
        arity(arguments, 1)
        if (operator == "divisible") {
            requireType(arguments[0], intType)
            return Value.Scalar(SExpr.SList(listOf(indexed, scalar(arguments[0]))), boolType)
        }
        val rotation = operator == "rotate_left" || operator == "rotate_right"
        val indices = if (rotation) {
            if (rawIndices.size != 1) smtUnsupported("invalid rotation index")
            val text = symbol(rawIndices[0])
            if (text.isEmpty() || text.any { it !in '0'..'9' }) smtUnsupported("invalid rotation index")
            listOf((parseBigInt(text) % bigIntOf(bits(arguments[0]).size)).toLongExact().toInt())
        } else rawIndices.map(::index)
        if (operator == "int_to_bv" || operator == "int2bv") {
            if (indices.size != 1 || indices[0] == 0) smtUnsupported("invalid int_to_bv width")
            requireType(arguments[0], intType)
            checkWidth(indices[0].toLong())
            val argument = observeScalar(arguments[0], activation)
            val bits = ArrayList<SExpr>()
            repeat(indices[0]) { bits.add(fresh("Bool")) }
            val modulus = atom((BIG_ONE shl indices[0]).toString())
            val quotient = fresh("Int")
            output.add(form("assert", form("=", scalar(argument),
                form("+", integerValue(bits, false), form("*", modulus, quotient)))))
            return Value.Bits(bits).also { record(operator, indices, listOf(argument), it) }
        }
        val value = bits(arguments[0])
        return Value.Bits(when (operator) {
            "extract" -> {
                if (indices.size != 2 || indices[0] >= value.size || indices[1] > indices[0]) {
                    smtUnsupported("invalid extract indices")
                }
                circuit.extract(value, indices[0], indices[1])
            }
            "zero_extend", "sign_extend" -> {
                if (indices.size != 1) smtUnsupported("invalid extension indices")
                checkWidth(value.size.toLong() + indices[0])
                circuit.extend(value, indices[0], operator == "sign_extend")
            }
            "repeat" -> {
                if (indices.size != 1 || indices[0] == 0) smtUnsupported("invalid repeat count")
                checkWidth(value.size.toLong() * indices[0])
                circuit.repeat(value, indices[0])
            }
            "rotate_left", "rotate_right" -> {
                if (indices.size != 1) smtUnsupported("invalid rotation index")
                circuit.rotate(value, indices[0], operator == "rotate_right")
            }
            else -> smtUnsupported("unknown indexed bitvector operator '$operator'")
        }).also { record(operator, indices, arguments, it) }
    }

    private fun integerValue(bits: List<SExpr>, signed: Boolean): SExpr {
        chargeEncodingWork(bits.size.toLong() * (bits.size + 1L) / 2)
        val summands = bits.mapIndexedNotNull { i, bit ->
            cancellation.polynomialSourceCheckpoint(1)
            if (bit == zero) return@mapIndexedNotNull null
            val weight = atom((BIG_ONE shl i).toString())
            val term = if (bit == one) weight else form("*", weight, form("ite", bit, atom("1"), atom("0")))
            if (signed && i == bits.lastIndex) form("-", term) else term
        }
        return when (summands.size) {
            0 -> atom("0")
            1 -> summands[0]
            else -> form("+", *summands.toTypedArray())
        }
    }

    private fun literal(expression: SExpr.Atom): Value {
        val text = expression.text
        if (text.startsWith("#b")) {
            val digits = text.drop(2)
            if (digits.isEmpty() || digits.any { it != '0' && it != '1' }) {
                smtUnsupported("invalid binary bitvector literal")
            }
            checkWidth(digits.length.toLong())
            return Value.Bits(digits.reversed().map { if (it == '1') one else zero })
        }
        if (text.startsWith("#x")) {
            val digits = text.drop(2)
            if (digits.isEmpty() || digits.any { it !in '0'..'9' && it !in 'a'..'f' && it !in 'A'..'F' }) {
                smtUnsupported("invalid hexadecimal bitvector literal")
            }
            checkWidth(digits.length.toLong() * 4)
            return Value.Bits(digits.reversed().flatMap { digit ->
                List(4) { if (digit.digitToInt(16) and (1 shl it) != 0) one else zero }
            })
        }
        val rm = RoundingModeValue.fromName(polynomialSymbol(text))
        if (rm != null) {
            return Value.RoundingMode(fpCircuit.roundingModeConst(rm))
        }
        val type = when {
            text == "true" || text == "false" -> boolType
            text.toBigIntOrNull() != null -> intType
            text.contains('.') -> realType
            text == "pi" -> realType
            else -> smtUnsupported("undeclared symbol '$text'")
        }
        return Value.Scalar(expression, type)
    }

    private fun indexedLiteral(expression: SExpr.SList): Value {
        val op = polynomialSymbol(symbol(expression.items.getOrNull(1)))
        if (op in setOf("+zero", "-zero", "+oo", "-oo", "NaN")) {
            if (expression.items.size != 4) smtUnsupported("invalid indexed floating-point constant")
            val eb = index(expression.items[2])
            val sb = index(expression.items[3])
            checkFpFormat(eb, sb)
            val bits = when (op) {
                "+zero" -> fpCircuit.zeroConst(eb, sb, negative = false)
                "-zero" -> fpCircuit.zeroConst(eb, sb, negative = true)
                "+oo" -> fpCircuit.infConst(eb, sb, negative = false)
                "-oo" -> fpCircuit.infConst(eb, sb, negative = true)
                else -> fpCircuit.canonicalNan(eb, sb)
            }
            return Value.FloatingPoint(eb, sb, bits)
        }
        if (expression.items.size != 3) smtUnsupported("invalid indexed bitvector literal")
        val numeral = op
        if (!numeral.startsWith("bv")) smtUnsupported("unknown indexed constant")
        val digits = numeral.drop(2)
        if (digits.isEmpty() || digits.any { it !in '0'..'9' }) smtUnsupported("invalid bitvector numeral")
        val width = index(expression.items[2])
        checkWidth(width.toLong())
        var value = parseBigInt(digits)
        if (value.magnitudeBitLength() > width) smtUnsupported("bitvector numeral exceeds its declared width")
        val two = bigIntOf(2)
        val bits = ArrayList<SExpr>()
        repeat(width) {
            cancellation.polynomialSourceCheckpoint(1)
            val bit = if (value % two == BIG_ZERO) zero else one
            value /= two
            bits.add(bit)
        }
        return Value.Bits(bits)
    }

    private fun type(expression: SExpr): Type = when (expression) {
        is SExpr.Atom -> when (val name = polynomialSymbol(expression.text)) {
            "RoundingMode" -> Type.RoundingMode
            "Float16" -> Type.FloatingPoint(5, 11)
            "Float32" -> Type.FloatingPoint(8, 24)
            "Float64" -> Type.FloatingPoint(11, 53)
            "Float128" -> Type.FloatingPoint(15, 113)
            else -> Type.Scalar(name)
        }
        is SExpr.SList -> {
            if (head(expression) != "_") smtUnsupported("non-scalar sort must be reduced before bitvectors")
            val sortName = polynomialSymbol(symbol(expression.items.getOrNull(1)))
            when (sortName) {
                "BitVec" -> {
                    if (expression.items.size != 3) smtUnsupported("invalid BitVec sort")
                    val width = index(expression.items[2])
                    checkWidth(width.toLong())
                    Type.Bits(width)
                }
                "FloatingPoint" -> {
                    if (expression.items.size != 4) smtUnsupported("invalid FloatingPoint sort")
                    val eb = index(expression.items[2])
                    val sb = index(expression.items[3])
                    checkFpFormat(eb, sb)
                    Type.FloatingPoint(eb, sb)
                }
                else -> smtUnsupported("non-scalar sort must be reduced before bitvectors")
            }
        }
    }

    private fun equalBits(left: List<SExpr>, right: List<SExpr>): SExpr {
        if (left == right) {
            chargeEncodingWork(1)
            return one
        }
        return circuit.equal(left, right)
    }

    private fun commutativeGate(operator: String, left: SExpr, right: SExpr): SExpr =
        if (left is SExpr.Atom && right is SExpr.Atom && left.text > right.text) gate(operator, right, left)
        else gate(operator, left, right)

    private fun isComplement(left: SExpr, right: SExpr): Boolean =
        negated[left] == right || negated[right] == left

    private fun canonicalOperands(operator: String, operands: List<List<SExpr>>): List<List<SExpr>> {
        if (operands.size != 2 || operator !in COMMUTATIVE_BINARY_OPS) return operands
        return if (compareWords(operands[0], operands[1]) > 0) listOf(operands[1], operands[0]) else operands
    }

    private fun compareWords(left: List<SExpr>, right: List<SExpr>): Int {
        val sizeCompare = left.size.compareTo(right.size)
        if (sizeCompare != 0) return sizeCompare
        for (i in left.indices) {
            val a = left[i]
            val b = right[i]
            if (a == b) continue
            if (a is SExpr.Atom && b is SExpr.Atom) return a.text.compareTo(b.text)
            return a.hashCode().compareTo(b.hashCode())
        }
        return 0
    }

    private fun gate(operator: String, vararg arguments: SExpr): SExpr {
        cancellation.polynomialSourceCheckpoint(1)
        val expression = form(operator, *arguments)
        return gateCache.getOrPut(expression) {
            val result = fresh("Bool")
            output.add(form("assert", form("=", result, expression)))
            result
        }
    }

    private fun checked(operation: () -> SExpr): SExpr {
        chargeEncodingWork(1)
        return operation()
    }

    private fun chargeEncodingWork(units: Long) {
        cancellation.polynomialSourceCheckpoint(units)
    }

    private fun retainDomains(value: Value, arguments: List<Value>, includeScalars: Boolean): Value {
        val domains = arguments.flatMap { argument ->
            when (argument) {
                is Value.Bits -> argument.domains
                is Value.FloatingPoint -> argument.domains
                is Value.RoundingMode -> argument.domains
                is Value.Scalar ->
                    if (includeScalars && containsLog(argument.expression)) listOf(argument.expression) else emptyList()
            }
        }
        if (domains.isEmpty()) return value
        return when (value) {
            is Value.Bits -> value.copy(domains = value.domains + domains)
            is Value.FloatingPoint -> value.copy(domains = value.domains + domains)
            is Value.RoundingMode -> value.copy(domains = value.domains + domains)
            is Value.Scalar -> {
                val bindings = domains.map { expression -> SExpr.SList(listOf(atom(freshName()), expression)) }
                value.copy(expression = form("let", SExpr.SList(bindings), value.expression))
            }
        }
    }

    private fun activate(parent: SExpr?, condition: SExpr): SExpr? {
        if (!hasLog) return null
        if (parent == zero || condition == zero) return zero
        if (parent == null) return if (condition == one) null else condition
        if (condition == one) return parent
        return gates.and(parent, condition)
    }

    private fun assertGuarded(assertion: SExpr, activation: SExpr?) {
        output.add(form("assert", if (activation == null) assertion else form("ite", activation, assertion, one)))
    }

    private fun containsLog(expression: SExpr): Boolean {
        val pending = ArrayDeque<SExpr>()
        pending.addLast(expression)
        while (pending.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1)
            when (val node = pending.removeLast()) {
                is SExpr.Atom -> Unit
                is SExpr.SList -> {
                    val first = node.items.firstOrNull()
                    if (head(node) == "log" ||
                        (first is SExpr.SList && head(first) == "as" &&
                            (first.items.getOrNull(1) as? SExpr.Atom)?.text?.let(::polynomialSymbol) == "log")
                    ) return true
                    pending.addAll(node.items)
                }
            }
        }
        return false
    }

    private fun observeScalar(value: Value, activation: SExpr?): Value.Scalar {
        val scalar = value as? Value.Scalar ?: smtUnsupported("expected scalar observation")
        if (scalar.expression is SExpr.Atom &&
            (scalar.type == boolType ||
                (scalar.expression.text.toBigIntOrNull() == null && scalar.expression.text != "pi"))
        ) return scalar
        val name = fresh(scalar.type.name)
        val equality = form("=", name, scalar.expression)
        if (containsLog(scalar.expression)) assertGuarded(equality, activation)
        else output.add(form("assert", equality))
        return Value.Scalar(name, scalar.type)
    }

    private fun record(operator: String, indices: List<Int>, arguments: List<Value>, result: Value) {
        fun coordinate(value: Value): SmtBitVectorCoordinate = when (value) {
            is Value.Bits -> SmtBitVectorCoordinate.Bits(value.bits.map { symbol(it) })
            is Value.Scalar -> if (value.type == boolType) SmtBitVectorCoordinate.Boolean(symbol(value.expression))
            else SmtBitVectorCoordinate.Integer(symbol(value.expression))
            is Value.FloatingPoint, is Value.RoundingMode -> smtUnsupported("unexpected floating-point coordinate")
        }
        checks.add(SmtBitVectorCheck(operator, indices, arguments.map(::coordinate), coordinate(result)))
    }

    private fun recordFp(
        operator: String,
        indices: List<Int>,
        arguments: List<Value>,
        result: Value,
        extraBools: List<SExpr> = emptyList(),
        activation: SExpr? = null,
    ) {
        fun coordinate(value: Value): SmtFpCoordinate = when (value) {
            is Value.Bits -> SmtFpCoordinate.Bits(value.bits.map { symbol(it) })
            is Value.FloatingPoint -> SmtFpCoordinate.Fp(value.eb, value.sb, value.bits.map { symbol(it) })
            is Value.RoundingMode -> SmtFpCoordinate.Rm(value.bits.map { symbol(it) })
            is Value.Scalar -> when (value.type) {
                boolType -> SmtFpCoordinate.Bool(symbol(value.expression))
                realType -> SmtFpCoordinate.Real(symbol(value.expression))
                else -> smtUnsupported("unexpected scalar floating-point coordinate")
            }
        }
        fpChecks.add(
            SmtFloatingPointCheck(
                operator = operator,
                indices = indices,
                arguments = arguments.map(::coordinate),
                result = coordinate(result),
                extraBools = extraBools.map { symbol(it) },
                activationBool = activation?.let { symbol(it) },
            ),
        )
    }

    private fun floatingPointOperation(operator: String, arguments: List<Value>): Value {
        if (operator == "fp") {
            arity(arguments, 3)
            val sign = bits(arguments[0])
            val exp = bits(arguments[1])
            val sig = bits(arguments[2])
            if (sign.size != 1 || exp.size < 2 || sig.isEmpty()) smtUnsupported("invalid fp constructor widths")
            val eb = exp.size
            val sb = sig.size + 1
            checkFpFormat(eb, sb)
            val res = Value.FloatingPoint(eb, sb, fpCircuit.constructFp(sign[0], exp, sig))
            recordFp("fp", emptyList(), arguments, res)
            return res
        }
        when (operator) {
            "fp.abs", "fp.neg" -> {
                arity(arguments, 1)
                val x = fpValue(arguments[0])
                val outBits = if (operator == "fp.abs") fpCircuit.abs(x.eb, x.sb, x.bits)
                else fpCircuit.neg(x.eb, x.sb, x.bits)
                val res = Value.FloatingPoint(x.eb, x.sb, outBits)
                recordFp(operator, emptyList(), arguments, res)
                return res
            }
            "fp.isNormal", "fp.isSubnormal", "fp.isZero", "fp.isInfinite",
            "fp.isNaN", "fp.isNegative", "fp.isPositive" -> {
                arity(arguments, 1)
                val x = fpValue(arguments[0])
                val c = fpCircuit.classify(x.eb, x.sb, x.bits)
                val bit = when (operator) {
                    "fp.isNormal" -> c.isNormal
                    "fp.isSubnormal" -> c.isSubnormal
                    "fp.isZero" -> c.isZero
                    "fp.isInfinite" -> c.isInf
                    "fp.isNaN" -> c.isNaN
                    "fp.isNegative" -> c.isNegative
                    else -> c.isPositive
                }
                val res = bool(bit)
                recordFp(operator, emptyList(), arguments, res)
                return res
            }
            "fp.eq", "fp.leq", "fp.lt", "fp.geq", "fp.gt" -> {
                if (arguments.size < 2) smtUnsupported("'$operator' requires at least two operands")
                val first = fpValue(arguments[0])
                val fps = arguments.map { fpValue(it, first.eb, first.sb) }
                val cmps = (1 until fps.size).map { i ->
                    when (operator) {
                        "fp.eq" -> fpCircuit.fpEq(first.eb, first.sb, fps[i - 1].bits, fps[i].bits)
                        "fp.leq" -> fpCircuit.fpLeq(first.eb, first.sb, fps[i - 1].bits, fps[i].bits)
                        "fp.lt" -> fpCircuit.fpLt(first.eb, first.sb, fps[i - 1].bits, fps[i].bits)
                        "fp.geq" -> fpCircuit.fpGeq(first.eb, first.sb, fps[i - 1].bits, fps[i].bits)
                        else -> fpCircuit.fpGt(first.eb, first.sb, fps[i - 1].bits, fps[i].bits)
                    }
                }
                val res = bool(cmps.fold(one, gates::and))
                recordFp(operator, emptyList(), arguments, res)
                return res
            }
            "fp.min", "fp.max" -> {
                arity(arguments, 2)
                val a = fpValue(arguments[0])
                val b = fpValue(arguments[1], a.eb, a.sb)
                val pn = fpMinMaxZeroBool(operator == "fp.min", a.eb, a.sb, posNeg = true)
                val np = fpMinMaxZeroBool(operator == "fp.min", a.eb, a.sb, posNeg = false)
                val outBits = if (operator == "fp.min") {
                    fpCircuit.fpMin(a.eb, a.sb, a.bits, b.bits, pn, np)
                } else {
                    fpCircuit.fpMax(a.eb, a.sb, a.bits, b.bits, pn, np)
                }
                val res = Value.FloatingPoint(a.eb, a.sb, outBits)
                recordFp(operator, emptyList(), arguments, res, extraBools = listOf(pn, np))
                return res
            }
            "fp.rem" -> {
                arity(arguments, 2)
                val a = fpValue(arguments[0])
                val b = fpValue(arguments[1], a.eb, a.sb)
                val res = Value.FloatingPoint(a.eb, a.sb, fpCircuit.rem(a.eb, a.sb, a.bits, b.bits))
                recordFp(operator, emptyList(), arguments, res)
                return res
            }
            "fp.sqrt", "fp.roundToIntegral" -> {
                arity(arguments, 2)
                val rm = rmBits(arguments[0])
                val x = fpValue(arguments[1])
                val outBits = if (operator == "fp.sqrt") fpCircuit.sqrt(x.eb, x.sb, rm, x.bits)
                else fpCircuit.roundToIntegral(x.eb, x.sb, rm, x.bits)
                val res = Value.FloatingPoint(x.eb, x.sb, outBits)
                recordFp(operator, emptyList(), arguments, res)
                return res
            }
            "fp.add", "fp.sub", "fp.mul", "fp.div" -> {
                arity(arguments, 3)
                val rm = rmBits(arguments[0])
                val a = fpValue(arguments[1])
                val b = fpValue(arguments[2], a.eb, a.sb)
                val outBits = when (operator) {
                    "fp.add" -> fpCircuit.add(a.eb, a.sb, rm, a.bits, b.bits)
                    "fp.sub" -> fpCircuit.sub(a.eb, a.sb, rm, a.bits, b.bits)
                    "fp.mul" -> fpCircuit.mul(a.eb, a.sb, rm, a.bits, b.bits)
                    else -> fpCircuit.div(a.eb, a.sb, rm, a.bits, b.bits)
                }
                val res = Value.FloatingPoint(a.eb, a.sb, outBits)
                recordFp(operator, emptyList(), arguments, res)
                return res
            }
            "fp.fma" -> {
                arity(arguments, 4)
                val rm = rmBits(arguments[0])
                val a = fpValue(arguments[1])
                val b = fpValue(arguments[2], a.eb, a.sb)
                val c = fpValue(arguments[3], a.eb, a.sb)
                val res = Value.FloatingPoint(a.eb, a.sb, fpCircuit.fma(a.eb, a.sb, rm, a.bits, b.bits, c.bits))
                recordFp(operator, emptyList(), arguments, res)
                return res
            }
            "fp.to_real" -> {
                arity(arguments, 1)
                val x = fpValue(arguments[0])
                val constFp = constantFloatingPoint(x)
                if (constFp != null) {
                    val realExpr = when {
                        constFp.isZero -> atom("0.0")
                        constFp.isNaN -> fpToRealSpecialAtom(x.eb, x.sb, "nan")
                        constFp.isInfinite -> fpToRealSpecialAtom(x.eb, x.sb, if (constFp.sign) "neginf" else "posinf")
                        else -> {
                            val scaleExp = if (constFp.isSubnormal) {
                                constFp.format.minSubnormalScaleExp
                            } else {
                                (constFp.expBits - constFp.format.bias) - bigIntOf(constFp.format.sb - 1)
                            }
                            val maxShift = bigIntOf(Int.MAX_VALUE)
                            if (scaleExp > maxShift || scaleExp < -maxShift) {
                                throw PolynomialSourceRepresentationDeclined(
                                    "fp.to_real constant exponent exceeds representable rational shift",
                                )
                            }
                            val shift = scaleExp.toLongExact().toInt()
                            chargeEncodingWork(if (shift < 0) -shift.toLong() else shift.toLong())
                            rationalExpr(
                                constFp.toExactRational() ?: throw PolynomialSourceRepresentationDeclined(
                                    "fp.to_real constant exceeds representable rational size",
                                ),
                            )
                        }
                    }
                    val observed = observeScalar(Value.Scalar(realExpr, realType), activation = null)
                    recordFp("fp.to_real", emptyList(), arguments, observed)
                    return observed
                }
                val c = fpCircuit.classify(x.eb, x.sb, x.bits)
                val finiteVal = encodeFiniteFpToReal(x.eb, x.sb, x.bits)
                val unspecNaN = fpToRealSpecialAtom(x.eb, x.sb, "nan")
                val unspecPosInf = fpToRealSpecialAtom(x.eb, x.sb, "posinf")
                val unspecNegInf = fpToRealSpecialAtom(x.eb, x.sb, "neginf")
                val realExpr = form(
                    "ite", c.isNaN, unspecNaN,
                    form("ite", c.isInf, form("ite", c.sign, unspecNegInf, unspecPosInf), finiteVal),
                )
                val observed = observeScalar(Value.Scalar(realExpr, realType), activation = null)
                recordFp("fp.to_real", emptyList(), arguments, observed)
                return observed
            }
            else -> smtUnsupported("unknown floating-point operator '$operator'")
        }
    }

    private fun indexedFloatingPointOperation(
        operator: String,
        indices: List<Int>,
        arguments: List<Value>,
        activation: SExpr?,
    ): Value = when (operator) {
        "to_fp" -> {
            if (indices.size != 2) smtUnsupported("to_fp requires 2 format indices")
            val eb = indices[0]
            val sb = indices[1]
            checkFpFormat(eb, sb)
            when (arguments.size) {
                1 -> {
                    val word = bits(arguments[0])
                    if (word.size != eb + sb) smtUnsupported("to_fp bitvector width mismatch")
                    val res = Value.FloatingPoint(eb, sb, fpCircuit.canonicalizeNaN(eb, sb, word))
                    recordFp("to_fp_bv", indices, arguments, res)
                    res
                }
                2 -> {
                    val rm = rmBits(arguments[0])
                    when (val arg = arguments[1]) {
                        is Value.FloatingPoint -> {
                            val res = Value.FloatingPoint(
                                eb, sb, fpCircuit.fpToFp(arg.eb, arg.sb, eb, sb, rm, arg.bits),
                            )
                            recordFp("to_fp_fp", indices, arguments, res)
                            res
                        }
                        is Value.Bits -> {
                            val res = Value.FloatingPoint(eb, sb, fpCircuit.bvToFp(eb, sb, rm, arg.bits, signed = true))
                            recordFp("to_fp_sbv", indices, arguments, res)
                            res
                        }
                        is Value.Scalar -> {
                            val realArg = when (arg.type) {
                                realType -> arg
                                intType -> Value.Scalar(form("to_real", arg.expression), realType)
                                else -> smtUnsupported("to_fp expects FloatingPoint, BitVec, or Real")
                            }
                            encodeRealToFp(eb, sb, arguments[0] as Value.RoundingMode, realArg, activation)
                        }
                        is Value.RoundingMode -> smtUnsupported("to_fp does not accept RoundingMode as value")
                    }
                }
                else -> smtUnsupported("wrong to_fp arity")
            }
        }
        "to_fp_unsigned" -> {
            if (indices.size != 2) smtUnsupported("to_fp_unsigned requires 2 format indices")
            arity(arguments, 2)
            val eb = indices[0]
            val sb = indices[1]
            checkFpFormat(eb, sb)
            val rm = rmBits(arguments[0])
            val word = bits(arguments[1])
            val res = Value.FloatingPoint(eb, sb, fpCircuit.bvToFp(eb, sb, rm, word, signed = false))
            recordFp("to_fp_ubv", indices, arguments, res)
            res
        }
        "fp.to_ubv", "fp.to_sbv" -> {
            if (indices.size != 1 || indices[0] <= 0) smtUnsupported("invalid $operator width")
            arity(arguments, 2)
            val width = indices[0]
            checkWidth(width.toLong())
            val signed = operator == "fp.to_sbv"
            val rm = rmBits(arguments[0])
            val x = fpValue(arguments[1])
            val (inRangeBits, inRange) = fpCircuit.fpToBv(x.eb, x.sb, width, rm, x.bits, signed)
            val unspecBits = fpToBvUnspecifiedBits(signed, x.eb, x.sb, width, rm, x.bits)
            val res = Value.Bits(circuit.ite(inRange, inRangeBits, unspecBits))
            recordFp(operator, indices, arguments, res)
            res
        }
        else -> smtUnsupported("unknown indexed floating-point operator '$operator'")
    }

    private fun requireRepresentableFpRealShift(eb: Int, sb: Int, context: String): Pair<Int, Int> {
        // BigInt.shl takes a 32-bit Int shift; bias = 2^(eb - 1) - 1 and denomShift = bias + sb - 1.
        if (eb >= 31) {
            throw PolynomialSourceRepresentationDeclined("$context exponent shift exceeds 32-bit BigInt shift")
        }
        val bias = (1L shl (eb - 1)) - 1L
        val denomShift = bias + sb.toLong() - 1L
        if (denomShift > Int.MAX_VALUE.toLong()) {
            throw PolynomialSourceRepresentationDeclined("$context exponent shift exceeds 32-bit BigInt shift")
        }
        return bias.toInt() to denomShift.toInt()
    }

    private fun encodeFiniteFpToReal(eb: Int, sb: Int, bits: List<SExpr>): SExpr {
        val (_, denomShift) = requireRepresentableFpRealShift(eb, sb, "fp.to_real")
        val c = fpCircuit.classify(eb, sb, bits)
        val fullSig = c.sig + listOf(gates.not(c.isSubnormal))
        val sigReal = realUnsignedValue(fullSig)
        val eEff = circuit.ite(c.isSubnormal, listOf(one) + List(eb - 1) { zero }, c.exp)
        var current = fresh("Real")
        output.add(form("assert", form("=", current, sigReal)))
        for (i in 0 until eb) {
            val stepShift = 1 shl i
            chargeEncodingWork(stepShift.toLong())
            val factor = atom("${BIG_ONE shl stepShift}.0")
            val next = fresh("Real")
            output.add(
                form("assert", form("=", next, form("ite", eEff[i], form("*", factor, current), current))),
            )
            current = next
        }
        chargeEncodingWork(denomShift.toLong())
        val denom = atom("${BIG_ONE shl denomShift}.0")
        val mag = form("/", current, denom)
        val result = fresh("Real")
        output.add(
            form(
                "assert",
                form("=", result, form("ite", c.isZero, atom("0.0"), form("ite", c.sign, form("-", mag), mag))),
            ),
        )
        return result
    }

    private fun realUnsignedValue(bits: List<SExpr>): SExpr {
        chargeEncodingWork(bits.size.toLong() * (bits.size + 1L) / 2)
        val summands = bits.mapIndexedNotNull { i, bit ->
            cancellation.polynomialSourceCheckpoint(1)
            if (bit == zero) return@mapIndexedNotNull null
            val weight = atom("${BIG_ONE shl i}.0")
            if (bit == one) weight else form("ite", bit, weight, atom("0.0"))
        }
        return when (summands.size) {
            0 -> atom("0.0")
            1 -> summands[0]
            else -> form("+", *summands.toTypedArray())
        }
    }

    private fun encodeRealToFp(
        eb: Int,
        sb: Int,
        rmVal: Value.RoundingMode,
        realArg: Value.Scalar,
        activation: SExpr?,
    ): Value.FloatingPoint {
        val observedReal = observeScalar(realArg, activation)
        val r = observedReal.expression
        val rm = rmVal.bits
        // Fast constant-folding when both rm and r are constant rational expressions.
        val constRm = constantRoundingMode(rm)
        val constFrac = constantRational(realArg.expression)
        if (constRm != null && constFrac != null) {
            val folded = FloatingPointMath.realToFp(FloatingPointFormat(eb, sb), constRm, constFrac)
            val foldedBits = folded.toLsbBooleanList().map { if (it) one else zero }
            val res = Value.FloatingPoint(eb, sb, foldedBits)
            recordFp("to_fp_real", listOf(eb, sb), listOf(rmVal, observedReal), res)
            return res
        }
        val (biasInt, denomShift) = requireRepresentableFpRealShift(eb, sb, "to_fp Real")
        val width = eb + sb
        val resBits = ArrayList<SExpr>(width)
        repeat(width) { resBits.add(fresh("Bool")) }
        val c = fpCircuit.classify(eb, sb, resBits)
        output.add(form("assert", fpCircuit.isValidCanonicalFp(eb, sb, resBits)))
        assertGuarded(gates.not(c.isNaN), activation)

        val isPosZero = gates.and(c.isZero, gates.not(c.sign))
        val isNegZero = gates.and(c.isZero, c.sign)
        val isPosInf = gates.and(c.isInf, gates.not(c.sign))
        val isNegInf = gates.and(c.isInf, c.sign)
        val isPosMax = equalBits(resBits, fpCircuit.maxNormalConst(eb, sb, negative = false))
        val isNegMax = equalBits(resBits, fpCircuit.maxNormalConst(eb, sb, negative = true))

        // Sign and exact zero rules.
        assertGuarded(form("=>", form("=", r, atom("0.0")), isPosZero), activation)
        assertGuarded(form("=>", form(">", r, atom("0.0")), gates.not(c.sign)), activation)
        assertGuarded(form("=>", form("<", r, atom("0.0")), c.sign), activation)

        val fmt = FloatingPointFormat(eb, sb)
        chargeEncodingWork(denomShift.toLong())
        val maxNormalFrac = FloatingPointMath.maxNormal(fmt, negative = false).toExactRational()
            ?: throw PolynomialSourceRepresentationDeclined("to_fp Real maxNormal exceeds representable rational size")
        val halfUlpMaxShift = biasInt - sb
        chargeEncodingWork(if (halfUlpMaxShift < 0) -halfUlpMaxShift.toLong() else halfUlpMaxShift.toLong())
        val halfUlpMax = if (halfUlpMaxShift >= 0) BigFraction.of(BIG_ONE shl halfUlpMaxShift, BIG_ONE)
        else BigFraction.of(BIG_ONE, BIG_ONE shl (-halfUlpMaxShift))
        val ovfThreshFrac = maxNormalFrac + halfUlpMax
        val minSubShift = denomShift - 1
        chargeEncodingWork(minSubShift.toLong())
        val minSubFrac = BigFraction.of(BIG_ONE, BIG_ONE shl minSubShift)
        val halfMinSubFrac = minSubFrac * BigFraction.of(BIG_ONE, BIG_TWO)

        val maxNormalExpr = rationalExpr(maxNormalFrac)
        val negMaxNormalExpr = rationalExpr(maxNormalFrac.negated())
        val ovfThreshExpr = rationalExpr(ovfThreshFrac)
        val negOvfThreshExpr = rationalExpr(ovfThreshFrac.negated())
        val minSubExpr = rationalExpr(minSubFrac)
        val negMinSubExpr = rationalExpr(minSubFrac.negated())
        val halfMinSubExpr = rationalExpr(halfMinSubFrac)
        val negHalfMinSubExpr = rationalExpr(halfMinSubFrac.negated())

        val isRne = gates.and(gates.not(rm[2]), gates.and(gates.not(rm[1]), gates.not(rm[0])))
        val isRna = gates.and(gates.not(rm[2]), gates.and(gates.not(rm[1]), rm[0]))
        val isRtp = gates.and(gates.not(rm[2]), gates.and(rm[1], gates.not(rm[0])))
        val isRtn = gates.and(gates.not(rm[2]), gates.and(rm[1], rm[0]))
        val isRtz = rm[2]
        val isNearest = gates.or(isRne, isRna)

        // Overflow conditions.
        val posInfCond = when {
            isNearest == one -> form(">=", r, ovfThreshExpr)
            isRtp == one -> form(">", r, maxNormalExpr)
            isRtn == one || isRtz == one -> zero
            else -> form(
                "ite", isNearest, form(">=", r, ovfThreshExpr),
                form("ite", isRtp, form(">", r, maxNormalExpr), zero),
            )
        }
        val negInfCond = when {
            isNearest == one -> form("<=", r, negOvfThreshExpr)
            isRtn == one -> form("<", r, negMaxNormalExpr)
            isRtp == one || isRtz == one -> zero
            else -> form(
                "ite", isNearest, form("<=", r, negOvfThreshExpr),
                form("ite", isRtn, form("<", r, negMaxNormalExpr), zero),
            )
        }
        assertGuarded(form("=>", isPosInf, posInfCond), activation)
        assertGuarded(form("=>", isNegInf, negInfCond), activation)

        // Finite rounding intervals using pred/succ values.
        val v = encodeFiniteFpToReal(eb, sb, resBits)
        val lo = encodeFiniteFpToReal(eb, sb, fpCircuit.predFinite(eb, sb, resBits))
        val hi = encodeFiniteFpToReal(eb, sb, fpCircuit.succFinite(eb, sb, resBits))
        val lsbEven = gates.not(c.sig[0])
        val twiceR = form("*", atom("2.0"), r)
        val sumLo = form("+", lo, v)
        val sumHi = form("+", v, hi)

        fun buildRtz(): SExpr = form(
            "ite", isPosZero, form("and", form("<=", atom("0.0"), r), form("<", r, minSubExpr)),
            form(
                "ite", isNegZero, form("and", form("<", negMinSubExpr, r), form("<", r, atom("0.0"))),
                form(
                    "ite", isPosMax, form("<=", maxNormalExpr, r),
                    form(
                        "ite", isNegMax, form("<=", r, negMaxNormalExpr),
                        form(
                            "ite", c.sign,
                            form("and", form("<", lo, r), form("<=", r, v)),
                            form("and", form("<=", v, r), form("<", r, hi)),
                        ),
                    ),
                ),
            ),
        )
        fun buildRtp(): SExpr = form(
            "ite", isPosZero, form("=", r, atom("0.0")),
            form(
                "ite", isNegZero, form("and", form("<", negMinSubExpr, r), form("<", r, atom("0.0"))),
                form(
                    "ite", isNegMax, form("<=", r, negMaxNormalExpr),
                    form("and", form("<", lo, r), form("<=", r, v)),
                ),
            ),
        )
        fun buildRtn(): SExpr = form(
            "ite", isPosZero, form("and", form("<=", atom("0.0"), r), form("<", r, minSubExpr)),
            form(
                "ite", isNegZero, zero,
                form(
                    "ite", isPosMax, form("<=", maxNormalExpr, r),
                    form("and", form("<=", v, r), form("<", r, hi)),
                ),
            ),
        )
        fun buildRne(): SExpr = form(
            "ite", isPosZero, form("and", form("<=", atom("0.0"), r), form("<=", r, halfMinSubExpr)),
            form(
                "ite", isNegZero, form("and", form("<=", negHalfMinSubExpr, r), form("<", r, atom("0.0"))),
                form(
                    "ite", isPosMax, form("and", form("<", sumLo, twiceR), form("<", r, ovfThreshExpr)),
                    form(
                        "ite", isNegMax, form("and", form("<", negOvfThreshExpr, r), form("<", twiceR, sumHi)),
                        form(
                            "ite", lsbEven,
                            form("and", form("<=", sumLo, twiceR), form("<=", twiceR, sumHi)),
                            form("and", form("<", sumLo, twiceR), form("<", twiceR, sumHi)),
                        ),
                    ),
                ),
            ),
        )
        fun buildRna(): SExpr = form(
            "ite", isPosZero, form("and", form("<=", atom("0.0"), r), form("<", r, halfMinSubExpr)),
            form(
                "ite", isNegZero, form("and", form("<", negHalfMinSubExpr, r), form("<", r, atom("0.0"))),
                form(
                    "ite", isPosMax, form("and", form("<=", sumLo, twiceR), form("<", r, ovfThreshExpr)),
                    form(
                        "ite", isNegMax, form("and", form("<", negOvfThreshExpr, r), form("<=", twiceR, sumHi)),
                        form(
                            "ite", c.sign,
                            form("and", form("<", sumLo, twiceR), form("<=", twiceR, sumHi)),
                            form("and", form("<=", sumLo, twiceR), form("<", twiceR, sumHi)),
                        ),
                    ),
                ),
            ),
        )
        val finiteCond = when {
            isRne == one -> buildRne()
            isRna == one -> buildRna()
            isRtp == one -> buildRtp()
            isRtn == one -> buildRtn()
            isRtz == one -> buildRtz()
            else -> form(
                "ite", isRne, buildRne(),
                form(
                    "ite", isRna, buildRna(),
                    form(
                        "ite", isRtp, buildRtp(),
                        form("ite", isRtn, buildRtn(), form("ite", isRtz, buildRtz(), zero)),
                    ),
                ),
            )
        }
        assertGuarded(form("=>", c.isFinite, finiteCond), activation)

        val res = Value.FloatingPoint(eb, sb, resBits)
        recordFp("to_fp_real", listOf(eb, sb), listOf(rmVal, observedReal), res, activation = activation)
        return res
    }

    private fun fpMinMaxZeroBool(isMin: Boolean, eb: Int, sb: Int, posNeg: Boolean): SExpr.Atom {
        val key = if (isMin) smtFpMinZeroKey(eb, sb, posNeg) else smtFpMaxZeroKey(eb, sb, posNeg)
        return fpMinMaxZeroBools.getOrPut(key) {
            fresh("Bool").also { atom ->
                fpPrivateBindings[key] = SmtReconstruction.Scalar(atom.text, SmtSort.Bool)
            }
        }
    }

    private fun fpToRealSpecialAtom(eb: Int, sb: Int, kind: String): SExpr.Atom {
        val key = smtFpToRealSpecialKey(eb, sb, kind)
        return fpToRealSpecials.getOrPut(key) {
            fresh("Real").also { atom ->
                fpPrivateBindings[key] = SmtReconstruction.Scalar(atom.text, SmtSort.Real)
            }
        }
    }

    private fun fpToBvUnspecifiedBits(
        signed: Boolean,
        eb: Int,
        sb: Int,
        width: Int,
        rmBits: List<SExpr>,
        fpBits: List<SExpr>,
    ): List<SExpr> {
        val unspec = ArrayList<SExpr>(width)
        repeat(width) { unspec.add(fresh("Bool")) }
        val tableKey = FpToBvTableKey(signed, eb, sb, width)
        val calls = fpToBvCalls.getOrPut(tableKey) { ArrayList() }
        for (prev in calls) {
            val sameArgs = gates.and(equalBits(rmBits, prev.rmBits), equalBits(fpBits, prev.fpBits))
            val sameRes = equalBits(unspec, prev.unspecBits)
            output.add(form("assert", form("=>", sameArgs, sameRes)))
        }
        calls.add(FpToBvCall(rmBits, fpBits, unspec))
        return unspec
    }

    private fun constantFloatingPoint(fp: Value.FloatingPoint): FloatingPointBits? {
        if (fp.bits.any { it != zero && it != one }) return null
        return FloatingPointBits.fromLsbBooleanList(
            FloatingPointFormat(fp.eb, fp.sb),
            fp.bits.map { it == one },
        )
    }

    private fun constantRoundingMode(bits: List<SExpr>): RoundingModeValue? {
        if (bits.any { it != zero && it != one }) return null
        return RoundingModeValue.fromLsbBits(bits.map { it == one })
    }

    private fun constantRational(expr: SExpr): BigFraction? = when (expr) {
        is SExpr.Atom -> {
            val t = expr.text
            when {
                t.toBigIntOrNull() != null -> BigFraction.of(parseBigInt(t), BIG_ONE)
                isUnsignedDecimal(t) -> {
                    val dot = t.indexOf('.')
                    val digits = t.substring(0, dot) + t.substring(dot + 1)
                    var den = BIG_ONE
                    val ten = bigIntOf(10)
                    repeat(t.length - dot - 1) { den = den * ten }
                    BigFraction.of(parseBigInt(digits), den)
                }
                else -> null
            }
        }
        is SExpr.SList -> when (head(expr)) {
            "-" -> if (expr.items.size == 2) constantRational(expr.items[1])?.negated() else null
            "to_real" -> if (expr.items.size == 2) constantRational(expr.items[1]) else null
            "/" -> if (expr.items.size == 3) {
                val a = constantRational(expr.items[1])
                val b = constantRational(expr.items[2])
                if (a != null && b != null && !b.isZero) {
                    BigFraction.of(a.num * b.den, a.den * b.num)
                } else null
            } else null
            else -> null
        }
    }

    private fun isUnsignedDecimal(text: String): Boolean {
        val dot = text.indexOf('.')
        return dot > 0 && dot < text.lastIndex && text.indices.all { it == dot || text[it] in '0'..'9' }
    }

    private fun rationalExpr(value: BigFraction): SExpr {
        val num = value.num
        val den = value.den
        val absNum = if (num < BIG_ZERO) atom("${-num}.0") else atom("$num.0")
        val signedNum = if (num < BIG_ZERO) form("-", absNum) else absNum
        return if (den == BIG_ONE) signedNum else form("/", signedNum, atom("$den.0"))
    }

    private fun fpValue(value: Value, expectedEb: Int? = null, expectedSb: Int? = null): Value.FloatingPoint {
        val fp = value as? Value.FloatingPoint ?: smtUnsupported("expected floating-point term")
        if (expectedEb != null && (fp.eb != expectedEb || fp.sb != expectedSb)) {
            smtUnsupported("floating-point format mismatch")
        }
        return fp
    }

    private fun rmBits(value: Value): List<SExpr> =
        (value as? Value.RoundingMode)?.bits ?: smtUnsupported("expected RoundingMode term")

    private fun checkFpFormat(eb: Int, sb: Int) {
        if (eb <= 1 || sb <= 1) smtUnsupported("floating-point format requires eb > 1 and sb > 1")
        checkWidth(eb.toLong() + sb.toLong())
    }

    private fun isFloatingPointToken(symbol: String): Boolean =
        symbol == "fp" || symbol.startsWith("fp.") ||
            symbol in FP_SORT_AND_RM_TOKENS

    private fun fresh(sort: String): SExpr.Atom = atom(freshName()).also {
        output.add(form("declare-const", it, atom(sort)))
    }

    private fun freshName(): String {
        cancellation.polynomialSourceCheckpoint(1)
        if (nextName == Int.MAX_VALUE) {
            throw PolynomialSourceRepresentationDeclined("bitvector coordinates exceed representable count")
        }
        var name: String
        do {
            name = "@klause.bv.${nextName++}"
        } while (!reserved.add(name))
        return name
    }

    private fun requireType(value: Value, expected: Type) {
        if (value.type != expected && !(value.type == intType && expected == realType)) {
            smtUnsupported("incompatible expression sort")
        }
    }

    private fun bits(value: Value): List<SExpr> =
        (value as? Value.Bits)?.bits ?: smtUnsupported("expected bitvector term")

    private fun scalar(value: Value): SExpr =
        (value as? Value.Scalar)?.expression ?: smtUnsupported("bitvector used as scalar")

    private fun bool(expression: SExpr): Value = Value.Scalar(expression, boolType)

    private fun arity(arguments: List<Value>, count: Int) {
        if (arguments.size != count) smtUnsupported("wrong bitvector operator arity")
    }

    private fun index(expression: SExpr): Int {
        val text = symbol(expression)
        if (text.isEmpty() || text.any { it !in '0'..'9' }) smtUnsupported("invalid bitvector index")
        return text.toIntOrNull()
            ?: throw PolynomialSourceRepresentationDeclined("bitvector index exceeds representable size")
    }

    private fun checkWidth(width: Long) {
        if (width <= 0L) smtUnsupported("bitvector width must be positive")
        if (width > Int.MAX_VALUE.toLong()) {
            throw PolynomialSourceRepresentationDeclined("bitvector width exceeds representable size")
        }
        chargeEncodingWork(width)
    }

    private fun take(values: MutableList<Value>, count: Int): List<Value> {
        val result = values.takeLast(count)
        repeat(count) { values.removeAt(values.lastIndex) }
        return result
    }

    private fun String.toBigIntOrNull(): BigInt? =
        if (isNotEmpty() && all { it in '0'..'9' }) parseBigInt(this) else null

    private fun symbol(expression: SExpr?): String =
        (expression as? SExpr.Atom)?.text ?: smtUnsupported("expected symbol")

    private fun head(expression: SExpr): String? =
        ((expression as? SExpr.SList)?.items?.firstOrNull() as? SExpr.Atom)?.text?.let(::polynomialSymbol)

    private fun atom(text: String): SExpr.Atom = SExpr.Atom(text)

    private fun form(operator: String, vararg arguments: SExpr): SExpr.SList =
        SExpr.SList(listOf(atom(operator)) + arguments)

    private companion object {
        val COMMUTATIVE_BINARY_OPS = setOf(
            "=", "distinct",
            "bvand", "bvor", "bvxor", "bvnand", "bvnor", "bvxnor",
            "bvadd", "bvmul", "bvcomp", "bvuaddo", "bvsaddo", "bvumulo", "bvsmulo",
        )
        val FP_SORT_AND_RM_TOKENS = setOf(
            "FloatingPoint", "Float16", "Float32", "Float64", "Float128", "RoundingMode",
            "RNE", "roundNearestTiesToEven", "RNA", "roundNearestTiesToAway",
            "RTP", "roundTowardPositive", "RTN", "roundTowardNegative", "RTZ", "roundTowardZero",
        )
        val FP_INDEXED_TOKENS = setOf(
            "FloatingPoint", "+zero", "-zero", "+oo", "-oo", "NaN",
            "to_fp", "to_fp_unsigned", "fp.to_ubv", "fp.to_sbv",
        )
    }
}
