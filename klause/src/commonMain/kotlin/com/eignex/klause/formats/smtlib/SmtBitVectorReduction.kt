package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.BitVectorCircuit
import com.eignex.klause.lowering.BitVectorGates
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.div
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.toLongExact

internal data class SmtBitVectorReduction(
    val commands: List<SExpr>,
    val bitNames: Map<String, List<String>>,
    val checks: List<SmtBitVectorCheck> = emptyList(),
)

internal fun reduceSmtBitVectors(commands: List<SExpr>, cancellation: ExecutionControl): SmtBitVectorReduction =
    SmtBitVectorReducer(commands, cancellation).reduce()

internal fun lowerSmtBitVectors(source: SmtReduction, cancellation: ExecutionControl): SmtReduction {
    val lowered = reduceSmtBitVectors(source.commands, cancellation)
    val recipes = lowered.bitNames.mapValues { SmtReconstruction.Bits(it.value) }
        .mapKeys { polynomialSymbol(it.key) }
    val bindings = source.bindings.map { binding ->
        val recipe = recipes[polynomialSymbol(binding.key)]
        if (recipe == null) binding else binding.copy(reconstruction = recipe)
    }
    val bvChecks = if (lowered.checks.isEmpty()) emptyList() else listOf(
        SmtSourceCheck { values ->
            lowered.checks.all { check -> check.check(values::boolean, values::integer, values::checkpoint) }
        },
    )
    return source.copy(commands = lowered.commands, bindings = bindings,
        privateBindings = source.privateBindings + recipes,
        checks = source.checks + bvChecks)
}

private class SmtBitVectorReducer(private val source: List<SExpr>, private val cancellation: ExecutionControl) {
    private sealed interface Type {
        data class Bits(val width: Int) : Type
        data class Scalar(val name: String) : Type
    }

    private sealed interface Value {
        val type: Type
        data class Bits(val bits: List<SExpr>, val domains: List<SExpr> = emptyList()) : Value {
            override val type = Type.Bits(bits.size)
            var coordinateCache: SmtBitVectorCoordinate.Bits? = null
            var allConstantState: Int = -1
        }
        data class Scalar(
            val expression: SExpr, override val type: Type.Scalar,
        ) : Value
    }

    private class GlobalEntry(val version: Int, val value: Value?, val macro: Macro?)

    private class Macro(
        val parameters: List<Pair<String, Type>>,
        val result: Type,
        val body: SExpr,
        val visibleVersion: Int,
        val usage: SmtBindingUsage,
    )

    private data class GateKey(
        val operator: String,
        val arg0: Any,
        val arg1: Any? = null,
        val arg2: Any? = null,
    )

    private data class ScalarObservationKey(
        val type: Type.Scalar,
        val expression: Any,
        val activation: Any?,
    )

    private data class IteOpKey(
        val condition: SExpr,
        val whenTrue: List<SExpr>,
        val whenFalse: List<SExpr>,
    )

    private sealed interface Frame {
        class Eval(val expression: SExpr, val activation: SExpr? = null) : Frame
        class Combine(val expression: SExpr.SList, val count: Int, val activation: SExpr?) : Frame
        class IteCondition(val expression: SExpr.SList, val activation: SExpr?) : Frame
        class BindLet(
            val names: List<String>,
            val body: SExpr,
            val activation: SExpr?,
            val shared: BooleanArray?,
        ) : Frame
        class PopLocals(val names: List<String>) : Frame
        class RestoreScope(
            val visibleVersion: Int,
            val locals: HashMap<String, ArrayDeque<Value>>,
            val usage: SmtBindingUsage,
        ) : Frame
        class Call(val macro: Macro, val count: Int, val activation: SExpr?) : Frame
        class CacheNullary(val macro: Macro) : Frame
        class Check(val expected: Type) : Frame
        class Retain(val arguments: List<Value>) : Frame
    }

    private data class WordOpKey(val operator: String, val operands: List<List<SExpr>>)

    private val boolType = Type.Scalar("Bool")
    private val intType = Type.Scalar("Int")
    private val realType = Type.Scalar("Real")
    private val globals = HashMap<String, GlobalEntry>()
    private var globalVersion = 0
    private val nullaryMacroCache = HashMap<Macro, Value>()
    private val output = ArrayList<SExpr>()
    private val bitNames = LinkedHashMap<String, List<String>>()
    private val reserved = HashSet<String>()
    private var hasLog = false
    private var hasLet = false
    private var nextName = 0
    private val checks = ArrayList<SmtBitVectorCheck>()
    private val gateCache = HashMap<GateKey, SExpr>()
    private val negated = HashMap<SExpr, SExpr>()
    private val wordOpCache = HashMap<WordOpKey, Value>()
    private val iteOpCache = HashMap<IteOpKey, Value.Bits>()
    private val scalarObservationCache = HashMap<ScalarObservationKey, Value.Scalar>()
    private val divRemCache = HashMap<Pair<List<SExpr>, List<SExpr>>, Pair<List<SExpr>, List<SExpr>>>()
    private val zero = atom("false")
    private val one = atom("true")
    private val atomAssert = atom("assert")
    private val atomDeclareConst = atom("declare-const")
    private val atomBool = atom("Bool")
    private val atomInt = atom("Int")
    private val atomEq = atom("=")
    private val atomNot = atom("not")
    private val atomAnd = atom("and")
    private val atomOr = atom("or")
    private val atomXor = atom("xor")
    private val atomIte = atom("ite")
    private val atomImplies = atom("=>")
    private val atomLet = atom("let")
    private val atomPlus = atom("+")
    private val atomMinus = atom("-")
    private val atomTimes = atom("*")
    private val atomZero = atom("0")
    private val atomOne = atom("1")
    private val gates = object : BitVectorGates<SExpr> {
        override val zero get() = this@SmtBitVectorReducer.zero
        override val one get() = this@SmtBitVectorReducer.one
        override fun step() {
            chargeEncodingWork(1)
        }
        override fun not(value: SExpr): SExpr {
            chargeEncodingWork(1)
            return when (value) {
                zero -> one
                one -> zero
                else -> negated[value] ?: if (head(value) == "not") {
                    (value as SExpr.SList).items[1]
                } else {
                    gate1(atomNot, value).also { result ->
                        if (negated.size < MAX_BV_GATE_CACHE_ENTRIES) negated[result] = value
                    }
                }
            }
        }
        override fun and(left: SExpr, right: SExpr): SExpr {
            chargeEncodingWork(1)
            return when {
                left == zero || right == zero || isComplement(left, right) -> zero
                left == one -> right
                right == one || left == right -> left
                else -> commutativeGate(atomAnd, left, right)
            }
        }
        override fun or(left: SExpr, right: SExpr): SExpr {
            chargeEncodingWork(1)
            return when {
                left == one || right == one || isComplement(left, right) -> one
                left == zero -> right
                right == zero || left == right -> left
                else -> commutativeGate(atomOr, left, right)
            }
        }
        override fun xor(left: SExpr, right: SExpr): SExpr {
            chargeEncodingWork(1)
            return when {
                left == right -> zero
                isComplement(left, right) -> one
                left == zero -> right
                right == zero -> left
                left == one -> not(right)
                right == one -> not(left)
                else -> commutativeGate(atomXor, left, right)
            }
        }
        override fun ite(condition: SExpr, yes: SExpr, no: SExpr): SExpr {
            chargeEncodingWork(1)
            return when {
                condition == one -> yes
                condition == zero -> no
                yes == no -> yes
                yes == one && no == zero -> condition
                yes == zero && no == one -> not(condition)
                else -> gate3(atomIte, condition, yes, no)
            }
        }
    }
    private val circuit = BitVectorCircuit(gates)

    fun reduce(): SmtBitVectorReduction {
        var active = false
        source.forEachNode({ cancellation.polynomialSourceCheckpoint(1) }) { expression ->
            when (expression) {
                is SExpr.Atom -> {
                    val symbol = polynomialSymbol(expression.text)
                    if (symbol.startsWith(BV_PREFIX)) reserved.add(symbol)
                    if (symbol == "log") hasLog = true
                    if (expression.text == "let") hasLet = true
                    if (symbol == "BitVec" || expression.text.startsWith("#b") ||
                        expression.text.startsWith("#x")) active = true
                }
                is SExpr.SList -> if (head(expression) == "_" && (expression.items.getOrNull(1) as? SExpr.Atom)
                        ?.text?.let(::polynomialSymbol)?.startsWith("bv") == true) active = true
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
                "assert" -> {
                    if (command.items.size != 2) smtUnsupported("malformed SMT expression command")
                    emitTopLevelAssertion(command.items[1], globalVersion)
                }
                "minimize", "maximize" -> {
                    if (command.items.size != 2) smtUnsupported("malformed SMT expression command")
                    val value = evaluate(command.items[1], globalVersion)
                    output.add(form(head(command)!!, scalar(value)))
                }
                "check-sat-assuming" -> {
                    val assumptions = command.items.getOrNull(1) as? SExpr.SList
                        ?: smtUnsupported("malformed check-sat-assuming")
                    val version = globalVersion
                    val reduced = assumptions.items.map { scalar(evaluate(it, version)) }
                    output.add(form("check-sat-assuming", SExpr.SList(reduced)))
                }
                else -> output.add(command)
            }
        }
        return SmtBitVectorReduction(output.toList(), bitNames.toMap(), checks.toList())
    }

    private fun emitTopLevelAssertion(expression: SExpr, visibleVersion: Int) {
        if (!hasLog && expression is SExpr.SList) {
            when (head(expression)) {
                "=" -> if (expression.items.size == 3) {
                    val left = evaluate(expression.items[1], visibleVersion)
                    val right = evaluate(expression.items[2], visibleVersion)
                    if (left is Value.Bits || right is Value.Bits) {
                        val leftBits = bits(left)
                        val rightBits = bits(right)
                        if (leftBits.size != rightBits.size) smtUnsupported("bitvector width mismatch")
                        emitBitwiseEquality(leftBits, rightBits)
                        record("=", emptyList(), listOf(left, right), bool(one))
                        return
                    }
                    output.add(form1(atomAssert, form2(atomEq, scalar(left), scalar(right))))
                    return
                }
                "=>" -> if (expression.items.size >= 3) {
                    val consequent = expression.items.last() as? SExpr.SList
                    if (consequent != null && head(consequent) == "=" && consequent.items.size == 3) {
                        val premiseGuards = ArrayList<SExpr>(expression.items.size - 2)
                        var guard: SExpr = one
                        for (index in 1 until expression.items.lastIndex) {
                            val premise = scalar(evaluate(expression.items[index], visibleVersion))
                            if (premise == zero) return
                            if (premise != one) {
                                premiseGuards.add(premise)
                                guard = if (guard == one) premise else gates.and(guard, premise)
                                if (guard == zero) return
                            }
                        }
                        val left = evaluate(consequent.items[1], visibleVersion)
                        val right = evaluate(consequent.items[2], visibleVersion)
                        if (left is Value.Bits || right is Value.Bits) {
                            val leftBits = bits(left)
                            val rightBits = bits(right)
                            if (leftBits.size != rightBits.size) smtUnsupported("bitvector width mismatch")
                            when (guard) {
                                zero -> return
                                one -> emitBitwiseEquality(leftBits, rightBits)
                                else -> emitGuardedBitwiseEquality(guard, leftBits, rightBits)
                            }
                            return
                        }
                        val eq = form2(atomEq, scalar(left), scalar(right))
                        if (premiseGuards.isEmpty()) {
                            output.add(form1(atomAssert, eq))
                        } else {
                            output.add(form1(atomAssert, form("=>", *(premiseGuards + eq).toTypedArray())))
                        }
                        return
                    }
                }
            }
        }
        val value = evaluate(expression, visibleVersion)
        output.add(form1(atomAssert, scalar(value)))
    }

    private fun emitBitwiseEquality(left: List<SExpr>, right: List<SExpr>) {
        for (index in left.indices) {
            chargeEncodingWork(1)
            val a = left[index]
            val b = right[index]
            if (a == b) continue
            if ((a == zero && b == one) || (a == one && b == zero) || isComplement(a, b)) {
                output.add(form1(atomAssert, zero))
                return
            }
        }
        for (index in left.indices) {
            val a = left[index]
            val b = right[index]
            if (a != b) output.add(form1(atomAssert, form2(atomEq, a, b)))
        }
    }

    private fun emitGuardedBitwiseEquality(guard: SExpr, left: List<SExpr>, right: List<SExpr>) {
        for (index in left.indices) {
            chargeEncodingWork(1)
            val a = left[index]
            val b = right[index]
            if (a == b) continue
            if ((a == zero && b == one) || (a == one && b == zero) || isComplement(a, b)) {
                output.add(form1(atomAssert, form1(atomNot, guard)))
                return
            }
        }
        for (index in left.indices) {
            val a = left[index]
            val b = right[index]
            if (a != b) output.add(form1(atomAssert, form2(atomImplies, guard, form2(atomEq, a, b))))
        }
    }

    private fun declaration(command: SExpr.SList, function: Boolean) {
        val name = symbol(command.items.getOrNull(1))
        val key = polynomialSymbol(name)
        if (globals.containsKey(key)) smtUnsupported("duplicate declaration '$name'")
        val sortNode = command.items.getOrNull(if (function) 3 else 2) ?: smtUnsupported("missing declaration sort")
        if (function) {
            val parameters = command.items.getOrNull(2) as? SExpr.SList ?: smtUnsupported("missing parameter sorts")
            if (parameters.items.isNotEmpty()) {
                smtUnsupported("uninterpreted functions must be reduced before bitvectors")
            }
        }
        val type = type(sortNode)
        val value = when (type) {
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
            is Type.Scalar -> {
                output.add(command)
                Value.Scalar(atom(name), type)
            }
        }
        globals[key] = GlobalEntry(globalVersion++, value = value, macro = null)
    }

    private fun definition(command: SExpr.SList, constant: Boolean) {
        val name = polynomialSymbol(symbol(command.items.getOrNull(1)))
        if (globals.containsKey(name)) smtUnsupported("duplicate definition '$name'")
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
        val usage = if (hasLet || parameters.isNotEmpty()) {
            analyzeSmtBindingUsage(body, parameters.map { it.first }) { cancellation.polynomialSourceCheckpoint(1) }
        } else SmtBindingUsage.EMPTY
        val macro = Macro(parameters, result, body, globalVersion, usage)
        globals[name] = GlobalEntry(globalVersion++, value = null, macro = macro)
    }

    private fun visibleGlobal(name: String, visibleVersion: Int): GlobalEntry? =
        globals[name]?.takeIf { it.version < visibleVersion }

    private fun shareScalarBinding(value: Value, activation: SExpr?): Value {
        if (value !is Value.Scalar) return value
        if (isTrivialSmtValue(value.expression)) return value
        if (hasLog && containsLog(value.expression)) return value
        return observeScalar(value, activation)
    }

    private fun evaluate(root: SExpr, visibleVersion: Int): Value {
        val work = ArrayDeque<Frame>()
        val results = ArrayList<Value>()
        var currentVersion = visibleVersion
        var currentLocals = HashMap<String, ArrayDeque<Value>>()
        var currentUsage = if (hasLet) {
            analyzeSmtBindingUsage(root) { cancellation.polynomialSourceCheckpoint(1) }
        } else SmtBindingUsage.EMPTY
        fun pushLocals(names: List<String>, bound: List<Value>) {
            for (index in names.indices) {
                currentLocals.getOrPut(names[index]) { ArrayDeque() }.addLast(bound[index])
            }
        }
        fun popLocals(names: List<String>) {
            for (index in names.lastIndex downTo 0) {
                val name = names[index]
                val stack = currentLocals[name] ?: continue
                stack.removeLast()
                if (stack.isEmpty()) currentLocals.remove(name)
            }
        }
        work.addLast(Frame.Eval(root))
        while (work.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1)
            when (val frame = work.removeLast()) {
                is Frame.Check -> requireType(results.last(), frame.expected)
                is Frame.Retain -> results[results.lastIndex] = retainDomains(results.last(), frame.arguments, true)
                is Frame.BindLet -> {
                    val args = take(results, frame.names.size).mapIndexed { index, value ->
                        if (frame.shared?.getOrNull(index) == true) shareScalarBinding(value, frame.activation)
                        else value
                    }
                    if (hasLog) work.addLast(Frame.Retain(args))
                    work.addLast(Frame.PopLocals(frame.names))
                    pushLocals(frame.names, args)
                    work.addLast(Frame.Eval(frame.body, frame.activation))
                }
                is Frame.PopLocals -> popLocals(frame.names)
                is Frame.RestoreScope -> {
                    currentVersion = frame.visibleVersion
                    currentLocals = frame.locals
                    currentUsage = frame.usage
                }
                is Frame.Call -> {
                    val arguments = take(results, frame.count)
                    val macro = frame.macro
                    for (i in arguments.indices) requireType(arguments[i], macro.parameters[i].second)
                    val sharedArgs = arguments.mapIndexed { index, value ->
                        if (macro.usage.sharedParams[index]) shareScalarBinding(value, frame.activation) else value
                    }
                    work.addLast(Frame.Check(macro.result))
                    if (hasLog) work.addLast(Frame.Retain(arguments))
                    work.addLast(Frame.RestoreScope(currentVersion, currentLocals, currentUsage))
                    currentVersion = macro.visibleVersion
                    currentLocals = HashMap(macro.parameters.size * 2)
                    currentUsage = macro.usage
                    for (index in macro.parameters.indices) {
                        currentLocals.getOrPut(macro.parameters[index].first) { ArrayDeque() }
                            .addLast(sharedArgs[index])
                    }
                    work.addLast(Frame.Eval(macro.body, frame.activation))
                }
                is Frame.CacheNullary -> {
                    val result = shareScalarBinding(results.removeAt(results.lastIndex), activation = null)
                    nullaryMacroCache[frame.macro] = result
                    results.add(result)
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
                    work.addLast(Frame.Eval(frame.expression.items[3], whenFalse))
                    work.addLast(Frame.Eval(frame.expression.items[2], whenTrue))
                }
                is Frame.Combine -> {
                    val arguments = take(results, frame.count)
                    val result = combine(frame.expression, arguments, frame.activation)
                    val retained = if (!hasLog) {
                        result
                    } else if (head(frame.expression) == "ite" && result is Value.Bits) {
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
                            val localBound = currentLocals[key]?.lastOrNull()
                            val globalEntry = if (localBound == null) visibleGlobal(key, currentVersion) else null
                            val bound = localBound ?: globalEntry?.value
                            val macro = globalEntry?.macro
                            when {
                                text in setOf("true", "false") || text.startsWith("#b") ||
                                    text.startsWith("#x") || text.firstOrNull()?.isDigit() == true ->
                                    results.add(literal(expression))
                                bound != null -> results.add(bound)
                                macro != null && macro.parameters.isEmpty() -> {
                                    val cached = if (frame.activation == null) nullaryMacroCache[macro] else null
                                    if (cached != null) {
                                        results.add(cached)
                                    } else {
                                        if (frame.activation == null) work.addLast(Frame.CacheNullary(macro))
                                        work.addLast(Frame.Check(macro.result))
                                        work.addLast(Frame.RestoreScope(currentVersion, currentLocals, currentUsage))
                                        currentVersion = macro.visibleVersion
                                        currentLocals = HashMap()
                                        currentUsage = macro.usage
                                        work.addLast(Frame.Eval(macro.body, frame.activation))
                                    }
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
                                work.addLast(Frame.Eval(normalized, frame.activation))
                                continue
                            }
                            val operator = head(expression)
                            val macro = operator?.let { visibleGlobal(it, currentVersion)?.macro }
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
                                        Frame.BindLet(
                                            names,
                                            expression.items[2],
                                            frame.activation,
                                            currentUsage.sharedLetBindings(expression),
                                        ),
                                    )
                                    for (pair in pairs.asReversed()) {
                                        if (pair.items.size != 2) smtUnsupported("malformed let binding")
                                        work.addLast(Frame.Eval(pair.items[1], frame.activation))
                                    }
                                }
                                operator == "!" -> work.addLast(Frame.Eval(expression.items.getOrNull(1)
                                    ?: smtUnsupported("malformed annotation"), frame.activation))
                                operator == "as" -> {
                                    if (expression.items.size != 3) smtUnsupported("malformed qualified identifier")
                                    val identifier = expression.items[1]
                                    if (identifier is SExpr.SList && head(identifier) != "_") {
                                        smtUnsupported("qualification requires an identifier")
                                    }
                                    work.addLast(Frame.Check(type(expression.items[2])))
                                    work.addLast(Frame.Eval(identifier, frame.activation))
                                }
                                macro != null -> {
                                    if (expression.items.size - 1 != macro.parameters.size) {
                                        smtUnsupported("wrong helper arity")
                                    }
                                    if (macro.parameters.isEmpty()) {
                                        val cached = if (frame.activation == null) nullaryMacroCache[macro] else null
                                        if (cached != null) {
                                            results.add(cached)
                                        } else {
                                            if (frame.activation == null) work.addLast(Frame.CacheNullary(macro))
                                            work.addLast(Frame.Check(macro.result))
                                            work.addLast(
                                                Frame.RestoreScope(currentVersion, currentLocals, currentUsage),
                                            )
                                            currentVersion = macro.visibleVersion
                                            currentLocals = HashMap()
                                            currentUsage = macro.usage
                                            work.addLast(Frame.Eval(macro.body, frame.activation))
                                        }
                                    } else {
                                        work.addLast(Frame.Call(macro, macro.parameters.size, frame.activation))
                                        for (arg in expression.items.drop(1).asReversed()) {
                                            work.addLast(Frame.Eval(arg, frame.activation))
                                        }
                                    }
                                }
                                operator == "ite" && hasLog && expression.items.size == 4 -> {
                                    work.addLast(Frame.IteCondition(expression, frame.activation))
                                    work.addLast(Frame.Eval(expression.items[1], frame.activation))
                                }
                                operator == "_" -> results.add(indexedLiteral(expression))
                                else -> {
                                    val args = expression.items.drop(1)
                                    work.addLast(Frame.Combine(expression, args.size, frame.activation))
                                    for (arg in args.asReversed()) {
                                        work.addLast(Frame.Eval(arg, frame.activation))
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
        if (operator in setOf("=", "distinct") && arguments.any { it is Value.Bits }) {
            if (arguments.size < 2) smtUnsupported("bitvector equality requires at least two arguments")
            val bits = arguments.map(::bits)
            if (bits.any { it.size != bits[0].size }) smtUnsupported("bitvector width mismatch")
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
            return result
        }
        if (operator == "ite" && arguments.any { it is Value.Bits }) {
            arity(arguments, 3)
            requireType(arguments[0], boolType)
            val condition = observeScalar(arguments[0], activation)
            val whenTrue = bits(arguments[1])
            val whenFalse = bits(arguments[2])
            if (whenTrue.size != whenFalse.size) smtUnsupported("bitvector width mismatch")
            val condExpr = scalar(condition)
            val iteKey = IteOpKey(condExpr, whenTrue, whenFalse)
            iteOpCache[iteKey]?.let { cached ->
                chargeEncodingWork(1)
                return cached
            }
            val observedArguments = listOf(condition) + arguments.drop(1)
            val result = Value.Bits(circuit.ite(condExpr, whenTrue, whenFalse))
            record(operator, emptyList(), observedArguments, result)
            iteOpCache[iteKey] = result
            return result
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
            "bvudiv" -> unsignedDivRemCached(left, right).first
            "bvurem" -> unsignedDivRemCached(left, right).second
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
            if (operator != "concat") record(operator, emptyList(), arguments, it)
            wordOpCache[cacheKey] = it
        }
    }

    private fun unsignedDivRemCached(left: List<SExpr>, right: List<SExpr>): Pair<List<SExpr>, List<SExpr>> =
        divRemCache.getOrPut(left to right) { circuit.unsignedDivRem(left, right) }

    private fun indexedOperation(indexed: SExpr.SList, arguments: List<Value>, activation: SExpr?): Value {
        if (head(indexed) != "_") smtUnsupported("malformed indexed operator")
        val operator = polynomialSymbol(symbol(indexed.items.getOrNull(1)))
        val rawIndices = indexed.items.drop(2)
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
        })
    }

    private fun integerValue(bits: List<SExpr>, signed: Boolean): SExpr {
        chargeEncodingWork(bits.size.toLong() * (bits.size + 1L) / 2)
        val summands = bits.mapIndexedNotNull { i, bit ->
            cancellation.polynomialSourceCheckpoint(1)
            if (bit == zero) return@mapIndexedNotNull null
            val weight = atom((BIG_ONE shl i).toString())
            val term = if (bit == one) weight else form2(atomTimes, weight, form3(atomIte, bit, atomOne, atomZero))
            if (signed && i == bits.lastIndex) form1(atomMinus, term) else term
        }
        return when (summands.size) {
            0 -> atomZero
            1 -> summands[0]
            else -> SExpr.SList(buildList(summands.size + 1) {
                add(atomPlus)
                addAll(summands)
            })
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
        if (expression.items.size != 3) smtUnsupported("invalid indexed bitvector literal")
        val numeral = polynomialSymbol(symbol(expression.items[1]))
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
        is SExpr.Atom -> Type.Scalar(polynomialSymbol(expression.text))
        is SExpr.SList -> {
            if (expression.items.size != 3 || head(expression) != "_" ||
                polynomialSymbol(symbol(expression.items[1])) != "BitVec") {
                smtUnsupported("non-scalar sort must be reduced before bitvectors")
            }
            val width = index(expression.items[2])
            checkWidth(width.toLong())
            Type.Bits(width)
        }
    }

    private fun equalBits(left: List<SExpr>, right: List<SExpr>): SExpr {
        if (left == right) {
            chargeEncodingWork(1)
            return one
        }
        return circuit.equal(left, right)
    }

    private fun commutativeGate(operator: SExpr.Atom, left: SExpr, right: SExpr): SExpr =
        if (left is SExpr.Atom && right is SExpr.Atom && left.text > right.text) gate2(operator, right, left)
        else gate2(operator, left, right)

    private fun isComplement(left: SExpr, right: SExpr): Boolean =
        negated.isNotEmpty() && (negated[left] == right || negated[right] == left)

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

    private fun exprKey(expression: SExpr): Any =
        if (expression is SExpr.Atom) expression.text else SmtExpressionIdentity(expression)

    private fun gate1(operator: SExpr.Atom, arg0: SExpr): SExpr {
        val key = GateKey(operator.text, exprKey(arg0))
        gateCache[key]?.let { return it }
        val result = freshBool()
        output.add(form1(atomAssert, form2(atomEq, result, form1(operator, arg0))))
        if (gateCache.size < MAX_BV_GATE_CACHE_ENTRIES) gateCache[key] = result
        return result
    }

    private fun gate2(operator: SExpr.Atom, arg0: SExpr, arg1: SExpr): SExpr {
        val key = GateKey(operator.text, exprKey(arg0), exprKey(arg1))
        gateCache[key]?.let { return it }
        val result = freshBool()
        output.add(form1(atomAssert, form2(atomEq, result, form2(operator, arg0, arg1))))
        if (gateCache.size < MAX_BV_GATE_CACHE_ENTRIES) gateCache[key] = result
        return result
    }

    private fun gate3(operator: SExpr.Atom, arg0: SExpr, arg1: SExpr, arg2: SExpr): SExpr {
        val key = GateKey(operator.text, exprKey(arg0), exprKey(arg1), exprKey(arg2))
        gateCache[key]?.let { return it }
        val result = freshBool()
        output.add(form1(atomAssert, form2(atomEq, result, form3(operator, arg0, arg1, arg2))))
        if (gateCache.size < MAX_BV_GATE_CACHE_ENTRIES) gateCache[key] = result
        return result
    }

    private fun chargeEncodingWork(units: Long) {
        cancellation.polynomialSourceCheckpoint(units)
    }

    private fun retainDomains(value: Value, arguments: List<Value>, includeScalars: Boolean): Value {
        val domains = arguments.flatMap { argument ->
            when (argument) {
                is Value.Bits -> argument.domains
                is Value.Scalar ->
                    if (includeScalars && containsLog(argument.expression)) listOf(argument.expression) else emptyList()
            }
        }
        if (domains.isEmpty()) return value
        return when (value) {
            is Value.Bits -> value.copy(domains = value.domains + domains)
            is Value.Scalar -> {
                val bindings = domains.map { expression -> SExpr.SList(listOf(atom(freshName()), expression)) }
                value.copy(expression = form2(atomLet, SExpr.SList(bindings), value.expression))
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
        output.add(
            form1(atomAssert, if (activation == null) assertion else form3(atomIte, activation, assertion, one)),
        )
    }

    private fun containsLog(expression: SExpr): Boolean {
        if (!hasLog) return false
        listOf(expression).forEachNode({ cancellation.polynomialSourceCheckpoint(1) }) { node ->
            if (node !is SExpr.SList) return@forEachNode
            val first = node.items.firstOrNull()
            if (head(node) == "log" ||
                (first is SExpr.SList && head(first) == "as" &&
                    (first.items.getOrNull(1) as? SExpr.Atom)?.text?.let(::polynomialSymbol) == "log")
            ) return true
        }
        return false
    }

    private fun observeScalar(value: Value, activation: SExpr?): Value.Scalar {
        val scalar = value as? Value.Scalar ?: smtUnsupported("expected scalar observation")
        if (scalar.expression is SExpr.Atom &&
            (scalar.type == boolType || scalar.expression.text.toBigIntOrNull() == null)) return scalar
        val effectiveActivation = if (containsLog(scalar.expression)) activation else null
        val key = ScalarObservationKey(
            scalar.type,
            exprKey(scalar.expression),
            effectiveActivation?.let(::exprKey),
        )
        return scalarObservationCache.getOrPut(key) {
            val name = fresh(scalar.type.name)
            val equality = form2(atomEq, name, scalar.expression)
            if (effectiveActivation != null) assertGuarded(equality, effectiveActivation)
            else output.add(form1(atomAssert, equality))
            Value.Scalar(name, scalar.type)
        }
    }

    private fun isConstantValue(value: Value): Boolean = when (value) {
        is Value.Bits -> {
            if (value.allConstantState < 0) {
                value.allConstantState = if (value.bits.all { it == zero || it == one }) 1 else 0
            }
            value.allConstantState == 1
        }
        is Value.Scalar -> value.type == boolType && (value.expression == zero || value.expression == one)
    }

    private fun record(operator: String, indices: List<Int>, arguments: List<Value>, result: Value) {
        if (isConstantValue(result) && arguments.all(::isConstantValue)) return
        fun coordinate(value: Value): SmtBitVectorCoordinate = when (value) {
            is Value.Bits -> value.coordinateCache ?: SmtBitVectorCoordinate.Bits(
                value.bits.map { symbol(it) },
            ).also { value.coordinateCache = it }
            is Value.Scalar -> if (value.type == boolType) SmtBitVectorCoordinate.Boolean(symbol(value.expression))
            else SmtBitVectorCoordinate.Integer(symbol(value.expression))
        }
        checks.add(SmtBitVectorCheck(operator, indices, arguments.map(::coordinate), coordinate(result)))
    }

    private fun freshBool(): SExpr.Atom = atom(freshName()).also {
        output.add(form2(atomDeclareConst, it, atomBool))
    }

    private fun fresh(sort: String): SExpr.Atom {
        if (sort == "Bool") return freshBool()
        val sortAtom = if (sort == "Int") atomInt else atom(sort)
        return atom(freshName()).also { output.add(form2(atomDeclareConst, it, sortAtom)) }
    }

    private fun freshName(): String {
        cancellation.polynomialSourceCheckpoint(1)
        while (true) {
            if (nextName == Int.MAX_VALUE) {
                throw PolynomialSourceRepresentationDeclined("bitvector coordinates exceed representable count")
            }
            val candidate = "$BV_PREFIX${nextName++}"
            if (reserved.isEmpty() || candidate !in reserved) return candidate
        }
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

    private fun form1(operator: SExpr, a: SExpr): SExpr.SList = SExpr.SList(Form2(operator, a))

    private fun form2(operator: SExpr, a: SExpr, b: SExpr): SExpr.SList = SExpr.SList(Form3(operator, a, b))

    private fun form3(operator: SExpr, a: SExpr, b: SExpr, c: SExpr): SExpr.SList =
        SExpr.SList(Form4(operator, a, b, c))

    private fun form(operator: String, vararg arguments: SExpr): SExpr.SList =
        SExpr.SList(listOf(atom(operator)) + arguments)

    private companion object {
        const val BV_PREFIX = "@klause.bv."
        val COMMUTATIVE_BINARY_OPS = setOf(
            "=", "distinct",
            "bvand", "bvor", "bvxor", "bvnand", "bvnor", "bvxnor",
            "bvadd", "bvmul", "bvcomp", "bvuaddo", "bvsaddo", "bvumulo", "bvsmulo",
        )
    }
}

private class Form2(private val first: SExpr, private val second: SExpr) : AbstractList<SExpr>() {
    override val size: Int get() = 2

    override fun get(index: Int): SExpr = when (index) {
        0 -> first
        1 -> second
        else -> throw IndexOutOfBoundsException("index $index out of bounds for length 2")
    }
}

private class Form3(
    private val first: SExpr,
    private val second: SExpr,
    private val third: SExpr,
) : AbstractList<SExpr>() {
    override val size: Int get() = 3

    override fun get(index: Int): SExpr = when (index) {
        0 -> first
        1 -> second
        2 -> third
        else -> throw IndexOutOfBoundsException("index $index out of bounds for length 3")
    }
}

private class Form4(
    private val first: SExpr,
    private val second: SExpr,
    private val third: SExpr,
    private val fourth: SExpr,
) : AbstractList<SExpr>() {
    override val size: Int get() = 4

    override fun get(index: Int): SExpr = when (index) {
        0 -> first
        1 -> second
        2 -> third
        3 -> fourth
        else -> throw IndexOutOfBoundsException("index $index out of bounds for length 4")
    }
}
