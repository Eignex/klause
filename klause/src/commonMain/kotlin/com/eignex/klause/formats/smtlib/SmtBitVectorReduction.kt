package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.BitVectorCircuit
import com.eignex.klause.lowering.BitVectorGates
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.theory.smt.LazyBvOpKind
import com.eignex.klause.theory.smt.bitsOf
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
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

private class SmtBitVectorReducer(private val source: List<SExpr>, cancellation: ExecutionControl) :
    SmtTermWalk<SmtBitVectorReducer.Value, SmtBitVectorReducer.Type>(cancellation) {
    sealed interface Type {
        data class Bits(val width: Int) : Type
        data class Scalar(val name: String) : Type
    }

    sealed interface Value {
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

    private data class WordOpKey(val operator: String, val operands: List<List<SExpr>>)

    private val boolType = Type.Scalar("Bool")
    private val intType = Type.Scalar("Int")
    private val realType = Type.Scalar("Real")
    private val output = ArrayList<SExpr>()
    private val bitNames = LinkedHashMap<String, List<String>>()
    private val reserved = HashSet<String>()
    private var hasLog = false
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
                    emitTopLevelAssertion(command.items[1])
                }
                "minimize", "maximize" -> {
                    if (command.items.size != 2) smtUnsupported("malformed SMT expression command")
                    val value = evaluate(command.items[1])
                    output.add(form(head(command)!!, scalar(value)))
                }
                "check-sat-assuming" -> {
                    val assumptions = command.items.getOrNull(1) as? SExpr.SList
                        ?: smtUnsupported("malformed check-sat-assuming")
                    val reduced = assumptions.items.map { scalar(evaluate(it)) }
                    output.add(form("check-sat-assuming", SExpr.SList(reduced)))
                }
                else -> output.add(command)
            }
        }
        return SmtBitVectorReduction(output.toList(), bitNames.toMap(), checks.toList())
    }

    private fun emitTopLevelAssertion(expression: SExpr) {
        if (!hasLog && expression is SExpr.SList) {
            when (head(expression)) {
                "=" -> if (expression.items.size == 3) {
                    val left = evaluate(expression.items[1])
                    val right = evaluate(expression.items[2])
                    if (left is Value.Bits || right is Value.Bits) {
                        emitBitwiseEquality(null, bits(left), bits(right))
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
                            val premise = scalar(evaluate(expression.items[index]))
                            if (premise == zero) return
                            if (premise != one) {
                                premiseGuards.add(premise)
                                guard = if (guard == one) premise else gates.and(guard, premise)
                                if (guard == zero) return
                            }
                        }
                        val left = evaluate(consequent.items[1])
                        val right = evaluate(consequent.items[2])
                        if (left is Value.Bits || right is Value.Bits) {
                            emitBitwiseEquality(guard.takeIf { it != one }, bits(left), bits(right))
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
        val value = evaluate(expression)
        output.add(form1(atomAssert, scalar(value)))
    }

    private fun emitBitwiseEquality(guard: SExpr?, left: List<SExpr>, right: List<SExpr>) {
        if (left.size != right.size) smtUnsupported("bitvector width mismatch")
        for (index in left.indices) {
            chargeEncodingWork(1)
            val a = left[index]
            val b = right[index]
            if (a == b) continue
            if ((a == zero && b == one) || (a == one && b == zero) || isComplement(a, b)) {
                output.add(form1(atomAssert, if (guard == null) zero else form1(atomNot, guard)))
                return
            }
        }
        for (index in left.indices) {
            val a = left[index]
            val b = right[index]
            if (a == b) continue
            val equality = form2(atomEq, a, b)
            output.add(form1(atomAssert, if (guard == null) equality else form2(atomImplies, guard, equality)))
        }
    }

    private fun declaration(command: SExpr.SList, function: Boolean) {
        val name = symbol(command.items.getOrNull(1))
        val key = polynomialSymbol(name)
        if (key in bindings) smtUnsupported("duplicate declaration '$name'")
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
        bindings[key] = SmtBinding(value)
    }

    private fun definition(command: SExpr.SList, constant: Boolean) {
        val name = polynomialSymbol(symbol(command.items.getOrNull(1)))
        if (name in bindings) smtUnsupported("duplicate definition '$name'")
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
        define(name, parameters.map { it.first }, parameters.map { it.second }, result, body)
    }

    override val retainsDomains: Boolean get() = hasLog

    override fun retain(value: Value, arguments: List<Value>): Value = retainDomains(value, arguments, true)

    override fun coerce(value: Value, sort: Type): Value {
        requireType(value, sort)
        return value
    }

    override fun share(value: Value): Value {
        if (value !is Value.Scalar) return value
        if (isTrivialSmtValue(value.expression)) return value
        if (hasLog && containsLog(value.expression)) return value
        return observeScalar(value, guard)
    }

    override fun literal(node: SExpr.Atom): Value? {
        val text = node.text
        return if (text in setOf("true", "false") || text.startsWith("#b") || text.startsWith("#x") ||
            text.firstOrNull()?.isDigit() == true) constant(node) else null
    }

    override fun unbound(node: SExpr.Atom): Value = constant(node)

    override fun application(node: SExpr.SList) {
        val arguments = node.items.drop(1)
        val qualified = node.items.firstOrNull() as? SExpr.SList
        if (qualified != null && head(qualified) == "as") {
            return schedule(SExpr.SList(listOf(qualifiedIdentifier(qualified)) + arguments))
        }
        val operator = head(node)
        val macro = operator?.let(::visible)?.macro
        when {
            operator == "as" -> schedule(qualifiedIdentifier(node))
            macro != null -> if (arguments.isEmpty()) callNullary(macro) else call(macro, arguments)
            operator == "ite" && hasLog && arguments.size == 3 -> guardedIte(node)
            operator == "_" -> push(indexedLiteral(node))
            else -> withOperands(arguments) { push(combineRetained(node, it)) }
        }
    }

    private fun qualifiedIdentifier(qualified: SExpr.SList): SExpr {
        if (qualified.items.size != 3) smtUnsupported("malformed qualified identifier")
        val identifier = qualified.items[1]
        if (identifier is SExpr.SList && head(identifier) != "_") {
            smtUnsupported("qualification requires an identifier")
        }
        coerceLater(type(qualified.items[2]))
        return identifier
    }

    private fun guardedIte(node: SExpr.SList) = withOperands(listOf(node.items[1])) { (condition) ->
        requireType(condition, boolType)
        val observed = observeScalar(condition, guard)
        val condExpr = scalar(observed)
        val whenTrue = activate(guard, condExpr)
        val whenFalse = activate(guard, gates.not(condExpr))
        push(observed)
        defer { push(combineRetained(node, pop(3))) }
        schedule(node.items[3], whenFalse)
        schedule(node.items[2], whenTrue)
    }

    private fun combineRetained(expression: SExpr.SList, arguments: List<Value>): Value {
        val result = combine(expression, arguments)
        if (!hasLog) return result
        if (head(expression) != "ite" || result !is Value.Bits) return retainDomains(result, arguments, false)
        val branches = arguments.drop(1).map { retainDomains(bool(one), listOf(it), false) }
        return retainDomains(result, listOf(Value.Scalar(form("ite", scalar(arguments[0]),
            scalar(branches[0]), scalar(branches[1])), boolType)), true)
    }

    private fun combine(expression: SExpr.SList, arguments: List<Value>): Value {
        val indexed = expression.items.firstOrNull() as? SExpr.SList
        if (indexed != null) return indexedOperation(indexed, arguments)
        val operator = head(expression) ?: smtUnsupported("missing operator")
        if (isSmtBitVectorOperator(operator)) {
            return bitVectorOperation(operator, arguments)
        }
        if (operator in setOf("=", "distinct") && arguments.any { it is Value.Bits }) {
            if (arguments.size < 2) smtUnsupported("bitvector equality requires at least two arguments")
            val bits = arguments.map(::bits)
            if (bits.any { it.size != bits[0].size }) smtUnsupported("bitvector width mismatch")
            val cacheKey = if (bits.size == 2) WordOpKey(operator, canonicalWords(true, bits, ::compareBits)) else null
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
            val condition = observeScalar(arguments[0], guard)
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
        if (operator in SMT_WORD_TO_INT_OPERATORS) {
            arity(arguments, 1)
            val result = observeScalar(
                Value.Scalar(integerValue(bits(arguments[0]), operator == "sbv_to_int"), intType),
                activation = null,
            )
            record(operator, emptyList(), arguments, result)
            return result
        }
        val word = SMT_WORD_OPERATORS[operator]
        if (word == null && operator != "concat") smtUnsupported("unknown bitvector operator '$operator'")
        val operands = arguments.map(::bits)
        if (!(word?.admits(arguments.size) ?: (arguments.size == 2))) smtUnsupported("wrong bitvector operator arity")
        if (word != null && operands.any { it.size != operands[0].size }) smtUnsupported("bitvector width mismatch")
        val key = WordOpKey(operator, canonicalWords(word?.commutative == true, operands, ::compareBits))
        wordOpCache[key]?.let { cached ->
            chargeEncodingWork(1)
            return cached
        }
        val result = if (word == null) {
            checkWidth(operands[0].size.toLong() + operands[1].size)
            Value.Bits(circuit.concat(operands[0], operands[1]))
        } else {
            val bits = word.build(operands, circuit::not) { kind, left, right ->
                when (kind) {
                    LazyBvOpKind.UDIV -> unsignedDivRemCached(left, right).first
                    LazyBvOpKind.UREM -> unsignedDivRemCached(left, right).second
                    else -> circuit.bitsOf(kind, left, right)
                }
            }
            val value = if (word.predicate) bool(bits.single()) else Value.Bits(bits)
            record(operator, emptyList(), arguments, value)
            value
        }
        wordOpCache[key] = result
        return result
    }

    private fun unsignedDivRemCached(left: List<SExpr>, right: List<SExpr>): Pair<List<SExpr>, List<SExpr>> =
        divRemCache.getOrPut(left to right) { circuit.unsignedDivRem(left, right) }

    private fun indexedOperation(indexed: SExpr.SList, arguments: List<Value>): Value {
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
            val argument = observeScalar(arguments[0], guard)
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

    private fun constant(expression: SExpr.Atom): Value {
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
        val words = smtBitVectorMagnitudeWords(digits, width) { cancellation.polynomialSourceCheckpoint(1) }
            ?: smtUnsupported("bitvector numeral exceeds its declared width")
        val bits = ArrayList<SExpr>(width)
        for (bit in 0 until width) {
            cancellation.polynomialSourceCheckpoint(1)
            bits.add(if (smtBitVectorWordBit(words, bit)) one else zero)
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

    private fun compareBits(left: SExpr, right: SExpr): Int = when {
        left == right -> 0
        left is SExpr.Atom && right is SExpr.Atom -> left.text.compareTo(right.text)
        else -> left.hashCode().compareTo(right.hashCode())
    }

    private fun exprKey(expression: SExpr): Any =
        if (expression is SExpr.Atom) expression.text else SmtExpressionIdentity(expression)

    private fun gate1(operator: SExpr.Atom, arg0: SExpr): SExpr =
        gate(GateKey(operator.text, exprKey(arg0))) { form1(operator, arg0) }

    private fun gate2(operator: SExpr.Atom, arg0: SExpr, arg1: SExpr): SExpr =
        gate(GateKey(operator.text, exprKey(arg0), exprKey(arg1))) { form2(operator, arg0, arg1) }

    private fun gate3(operator: SExpr.Atom, arg0: SExpr, arg1: SExpr, arg2: SExpr): SExpr =
        gate(GateKey(operator.text, exprKey(arg0), exprKey(arg1), exprKey(arg2))) { form3(operator, arg0, arg1, arg2) }

    private inline fun gate(key: GateKey, definition: () -> SExpr.SList): SExpr {
        gateCache[key]?.let { return it }
        val result = freshBool()
        output.add(form1(atomAssert, form2(atomEq, result, definition())))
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
