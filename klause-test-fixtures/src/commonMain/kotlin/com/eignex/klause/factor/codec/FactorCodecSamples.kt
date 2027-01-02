package com.eignex.klause.factor.codec

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.DivisionConvention
import com.eignex.klause.factor.arithmetic.ExactRealEquality
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.arithmetic.WideAffineInt
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.AllDifferentTuples
import com.eignex.klause.factor.global.BinPacking
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.factor.global.Increasing
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.factor.global.LexLess
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.global.Sort
import com.eignex.klause.factor.global.ValuePrecedeChain
import com.eignex.klause.factor.scheduling.BoxPacking
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.Table
import com.eignex.klause.factor.tree.RootedTree
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.model.PbOp
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.real.RationalInterval
import com.eignex.klause.util.real.RationalPolynomial
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.shl

// One factor or more per built-in codec, over 6 Booleans, 6 integers in [-10, 10] and 4 reals in [-5, 5].

@InternalKlauseApi
val sampleWide = bigIntOf(1) shl 100

private val wide = sampleWide

private fun lit(variable: Int, positive: Boolean = true) = Lit.make(variable, positive)

private fun ratio(num: Long, den: Long) = BigFraction.of(bigIntOf(num), bigIntOf(den))

@InternalKlauseApi
fun factorCodecSamples(): List<Pair<String, Factor>> = listOf(
    "exactRealEquality" to ExactRealEquality(
        SourceRealId(0),
        ExactRealValue(
            ExactRealExpression.Function(
                ExactRealFunction.EXP,
                ExactRealExpression.Algebraic(
                    AlgebraicReal(
                        RationalPolynomial(listOf(BigFraction.ONE.negated(), BigFraction.ONE)),
                        1,
                        RationalInterval(BigFraction.ONE, BigFraction.ONE),
                    ),
                ),
            ),
            certified = false,
        ),
    ),
    "clause" to Clause(intArrayOf(lit(0), lit(1, false))),
    "cardinality" to Cardinality(intArrayOf(lit(0), lit(1), lit(2)), 1, 2),
    "xor" to Xor(intArrayOf(lit(0), lit(1), lit(2, false)), 1),
    "gaussianXor" to GaussianXor(listOf(Xor(intArrayOf(lit(0), lit(1)), 1), Xor(intArrayOf(lit(1), lit(2)), 0))),
    "pseudoBoolean" to PseudoBoolean(longArrayOf(3, -5), intArrayOf(lit(0), lit(1, false)), PbOp.LE, 2),
    "reifiedCardinality" to ReifiedCardinality(5, intArrayOf(lit(0), lit(1)), 1, 2),
    "reifiedPseudoBoolean" to ReifiedPseudoBoolean(
        5, arrayOf(wide, bigIntOf(-3)), intArrayOf(lit(0), lit(1)), PbOp.GE, bigIntOf(7),
    ),
    "linear" to Linear(longArrayOf(2, -3), intArrayOf(0, 1), LinearOp.GE, 4),
    "linear" to Linear(intArrayOf(0, 1), arrayOf(wide, bigIntOf(-1)), LinearOp.EQ, wide),
    "linear" to Linear(
        intArrayOf(0), doubleArrayOf(0.5), intArrayOf(1), doubleArrayOf(-1.25), LinearOp.LE, 2.5, true,
    ),
    "linear" to Linear.exact(
        intArrayOf(Term.ofIntVar(0), Term.ofRealVar(1)),
        listOf(ratio(1, 3), BigFraction.ONE),
        LinearOp.GE,
        ratio(5, 2),
        strict = true,
        reification = Linear.Reification.EQUIVALENT,
        activatorLit = Lit.make(3, true),
    ),
    "linear" to Linear.exactInterval(
        intArrayOf(Term.ofRealVar(1), Term.ofIntVar(0)),
        listOf(BigFraction.ONE, ratio(1, 3)),
        ratio(1, 2),
        ratio(5, 2),
    ),
    "linear" to Linear.realInterval(
        intArrayOf(), doubleArrayOf(), intArrayOf(2, 0, 2), doubleArrayOf(0.5, -1.25, 0.125), -2.0, 3.0,
    ),
    "linear" to Linear.exact(
        intArrayOf(Term.ofIntVar(1)),
        listOf(BigFraction.ONE),
        LinearOp.LE,
        BigFraction.ofLong(4),
        reification = Linear.Reification.IMPLIED,
        activatorLit = Lit.make(2, true),
    ),
    "linear" to Linear.exactInterval(
        intArrayOf(Term.ofIntVar(1)),
        listOf(BigFraction.ONE),
        ratio(1, 3),
        ratio(3, 2),
        reification = Linear.Reification.IMPLIED,
        activatorLit = Lit.make(2, false),
    ),
    "linear" to Linear.reified(
        Lit.make(1, true), intArrayOf(0), doubleArrayOf(1.5), intArrayOf(0), doubleArrayOf(-0.25),
        LinearOp.LE, 3.75, true,
    ),
    "comparisonClause" to ComparisonClause(intArrayOf(0, 1), arrayOf(LinearOp.LE, LinearOp.GE), longArrayOf(3, -2)),
    "product" to Product(0, 1, 2),
    "power" to Power(0, 2, 1),
    "power" to Power(Power.Coordinate.Real(SourceRealId(0)), 3, Power.Coordinate.Real(SourceRealId(1))),
    "realFunction" to RealFunction(RealFunction.Kind.EXP, 0, 1),
    "product" to Product.mixed(0, 0, 1),
    "product" to Product.real(0, 1, 2),
    "product" to Product.realQuotient(0, 1, 2),
    "product" to Product.real(
        0, 1, 2, 0, doubleArrayOf(0.5, -1.0), intArrayOf(lit(0), lit(1, false)),
    ),
    "abs" to Abs(0, 1),
    "abs" to Abs.real(0, 1),
    "abs" to Abs(
        WideAffineInt(mapOf(0 to wide, 1 to bigIntOf(-2)), bigIntOf(3)),
        WideAffineInt(mapOf(2 to BIG_ONE), BIG_ZERO),
    ),
    "arrayMinMax" to ArrayMinMax(0, intArrayOf(1, 2, 2), true),
    "arrayMinMax" to ArrayMinMax.real(0, intArrayOf(1, 2), false),
    "divMod" to DivMod(0, 1, 2, 3),
    "divMod" to DivMod(0, wide, 1, 2, DivisionConvention.EUCLIDEAN),
    "divMod" to DivMod(
        WideAffineInt(mapOf(0 to wide), BIG_ONE),
        bigIntOf(7),
        WideAffineInt(mapOf(1 to BIG_ONE), BIG_ZERO),
        WideAffineInt(mapOf(2 to BIG_ONE), BIG_ZERO),
    ),
    "realFiniteDomain" to RealFiniteDomain(0, doubleArrayOf(1.5, -0.0, 0.1)),
    "allDifferent" to AllDifferent(
        intArrayOf(0, 1, 2), intArrayOf(lit(0), lit(1), lit(2)), longArrayOf(0, -4), boundsConsistent = true,
    ),
    "allDifferentTuples" to AllDifferentTuples(listOf(intArrayOf(0, 1), intArrayOf(2, 3))),
    "allDifferent" to AllDifferent(
        listOf(
            AllDifferent.Operand(
                intArrayOf(Term.ofIntVar(0), Term.ofLit(lit(1, false))),
                listOf(BigFraction.ONE, ratio(1, 2)),
                ratio(-1, 3),
            ),
            AllDifferent.Operand(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ofInteger(wide))),
        ),
        activator = 2,
    ),
    "globalCardinality" to GlobalCardinality(intArrayOf(0, 1, 2), longArrayOf(1, 2), countVars = intArrayOf(3, 4)),
    "globalCardinality" to GlobalCardinality(
        intArrayOf(0, 1),
        longArrayOf(Long.MIN_VALUE, Long.MAX_VALUE),
        countLow = intArrayOf(0, 1),
        countHigh = intArrayOf(1, 2),
        closed = true,
        presents = intArrayOf(lit(0), lit(1)),
    ),
    "nValue" to NValue(2, intArrayOf(0, 1, 2), NValue.Mode.AtMost, exceptSet = longArrayOf(0)),
    "reified" to Reified(
        5,
        NValue(
            2, intArrayOf(0, 1), NValue.Mode.AtLeast,
            presents = intArrayOf(lit(0), lit(1)), exceptSet = longArrayOf(0),
        ),
    ),
    "increasing" to Increasing(intArrayOf(0, 1, 2), true),
    "sort" to Sort(intArrayOf(0, 1), intArrayOf(2, 3)),
    "valuePrecedeChain" to ValuePrecedeChain(
        longArrayOf(Long.MIN_VALUE, 0L, Long.MAX_VALUE),
        intArrayOf(0, 1, 2),
        covered = true,
    ),
    "lexLess" to LexLess(intArrayOf(0, 1), intArrayOf(2, 3), false),
    "inverse" to Inverse(intArrayOf(0, 1), intArrayOf(2, 3), 1, 0),
    "circuit" to Circuit(intArrayOf(0, 1, 2), subcircuit = true),
    "binPacking" to BinPacking(intArrayOf(0, 1), longArrayOf(2, 3), 4),
    "rootedTree" to RootedTree(
        from = intArrayOf(0, 1),
        to = intArrayOf(1, 2),
        root = 3,
        nodes = intArrayOf(lit(0), lit(1, false), lit(2)),
        edges = intArrayOf(lit(3), lit(4)),
    ),
    "cumulative" to Cumulative(
        intArrayOf(0, 1), longArrayOf(2, 3), longArrayOf(1, 1), 2,
        durationVars = intArrayOf(2, 3), resourceVars = intArrayOf(4, 5), capacityVar = 5,
    ),
    "boxPacking" to BoxPacking(3, intArrayOf(0, 1, 2, 3, 4, 5), intArrayOf(3, 4, 5, 0, 1, 2), true),
    "diffn" to Diffn(intArrayOf(0, 1), intArrayOf(2, 3), longArrayOf(1, 2), longArrayOf(2, 1), nonStrict = true),
    "element" to Element(0, 1, longArrayOf(Long.MIN_VALUE, 0, Long.MAX_VALUE), false, 0),
    "element" to Element(0, 1, longArrayOf(2, 3), true),
    "element" to Element.real(0, 1, intArrayOf(2, 3), 1),
    "element" to Element.real(0, 1, doubleArrayOf(-0.5, 1e-300), 0),
    "table" to Table(intArrayOf(0, 1), longArrayOf(1, 2, 3, 4), longArrayOf(1, 5, 3, 4)),
    "conflictTable" to ConflictTable(intArrayOf(0, 1), longArrayOf(1, 2, 3, 4), longArrayOf(1, 5, 3, 4)),
    "mdd" to Mdd(
        intArrayOf(0, 1), intArrayOf(2, 2, 2), intArrayOf(0, 6), longArrayOf(0, 10, 0, 0, 20, 1), 0, intArrayOf(1), 3,
    ),
    "mdd" to Mdd(intArrayOf(0), intArrayOf(1, 1), intArrayOf(0, 1), longArrayOf(0, 5, 0), 0, intArrayOf(0), 3),
    "symmetryHandling" to SymmetryHandling(listOf(intArrayOf(1, 0, 2, 3, 4, 5) to intArrayOf(0, 1, 2, 3, 4, 5))),
)
