package com.eignex.klause.bench.profile

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.lab.configureLabPaths
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.io.File
import java.math.BigDecimal
import java.math.RoundingMode
import java.util.Base64

internal object FiniteMpsRootWitnessReplay {
    @JvmStatic
    fun main(args: Array<String>) {
        val options = args.associate { it.substringBefore('=') to it.substringAfter('=') }
        require(options.keys == setOf("suite", "problem", "sha256", "cutoff", "witness64"))
        configureLabPaths()
        val reference = Catalog.uncapped(options.getValue("suite")).problems.single { it.name == options.getValue("problem") }
        val file = CorpusFetcher.resolve(reference.source)
        val bytes = CorpusFiles.open(file).use { FinitePortfolioLpCapture.readSource(options, it) }
        val tolerance = SourceTolerance(absolute = SemanticRational.of(bigIntOf(1), bigIntOf(10_000_000)))
        val gap = OptimalityTolerance(tolerance.absolute, SemanticRational.of(bigIntOf(1), bigIntOf(10_000)))
        val source = checkNotNull(Mps.parse(bytes.decodeToString(), SemanticOverrides(
            feasibilityTolerance = tolerance, optimalityTolerance = gap,
        )).toLinearSourceProblem())
        val policy = source.semantics.effective
        check(policy.numericAuthority == NumericAuthority.BINARY64_LITERALS)
        check(policy.feasibilityTolerance == tolerance && policy.optimalityTolerance == gap)
        check(source.objective?.sense == ObjectiveSense.MINIMIZE)
        val cutoff = fraction(options.getValue("cutoff"))
        val witnessBytes = Base64.getDecoder().decode(options.getValue("witness64"))
        val fields = witnessBytes.decodeToString().trim().split(Regex("\\s+"))
        require(fields.first() == "v" && fields.size == source.variables.size + 1)
        val named = fields.drop(1).associate { it.substringBefore('=') to it.substringAfter('=') }
        require(named.size == source.variables.size)
        val values = source.variables.map { fraction(named.getValue(it.name)) }
        val out = File(requireNotNull(System.getenv("OUT"))).apply { mkdirs() }
        val inputs = listOf(null, 7, 6)
        for ((index, places) in inputs.withIndex()) {
            val point = if (places == null) {
                values
            } else {
                values.mapIndexed { column, value ->
                    if (source.variables[column].integer) value
                    else decimalFraction(BigDecimal(value.num.toString())
                        .divide(BigDecimal(value.den.toString()), places, RoundingMode.HALF_EVEN))
                }
            }
            val witness = source.checkMpsWitness(point)
            val objective = witness?.objective
            val report = buildJsonObject {
                put("sourceSha256", sha256(bytes))
                put("witnessSha256", sha256(witnessBytes))
                put("literalAuthority", policy.numericAuthority.name)
                put("sourceFeasibilityAbsolute", "1/10000000")
                put("sourceFeasibilityRelative", "0/1")
                put("sourceOptimalityAbsolute", "1/10000000")
                put("sourceOptimalityRelative", "1/10000")
                put("cutoff", cutoff.toString())
                put("realDecimalPlaces", places)
                put("nativeWitnessAccepted", witness != null)
                put("nominallyExact", witness?.exact)
                put("objective", objective?.toString())
                put("strictlyBelowCutoff", objective?.let { it < cutoff })
            }
            out.resolve("point-$index.json").writeText("$report\n")
            if (witness != null) {
                out.resolve("point-$index.txt").writeText(source.variables.zip(witness.values)
                    .joinToString(" ", prefix = "v ", postfix = "\n") { (variable, value) -> "${variable.name}=$value" })
            }
            println(report)
        }
    }

    private fun fraction(text: String): BigFraction {
        val terms = text.split('/')
        if (terms.size == 2) return BigFraction.of(parseBigInt(terms[0]), parseBigInt(terms[1]))
        require(terms.size == 1)
        return decimalFraction(BigDecimal(text))
    }

    private fun decimalFraction(decimal: BigDecimal): BigFraction {
        val scale = decimal.scale().coerceAtLeast(0)
        val numerator = decimal.movePointRight(scale).toBigIntegerExact()
        return BigFraction.of(parseBigInt(numerator.toString()), parseBigInt("1" + "0".repeat(scale)))
    }
}
