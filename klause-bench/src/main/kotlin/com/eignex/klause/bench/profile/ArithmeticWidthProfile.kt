package com.eignex.klause.bench.profile

import com.eignex.klause.bench.catalog.ExternalCollections
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.util.numbers.BigFraction
import java.io.File
import java.lang.classfile.ClassFile
import java.lang.classfile.ClassTransform
import java.lang.classfile.CodeTransform
import java.lang.classfile.Opcode
import java.lang.classfile.instruction.InvokeInstruction
import java.lang.constant.ClassDesc
import java.lang.constant.MethodTypeDesc
import java.lang.reflect.Modifier
import java.math.BigInteger
import java.nio.file.Files
import java.util.concurrent.TimeUnit
import java.util.jar.JarEntry
import java.util.jar.JarFile
import java.util.jar.JarOutputStream

internal object ArithmeticWidthProfile {
    private val smoke = listOf(
        "smtlib/lra-rational.smt2", "smtlib/lira-wide-rational.smt2",
        "smtlib/lira-scoped-near-parallel.smt2", "smtlib/lra-scoped-near-parallel-unsat.smt2",
        "smtlib/lira-strict-chain.smt2", "smtlib/wide-divisibility.smt2",
        "qfnra-v1/core/algebraic/cubic-positive.smt2", "qfnra-v1/core/algebraic/irrational-tower.smt2",
        "qfnra-v1/core/exact/wide-exact-rational.smt2", "nonlinear-integer-cells-v1/annulus/closed-neighbor.smt2",
        "transcendental-linearization-v1/exp-support.smt2", "transcendental-confirmation-v1/shifted-oscillator.smt2",
        "opb/setcover-tiny.opb", "opb/sporttournament06.opb",
        "mps-linear-source-v1/bounded-mixed-decimal.mps", "mps-linear-source-v1/primal-point-wide.mps",
        "lp-component-split/cover-3x3.mps", "lp-component-split/dense-2x12.mps",
    )
    private val mip = listOf("flugpl.mps", "blend2.mps", "gen-ip002.mps", "mik-250-20-75-3.mps")

    // Keep the installed jars intact. Static observers take the original receiver as argument zero,
    // preserving the stack layout, virtual operation and result type at every observed call site.
    private val observer = ClassDesc.of(ArithmeticWidths::class.java.name)
    private val signatures = ArithmeticWidths::class.java.declaredMethods.mapNotNull { method ->
        val receiver = method.parameterTypes.firstOrNull()
        if (!Modifier.isStatic(method.modifiers) || receiver != BigInteger::class.java && receiver != BigFraction::class.java) {
            null
        } else {
            val descriptor = MethodTypeDesc.ofDescriptor(method.parameterTypes.joinToString("", "(", ")") {
                it.descriptorString()
            } + method.returnType.descriptorString())
            Triple(receiver.name.replace('.', '/'), method.name, descriptor.dropParameterTypes(0, 1).descriptorString()) to descriptor
        }
    }.toMap()

    private fun overlay(lib: File, jar: File) {
        val cf = ClassFile.of()
        var sites = 0
        val transform = ClassTransform.transformingMethodBodies(CodeTransform { builder, element ->
            val call = element as? InvokeInstruction
            val target = if (call?.opcode() == Opcode.INVOKEVIRTUAL) {
                signatures[Triple(call.owner().asInternalName(), call.name().stringValue(), call.type().stringValue())]
            } else null
            if (target == null) builder.with(element) else {
                builder.invokestatic(observer, requireNotNull(call).name().stringValue(), target)
                sites++
            }
        })
        JarOutputStream(jar.outputStream().buffered()).use { out ->
            for (file in lib.listFiles().orEmpty()) {
                if (file.extension != "jar" || !(file.name.startsWith("klause-") || file.name.startsWith("util-jvm-"))) continue
                JarFile(file).use { source ->
                    for (member in source.entries()) {
                        val path = member.name
                        if (!path.endsWith(".class") || !(path.startsWith("com/eignex/klause/") ||
                                path.startsWith("com/eignex/util/numbers/"))) continue
                        val bytes = source.getInputStream(member).use { it.readBytes() }
                        val contents = bytes.toString(Charsets.ISO_8859_1)
                        if ("java/math/BigInteger" !in contents && "com/eignex/util/numbers/BigFraction" !in contents) continue
                        val before = sites
                        val instrumented = cf.transformClass(cf.parse(bytes), transform)
                        if (before == sites) continue
                        out.putNextEntry(JarEntry(path))
                        out.write(instrumented)
                        out.closeEntry()
                    }
                }
            }
        }
        check(sites > 0)
        println("Observed call sites: $sites")
    }

    private fun source(path: String, scratch: File): File {
        if (path in smoke) return File("klause-bench/smoke-corpus", path).also { require(it.isFile) }
        require(path in mip)
        val collection = ExternalCollections.miplib2017
        val expected = requireNotNull(CorpusFetcher.knownIndex(collection)?.entry(path))
        val packed = CorpusFetcher.resolve(ProblemSource.External(collection, path + CorpusFiles.SUFFIX))
        val bytes = CorpusFiles.open(packed).use { it.readNBytes(expected.bytes.toInt() + 1) }
        check(bytes.size.toLong() == expected.bytes && sha256(bytes) == expected.sha256)
        return scratch.resolve(path).apply { writeBytes(bytes) }
    }

    @JvmStatic
    fun main(args: Array<String>) {
        val out = File(requireNotNull(System.getenv("OUT")))
        System.setProperty("klause.bench.corpusCache", requireNotNull(System.getenv("LAB_CORPUS")))
        val lib = File("klause-cli/build/install/klause-cli-jvm/lib").absoluteFile
        val scratch = Files.createTempDirectory("width-profile").toFile()
        try {
            val jar = scratch.resolve("observations.jar")
            overlay(lib, jar)
            val bench = File(ArithmeticWidths::class.java.protectionDomain.codeSource.location.toURI())
            val cp = listOf(jar, lib.resolve("*"), bench).joinToString(File.pathSeparator)
            val manifest = out.resolve("width-inputs.tsv")
            manifest.writeText("id\tsource\tmode\tsha256\texit\n")
            val files = if (args.isEmpty()) smoke + mip else args.toList()
            var index = 0
            for (path in files) {
                val input = try {
                    source(path, scratch)
                } catch (e: Exception) {
                    println("Unavailable $path: $e")
                    manifest.appendText("-\t$path\t-\t-\tmissing\n")
                    continue
                }
                val digest = sha256(input.readBytes())
                for (exact in if (path.endsWith(".mps")) listOf(false, true) else listOf(false)) {
                    val id = index++
                    val mode = if (exact) "exact" else "default"
                    val flags = if (exact) listOf("--exact") else emptyList()
                    val child = ProcessBuilder(
                        listOf(
                            File(System.getProperty("java.home"), "bin/java").path, "-Xmx2g", "-XX:ActiveProcessorCount=1",
                            "-cp", cp, ArithmeticWidths::class.java.name, out.resolve("width-$id.csv").absolutePath,
                            "-p", "1", "-r", "1", "-t", "8000",
                        ) + flags + input.absolutePath,
                    ).redirectErrorStream(true).redirectOutput(out.resolve("cli-$id.log")).start()
                    val code = if (child.waitFor(40, TimeUnit.SECONDS)) child.exitValue() else {
                        child.destroyForcibly().waitFor()
                        -1
                    }
                    val row = "$id\t$path\t$mode\t$digest\t$code"
                    manifest.appendText("$row\n")
                    println(row)
                }
            }
            check(index > 0)
        } finally {
            scratch.deleteRecursively()
        }
    }
}
