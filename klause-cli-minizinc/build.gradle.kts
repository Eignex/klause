plugins {
    id("com.eignex.cli")
}

eignexCli {
    mainClass.set("com.eignex.klause.cli.minizinc.MiniZincMainKt")
    entryPoint.set("com.eignex.klause.cli.minizinc.main")
    appName.set("Klause MiniZinc")
    appId.set("com.eignex.klause.minizinc")
    releaseAssetPrefix.set("klause-minizinc")
}

// Embeds the MiniZinc predicate library so `minizinc install` works from a standalone binary.
val mznLibSourceDir = rootProject.layout.projectDirectory.dir("klause-mzn-lib/share/minizinc/klause")
val embeddedMznLibDir = layout.buildDirectory.dir("generated/mznLib/kotlin")

val generateEmbeddedMznLib = tasks.register("generateEmbeddedMznLib") {
    group = "build"
    description = "Embeds klause-mzn-lib predicate files into Kotlin source for `klause minizinc install`."
    val srcDir = mznLibSourceDir
    val outDir = embeddedMznLibDir
    inputs.dir(srcDir).withPathSensitivity(PathSensitivity.RELATIVE)
    outputs.dir(outDir)
    doLast {
        fun escapeChunks(text: String): List<String> {
            val chunks = mutableListOf<String>()
            val current = StringBuilder()
            for (ch in text) {
                val escaped = when (ch) {
                    '\\' -> "\\\\"
                    '"' -> "\\\""
                    '$' -> "\\$"
                    '\n' -> "\\n"
                    '\r' -> "\\r"
                    '\t' -> "\\t"
                    else -> ch.toString()
                }
                if (current.length + escaped.length > 80) {
                    chunks += current.toString()
                    current.clear()
                }
                current.append(escaped)
            }
            if (current.isNotEmpty() || chunks.isEmpty()) chunks += current.toString()
            return chunks
        }
        val mznFiles = srcDir.asFile.listFiles()
            ?.filter { it.isFile && it.extension == "mzn" }
            ?.sortedBy { it.name }
            ?: emptyList()
        val target = outDir.get().asFile.resolve("com/eignex/klause/cli/minizinc/EmbeddedMznLib.kt")
        target.parentFile.mkdirs()
        target.writeText(
            buildString {
                appendLine("@file:Suppress(\"StringShouldBeRawString\")")
                appendLine()
                appendLine("package com.eignex.klause.cli.minizinc")
                appendLine()
                appendLine("import com.eignex.klause.InternalKlauseApi")
                appendLine()
                appendLine("@InternalKlauseApi")
                appendLine("object EmbeddedMznLib {")
                appendLine("    val files: Map<String, String> = linkedMapOf(")
                for (file in mznFiles) {
                    val chunks = escapeChunks(file.readText(Charsets.UTF_8))
                    appendLine("        \"${file.name}\" to listOf(")
                    for (chunk in chunks) {
                        appendLine("            \"$chunk\",")
                    }
                    appendLine("        ).joinToString(\"\"),")
                }
                appendLine("    )")
                appendLine("}")
            },
            Charsets.UTF_8,
        )
    }
}

kotlin {
    sourceSets {
        commonMain {
            kotlin.srcDir(generateEmbeddedMznLib)
            dependencies {
                api(project(":klause-cli-solver"))
                implementation(project(":klause-format-flatzinc"))
                implementation("co.touchlab:kermit:2.1.0")
            }
        }
        jvmTest.dependencies {
            implementation(project(path = ":klause-cli-core", configuration = "jvmTestSupport"))
            implementation(project(path = ":klause-cli-solver", configuration = "jvmTestSupport"))
        }
    }
}
