package com.eignex.klause.bench.catalog

internal object CatalogTables {
    val suites: List<Suite> by lazy {
        table("fixtures.tsv").split("\n# ").drop(1).map { block ->
            val rows = block.lines().map { it.split('\t') }
            val (id, description) = rows.first().also { require(it.size == 2) { it } }
            val entries = rows.drop(1)
            require(entries.isNotEmpty() && entries.all { it.size == 8 }) { id }
            Suite(id, description, entries.map { row ->
                val (name, format, category, verdict, model) = row
                ProblemRef(
                    name, Format.valueOf(format), vendored(model),
                    Category.valueOf(category), expected(verdict),
                    data = row[5].takeIf(String::isNotEmpty)?.let(::vendored),
                    tags = row[6].split(',').filter(String::isNotEmpty).toSet(),
                    license = row[7],
                )
            })
        }
    }

    val sat by lazy {
        table("satcomp.tsv").lines().drop(1).map { it.split('\t') }.groupBy(
            { it.first() },
            { (_, hash, family, name, verdict) -> GbdInstance(hash, family, name, expected(verdict)) },
        )
    }

    private fun table(name: String) = requireNotNull(javaClass.getResourceAsStream(name))
        .bufferedReader().use { it.readText().trimEnd().replace("\r\n", "\n") }

    private fun vendored(path: String) =
        if (path.startsWith("klause-mzn-lib/")) ProblemSource.Vendored(path) else corpus(path)

    private fun expected(value: String) = when (value) {
        "Sat" -> Expected.Sat
        "Unsat" -> Expected.Unsat
        "Unknown" -> Expected.Unknown
        else -> Expected.Opt(value.toLong())
    }
}
