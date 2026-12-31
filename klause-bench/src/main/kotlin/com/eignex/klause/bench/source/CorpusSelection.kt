package com.eignex.klause.bench.source

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.Expected
import com.eignex.klause.bench.catalog.ExternalCollection
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import java.io.File
import kotlin.random.Random

// Family-aware selection: a capped run spreads across problem families instead of taking all of the first one.
internal object CorpusSelection {

    // Paths are relative to the corpus root.
    data class Discovered(
        val name: String,
        val mznRelPath: String,
        val dznRelPath: String? = null,
        // Set for flat corpora (e.g. XCSP3) whose family lives in the name rather than a directory.
        val familyKey: String? = null,
    ) {
        val family: String get() = familyKey ?: name.substringBefore('/')
    }

    data class Selection(
        val perFamily: Int? = null,
        val maxInstances: Int? = null,
        // When non-null, sample perFamily per family with this seed instead of taking the head.
        val sampleSeed: Long? = null,
    ) {
        companion object {
            fun fromProps(defaultPerFamily: Int? = null): Selection = Selection(
                perFamily = System.getProperty("klause.bench.select.perFamily")?.toIntOrNull() ?: defaultPerFamily,
                maxInstances = System.getProperty("klause.bench.select.max")?.toIntOrNull(),
                sampleSeed = System.getProperty("klause.bench.select.seed")?.toLongOrNull(),
            )
        }
    }

    sealed interface Layout {
        fun discover(paths: List<String>): List<Discovered>

        // A family can recur in several years with different models.
        data object MznChallenge : Layout {
            override fun discover(paths: List<String>): List<Discovered> {
                val years = paths.groupBy { it.substringBefore('/') }.filterKeys { it.toIntOrNull() != null }
                return interleave(years.toSortedMap().map { (year, members) ->
                    val families = members.groupBy { it.substringAfter('/').substringBefore('/') }
                    families.toSortedMap().asSequence().filterNot { it.key.startsWith('.') }
                        .flatMap { (family, files) -> instances("$year/$family", files) }
                })
            }

            private fun instances(family: String, paths: List<String>): List<Discovered> {
                // The model uses an undefined is_output annotation.
                if (family == "2010/depot_placement") return emptyList()
                val files = paths.filter { it.count { c -> c == '/' } in 2..4 }
                val models = files.filter { it.endsWith(".mzn") }
                if (models.isEmpty()) return emptyList()
                val direct = models.filter { it.substringBeforeLast('/') == family }
                val model = pickPrimaryMzn(family.substringAfter('/'), direct.ifEmpty { models })
                val data = files.filter { it.endsWith(".dzn") || it.endsWith(".json") }.sorted()
                if (data.isNotEmpty()) {
                    return data.map { Discovered(it.substringBeforeLast('.'), model, it, family) }
                }
                // The 2026 archive publishes parameterized models without their instance data.
                if (family.startsWith("2026/")) return emptyList()
                return listOf(Discovered(model.removeSuffix(".mzn"), model, familyKey = family))
            }
        }

        data class FlatMzn(val subDir: String) : Layout {
            override fun discover(paths: List<String>): List<Discovered> {
                val available = paths.toHashSet()
                val prefix = if (subDir.isEmpty()) "" else "$subDir/"
                return paths.filter { it.startsWith(prefix) && !it.startsWith("${prefix}lib/") && it.endsWith(".mzn") }
                    .sorted().map { model ->
                        val stem = model.removeSuffix(".mzn")
                        Discovered(stem.removePrefix(prefix), model, "$stem.dzn".takeIf { it in available })
                    }
            }
        }

        // Single-file instances without data pairing. A corpus whose family lives in the filename passes familyOf
        // (XCSP3 series prefixes), so per-family sampling spans series instead of near-identical parameterizations.
        // A `*.ext.zst` file is the same instance compressed; when both exist it is listed once, compressed.
        data class Flat(
            val subDir: String,
            val ext: String,
            val familyOf: (String) -> String = { it.substringBefore('/') },
        ) : Layout {
            override fun discover(paths: List<String>): List<Discovered> {
                val prefix = if (subDir.isEmpty()) "" else "$subDir/"
                return paths.filter { it.startsWith(prefix) && CorpusFiles.plainPath(it).endsWith(".$ext") }
                    .sortedWith(CorpusFiles.storedFirst)
                    .map { path ->
                        val name = CorpusFiles.plainPath(path.removePrefix(prefix)).removeSuffix(".$ext")
                        Discovered(name, path, familyKey = familyOf(name))
                    }.distinctBy { it.name }
            }

            fun member(name: String): String {
                require(name.isNotBlank() && name.length <= 2048)
                require(name.split('/').none { it.isEmpty() || it == "." || it == ".." })
                require(name.none { it == '\\' || it.code < 32 || it.code == 127 })
                return if (subDir.isEmpty()) "$name.$ext" else "$subDir/$name.$ext"
            }

            fun named(names: List<String>, contains: (String) -> Boolean) = names.distinct().mapNotNull { name ->
                val path = member(name)
                val packed = path + CorpusFiles.SUFFIX
                when {
                    contains(packed) -> Discovered(name, packed, familyKey = familyOf(name))
                    contains(path) -> Discovered(name, path, familyKey = familyOf(name))
                    else -> null
                }
            }
        }
    }

    fun select(
        collection: ExternalCollection,
        layout: Layout,
        selection: Selection,
        category: Category,
        format: Format = Format.MINIZINC,
        expected: ((File) -> Expected)? = null,
    ): List<ProblemRef> {
        val discovered = layout.discover(CorpusFetcher.paths(collection))
        require(discovered.isNotEmpty()) { "corpus '${collection.id}' yielded no instances under '$layout'" }
        return references(collection, applySelection(discovered, selection), category, format, expected)
    }

    // Missing members stay absent so the caller's missing-set-member check reports them.
    fun named(
        collection: ExternalCollection,
        layout: Layout.Flat,
        names: List<String>,
        category: Category,
        format: Format,
    ): List<ProblemRef> {
        val index = CorpusFetcher.knownIndex(collection)
        val discovered = if (index != null) {
            layout.named(names) { index.entry(it) != null }
        } else {
            layout.named(names, CorpusFetcher.paths(collection).toHashSet()::contains)
        }
        return references(collection, discovered, category, format, null)
    }

    private fun references(
        collection: ExternalCollection,
        discovered: List<Discovered>,
        category: Category,
        format: Format,
        expected: ((File) -> Expected)?,
    ): List<ProblemRef> =
        discovered.map { d ->
            ProblemRef(
                name = d.name,
                format = format,
                source = ProblemSource.External(collection, d.mznRelPath),
                category = category,
                expected = expected?.let { parse ->
                    CorpusFetcher.materialized(collection, d.mznRelPath)?.let(parse)
                } ?: Expected.Unknown,
                data = d.dznRelPath?.let { ProblemSource.External(collection, it) },
                license = collection.license,
                family = d.family,
            )
        }

    fun applySelection(all: List<Discovered>, sel: Selection): List<Discovered> =
        sample(all, sel, Discovered::family)

    // Filter lazily so an overall cap stops even partway through a round of families.
    fun <T> sample(
        all: List<T>,
        selection: Selection,
        family: (T) -> String,
        defaultCap: (T) -> Int? = { null },
        balance: ((T) -> Any)? = null,
        accept: (T) -> Boolean = { true },
    ): List<T> {
        val families = all.groupBy(family).values.map { members ->
            val cap = selection.perFamily ?: defaultCap(members.first())
            val seed = selection.sampleSeed
            val ordered = if (cap != null && seed != null) members.shuffled(Random(seed)) else members
            val eligible = ordered.asSequence().filter(accept)
            if (cap == null) eligible else eligible.take(cap)
        }
        if (balance == null) return interleave(families, selection.maxInstances)
        val formats = families.flatMap { it }.groupBy(balance).values
        val groups = formats.map { members ->
            interleave(members.groupBy(family).values.map { it.asSequence() }).asSequence()
        }
        return interleave(groups, selection.maxInstances)
    }

    private fun <T> interleave(groups: List<Sequence<T>>, max: Int? = null): List<T> = buildList {
        require(max == null || max >= 0)
        val active = ArrayDeque(groups.map { it.iterator() })
        while (active.isNotEmpty() && size != max) {
            val group = active.removeFirst()
            if (group.hasNext()) {
                add(group.next())
                active.addLast(group)
            }
        }
    }

    fun pickPrimaryMzn(familyName: String, candidates: List<String>): String {
        val family = familyName.lowercase()
        val preferred = listOf(family, "${family}_model", "model", "main")
        return candidates.sorted().minBy { path ->
            val name = path.substringAfterLast('/').removeSuffix(".mzn").lowercase()
            val rank = preferred.indexOf(name)
            when {
                rank >= 0 -> rank
                name.startsWith(family) && !name.startsWith("mznc") -> preferred.size
                else -> preferred.size + 1
            }
        }
    }
}
