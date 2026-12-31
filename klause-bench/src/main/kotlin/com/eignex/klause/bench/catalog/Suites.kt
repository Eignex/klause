package com.eignex.klause.bench.catalog

import com.eignex.klause.bench.source.CorpusSelection
import com.eignex.klause.bench.source.CorpusSelection.Layout.Flat
import com.eignex.klause.bench.source.LibminizincExpected
import java.io.File

internal object Suites {
    val dynamic: List<DynamicSuite> by lazy {
        listOf(
            miniZincSuite(
                "mzn-bench", "MiniZinc Challenge benchmarks, every year 2008-present (fetched; 1/family by default)",
                ExternalCollections.minizincChallenge, CorpusSelection.Layout.MznChallenge, Category.OPTIMIZATION,
            ),
            miniZincSuite(
                "libminizinc-tests", "libminizinc compiler test suite (fetched; 1/family by default)",
                ExternalCollections.libminizincTests, CorpusSelection.Layout.FlatMzn("tests/spec/unit"),
                expected = LibminizincExpected::parse,
            ),
            miniZincSuite(
                "hakank", "hakank MiniZinc collection (fetched; 1/family by default)",
                ExternalCollections.hakank, CorpusSelection.Layout.FlatMzn("minizinc"),
            ),
        ) + ExternalCollections.smtlibArithmetic.map(::smtSuite) + listOf(
            lifecycleSuite(
                "lp-lifecycle", "Pinned original MPS exact-claim lifecycle controls",
                "afiro", "adlittle", "atwood0", "avgas",
            ),
            lifecycleSuite("lp-lifecycle-heldout", "Pinned original linear MPS held-out controls", "avgas", "blending"),
            lifecycleSuite("lp-lifecycle-reuse", "Pinned original mixed-integer MPS reuse control", "egout"),
            mpsSuite(
                ExternalCollections.miplib2017,
                "MIPLIB 2017 collection (fetched per-instance, ~1065 .mps; 1/family by default)",
                defaultPerFamily = 1,
            ),
            combinedSuite(
                "dimacs-classic",
                "SATLIB classic structured DIMACS CNF — diverse, small Boolean set " +
                    "(aim/jnh/dubois/parity/inductive-inference/pigeon-hole/all-interval)",
                ExternalCollections.dimacsClassic, Format.DIMACS, groupByCollection = false,
            ),
            mpsSuite(
                ExternalCollections.miplib2010,
                "MIPLIB 2010 collection (fetched, ~361 .mps; 1/family by default)",
                directory = "miplib2010-1.1.3/instances/miplib2010",
                defaultPerFamily = 1,
            ),
            mpsSuite(ExternalCollections.miplib2003, "MIPLIB 2003 (fetched, 60 .mps)"),
            mpsSuite(
                ExternalCollections.miplib3,
                "MIPLIB 3 (fetched, 65 .mps)",
                directory = "miplib3",
                id = "miplib3",
            ),
            combinedSuite(
                "orlib",
                "OR-Library MIP classes, converted to MPS: set covering, airline set partitioning, " +
                    "warehouse location, " +
                    "generalised assignment, multidimensional knapsack, bin packing, aircraft landing (fetched, ~600)",
                ExternalCollections.orLibrary.map { it to Category.OPTIMIZATION }, Format.MPS,
            ),
            combinedSuite(
                "satlib",
                "Every SATLIB instance: the structured families and every random-3SAT set, uf=SAT / uuf=UNSAT " +
                    "(fetched, ~6600; one family per set)",
                ExternalCollections.satlib, Format.DIMACS,
            ),
            pinnedSatSuite(
                "satcomp-compact-v1",
                "SAT Competition 2022-24 main-track CNF Kissat decides in 5-120 s: 40 pinned instances, " +
                    "one per family, 20 SAT / 20 UNSAT (fetched from GBD, ~13MB)",
            ),
            pinnedSatSuite(
                "satcomp-medium-v1",
                "SAT Competition 2015-26 main-track medium CNFs (GBD baseline <=60 s or reference entry 0.05-10 s): " +
                    "100 pinned instances across 50 families, 50 SAT / 50 UNSAT (fetched from GBD, ~20MB)",
            ),
            pinnedSatSuite(
                "satcomp-xor-v1",
                "SAT Competition graph XOR CNFs: 17 pinned satisfiable original and camouflaged encodings",
            ),
            pbSuite(
                "pb-comp", "Pseudo-Boolean Competition 2024 selected OPB set (fetched; 1/family by default)",
                ExternalCollections.pbComp2024, "PB24",
            ),
            pbSuite(
                "pb-comp-wbo", "Pseudo-Boolean Competition 2024 WBO soft-constraint set (fetched; 1/family)",
                ExternalCollections.pbComp2024, "PB24", extension = "wbo",
            ),
            pbSuite(
                "pb-comp-2025", "Pseudo-Boolean Competition 2025 selected OPB set (fetched; 1/family by default)",
                ExternalCollections.pbComp2025, "PB25",
            ),
            pbSuite(
                "pb07-opb",
                "PB'07 native pseudo-Boolean OPB benchmarks (fetched, 487 crafted instances; " +
                    "optimization/decision, linear + non-linear)",
                ExternalCollections.pb07Other, "normalized-PB07", defaultPerFamily = null,
            ),
            xcspSuite("COP", 1000, Category.OPTIMIZATION),
            xcspSuite("CSP", 800, Category.CSP),
            maxsatSuite("unweighted", ExternalCollections.maxsatExactUnweighted),
            maxsatSuite("weighted", ExternalCollections.maxsatExactWeighted),
            ArchiveSuite(
                "maxsat-maxcut",
                "MaxSAT LIB weighted MaxCut instances (fetched; compact family archive)",
                ExternalCollections.maxsatLibMaxcut,
                Format.WCNF,
                Flat("maxsat_instances/master_set/weighted/maxcut", Format.WCNF.ext),
            ),
            ArchiveSuite(
                "maxsat-haplotyping",
                "Pinned MSE 2024 weighted haplotyping instance (fetched through ZIP ranges)",
                ExternalCollections.maxsatHaplotyping,
                Format.WCNF,
                Flat("", Format.WCNF.ext, familyOf = ::seriesFamily),
            ),
            mpcSuite(
                "netlib-lp", "Netlib classic feasible LP benchmark collection (fetched, 93 .mps)",
                "https://www.netlib.org/lp/data", "Netlib LP test set (public academic benchmarks; David M. Gay)",
                "93 classic feasible Netlib LP instances in MPC format", remote = { it },
            ),
            mpcSuite(
                "netlib-infeas", "Netlib and Meszaros infeasible LP benchmark collection (fetched, 34 .mps)",
                "$MESZAROS/infeas", "Netlib / Meszaros infeasible LP test set (academic; J.W. Chinneck & C. Meszaros)",
                "34 infeasible LP instances in gzipped MPC format", category = Category.UNSAT,
            ),
            mpcSuite(
                "kennington-lp", "Netlib Kennington medium-to-large network-dominated LP collection (fetched, 16 .mps)",
                "https://www.netlib.org/lp/data/kennington",
                "Netlib Kennington LP collection (public academic benchmarks; Carolan et al. 1990)",
                "16 medium-to-large network-dominated LPs in gzipped MPC format",
            ),
            mpcSuite(
                "meszaros-problematic",
                "Meszaros numerically ill-conditioned LP benchmark collection (fetched, 9 .mps)",
                "$MESZAROS/problematic", MESZAROS_LICENSE,
                "9 numerically ill-conditioned LP instances in gzipped MPC format",
            ),
            mpcSuite(
                "meszaros-misc", "Meszaros diverse LP collection (fetched, 244 .mps; 1/family by default)",
                MESZAROS, MESZAROS_LICENSE, "244 diverse LP instances from Meszaros misc/ and New/ (gzipped MPC)",
                defaultPerFamily = 1, remote = ::meszarosFile,
            ),
            mpcSuite(
                "meszaros-stochlp",
                "Meszaros two-stage stochastic LP collection (fetched, 119 .mps; 1/family by default)",
                "$MESZAROS/stochlp", MESZAROS_LICENSE, "119 two-stage stochastic LP instances (gzipped MPC)",
                defaultPerFamily = 1,
            ),
            mpsSuite(
                ExternalCollections.marosMeszaros,
                "Maros-Meszaros convex continuous QP repository in QPS/MPS format (fetched, 138 .mps)",
            ),
            ArchiveSuite(
                "qplib",
                "QPLIB quadratic programming library in LP format (fetched per-instance, 453 .lp)",
                ExternalCollections.qplib,
                Format.LP,
                Flat("qplib/html/lp", Format.LP.ext),
            ),
            ArchiveSuite(
                "orlib-bqp",
                "OR-Library unconstrained binary quadratic programming (QUBO/MIQP) in LP format (fetched, 85 .lp)",
                ExternalCollections.orlibBqp,
                Format.LP,
                Flat("", Format.LP.ext, familyOf = ::miplibStem),
            ),
            mpsSuite(
                ExternalCollections.orlibPmedcap,
                "OR-Library capacitated p-median facility-location MIPs in MPS format (fetched, 20 .mps)",
            ),
            mpsSuite(
                ExternalCollections.orlibStein,
                "OR-Library graph Steiner tree (set B) multicommodity-flow MIPs in MPS format (fetched, 18 .mps)",
            ),
            ArchiveSuite(
                "minlplib",
                "MINLPLib mixed-integer and continuous nonlinear library in AMPL NL format " +
                    "(fetched per-instance, ~1609 .nl; 1/family by default)",
                ExternalCollections.minlplib,
                Format.AMPL_NL,
                Flat("minlplib/nl", Format.AMPL_NL.ext, familyOf = ::miplibStem),
                defaultPerFamily = 1,
            ),
        ) + ExternalCollections.smtlibOther.map(::smtSuite)
    }

    private fun combinedSuite(
        id: String,
        description: String,
        collections: List<Pair<ExternalCollection, Category>>,
        format: Format,
        groupByCollection: Boolean = true,
    ) = DynamicSuite(id, description) { selection ->
        collections.flatMap { (collection, category) ->
            val layout = if (groupByCollection) {
                Flat("", format.ext) { collection.id.removePrefix("$id-") }
            } else {
                Flat("", format.ext)
            }
            CorpusSelection.select(collection, layout, selection, category, format)
        }
    }

    private fun xcspSuite(track: String, count: Int, category: Category) = ArchiveSuite(
        "xcsp3-${track.lowercase()}",
        "XCSP3 competition $track aggregate 2022-25 (fetched, $count; cap with max=)",
        ExternalCollections.xcspAggregate(track, count), Format.XCSP3,
        Flat("${track}22to25", Format.XCSP3.ext, ::seriesFamily), category,
    )

    private fun maxsatSuite(track: String, collection: ExternalCollection) = ArchiveSuite(
        "maxsat-$track", "MaxSAT Evaluation 2024 exact $track track (fetched; 1/family)",
        collection, Format.WCNF, Flat("", Format.WCNF.ext, ::seriesFamily), defaultPerFamily = 1,
    )

    // Groups the parameterizations of a series (`AircraftAssemblyLine-1-178-00-0_c23`) into one family.
    private fun seriesFamily(name: String): String = name.substringBefore('-')

    private fun pbSuite(
        id: String,
        description: String,
        collection: ExternalCollection,
        directory: String,
        extension: String = Format.OPB.ext,
        defaultPerFamily: Int? = 1,
    ) = ArchiveSuite(
        id, description, collection, Format.OPB,
        Flat(directory, extension, familyOf = { it.substringBeforeLast('/', it) }),
        defaultPerFamily = defaultPerFamily,
    )

    private fun miniZincSuite(
        id: String,
        description: String,
        collection: ExternalCollection,
        layout: CorpusSelection.Layout,
        category: Category = Category.CSP,
        expected: ((File) -> Expected)? = null,
    ) = DynamicSuite(id, description, defaultPerFamily = 1) { selection ->
        CorpusSelection.select(collection, layout, selection, category, expected = expected)
    }

    private const val MESZAROS = "https://old.sztaki.hu/~meszaros/public_ftp/lptestset"
    private const val MESZAROS_LICENSE = "Meszaros LP test set (academic; Csaba Meszaros, MTA SZTAKI)"

    private fun mpcSuite(
        id: String,
        description: String,
        url: String,
        license: String,
        contents: String,
        category: Category = Category.OPTIMIZATION,
        defaultPerFamily: Int? = null,
        remote: (String) -> String = { "$it.gz" },
    ) = mpsSuite(
        ExternalCollection(
            id, url, license, "$contents; fetched rather than vendored",
            FetchMethod.HttpMps(emps = true, remotePath = remote),
        ),
        description, category = category, defaultPerFamily = defaultPerFamily,
    )

    private fun meszarosFile(name: String): String {
        val dir = when (name) {
            "karted", "tp-6", "ts-palko" -> "New"
            else -> "misc"
        }
        return "$dir/$name.gz"
    }

    private fun mpsSuite(
        collection: ExternalCollection,
        description: String,
        directory: String = "",
        id: String = collection.id,
        category: Category = Category.OPTIMIZATION,
        defaultPerFamily: Int? = null,
    ) = ArchiveSuite(
        id, description, collection, Format.MPS,
        Flat(directory, Format.MPS.ext, ::miplibStem), category, defaultPerFamily,
    )

    // The extraction is flat, so without stripping the parameterization suffix (`neos-1122047` → `neos`) every
    // instance would be its own family and a per-family cap would be inert.
    private fun miplibStem(name: String): String =
        name.substringAfterLast('/').substringBefore('.').replace(PARAM_SUFFIX, "").lowercase()

    private val PARAM_SUFFIX = Regex("""[-_]\d+$""")
}

private fun smtSuite(logic: String): DynamicSuite = ArchiveSuite(
    "smtlib-${logic.lowercase().replace("_", "")}",
    "SMT-LIB $logic non-incremental set (fetched; 1/family by default)",
    ExternalCollections.smtlibGround.getValue(logic),
    Format.SMTLIB,
    Flat("non-incremental/$logic", Format.SMTLIB.ext),
    Category.CSP,
    defaultPerFamily = 1,
)

private fun lifecycleSuite(name: String, description: String, vararg models: String): DynamicSuite {
    val revision = "73cac48c5340d775a477087198611862559be250"
    val collection = ExternalCollection(
        "highs-$name-$revision",
        "https://raw.githubusercontent.com/ERGO-Code/HiGHS/$revision/check/instances",
        "MIT (HiGHS public MPS test inputs)",
        "Original MPS inputs at the immutable revision used by the LP basis corpus",
        FetchMethod.HttpMps(),
    )
    return DynamicSuite("$name-v1", description) { selection ->
        val refs = CorpusSelection.named(
            collection, Flat("", Format.MPS.ext), models.toList(), Category.OPTIMIZATION, Format.MPS,
        )
        require(refs.size == models.size) { "Missing MPS inputs in $name: ${models.toList() - refs.map { it.name }}" }
        CorpusSelection.sample(refs, selection, ProblemRef::name)
    }
}

private fun pinnedSatSuite(
    id: String,
    description: String,
): DynamicSuite {
    val instances = CatalogTables.sat.getValue(id)
    val collection = ExternalCollection(
        id, "https://benchmark-database.de",
        "SAT Competition benchmarks (public for research; cite GBD and the competition proceedings)",
        "Pinned instances fetched individually by content hash",
        FetchMethod.GbdFiles(instances),
    )
    val expected = instances.associate { it.relPath to it.expected }
    return DynamicSuite(id, description) { sel ->
        CorpusSelection.select(
            collection,
            Flat("", Format.DIMACS.ext),
            sel,
            Category.SAT,
            format = Format.DIMACS,
        ).map { ref ->
            val verdict = expected.getValue("${ref.name}.cnf")
            val category = if (verdict == Expected.Unsat) Category.UNSAT else Category.SAT
            ref.copy(expected = verdict, category = category)
        }
    }
}
