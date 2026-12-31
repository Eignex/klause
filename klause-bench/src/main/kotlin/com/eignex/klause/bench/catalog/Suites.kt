package com.eignex.klause.bench.catalog

import com.eignex.klause.bench.source.CorpusSelection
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
        ) + ExternalCollections.smtlibArithmetic.map(::archiveSuite) + listOf(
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
            DynamicSuite(
                "dimacs-classic",
                "SATLIB classic structured DIMACS CNF — diverse, small Boolean set " +
                    "(aim/jnh/dubois/parity/inductive-inference/pigeon-hole/all-interval)",
            ) { sel ->
                ExternalCollections.dimacsClassic.flatMap { (col, category) ->
                    CorpusSelection.select(
                        col,
                        CorpusSelection.Layout.Flat("", "cnf"),
                        sel,
                        category,
                        format = Format.DIMACS,
                    )
                }
            },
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
            DynamicSuite(
                "orlib",
                "OR-Library MIP classes, converted to MPS: set covering, airline set partitioning, " +
                    "warehouse location, " +
                    "generalised assignment, multidimensional knapsack, bin packing, aircraft landing (fetched, ~600)",
            ) { sel ->
                ExternalCollections.orLibrary.flatMap { col ->
                    CorpusSelection.select(
                        col,
                        CorpusSelection.Layout.Flat("", "mps", familyOf = { col.id.removePrefix("orlib-") }),
                        sel,
                        Category.OPTIMIZATION,
                        format = Format.MPS,
                    )
                }
            },
            DynamicSuite(
                "satlib",
                "Every SATLIB instance: the structured families and every random-3SAT set, uf=SAT / uuf=UNSAT " +
                    "(fetched, ~6600; one family per set)",
            ) { sel ->
                ExternalCollections.satlib.flatMap { (col, category) ->
                    CorpusSelection.select(
                        col,
                        CorpusSelection.Layout.Flat("", "cnf", familyOf = { col.id.removePrefix("satlib-") }),
                        sel,
                        category,
                        format = Format.DIMACS,
                    )
                }
            },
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
            flatSuite(
                "xcsp3-cop",
                "XCSP3 competition COP aggregate 2022-25 (fetched, 1000; cap with max=)",
                ExternalCollections.xcsp3Cop,
                Format.XCSP3,
                CorpusSelection.Layout.Flat("COP22to25", "xml", familyOf = ::seriesFamily),
            ),
            flatSuite(
                "xcsp3-csp",
                "XCSP3 competition CSP aggregate 2022-25 (fetched, 800; cap with max=)",
                ExternalCollections.xcsp3Csp,
                Format.XCSP3,
                CorpusSelection.Layout.Flat("CSP22to25", "xml", familyOf = ::seriesFamily),
                category = Category.CSP,
            ),
            flatSuite(
                "maxsat-unweighted",
                "MaxSAT Evaluation 2024 exact unweighted track (fetched; 1/family)",
                ExternalCollections.maxsatExactUnweighted,
                Format.WCNF,
                CorpusSelection.Layout.Flat("", "wcnf", familyOf = ::seriesFamily),
                defaultPerFamily = 1,
            ),
            flatSuite(
                "maxsat-weighted",
                "MaxSAT Evaluation 2024 exact weighted track (fetched; 1/family)",
                ExternalCollections.maxsatExactWeighted,
                Format.WCNF,
                CorpusSelection.Layout.Flat("", "wcnf", familyOf = ::seriesFamily),
                defaultPerFamily = 1,
            ),
            flatSuite(
                "maxsat-maxcut",
                "MaxSAT LIB weighted MaxCut instances (fetched; compact family archive)",
                ExternalCollections.maxsatLibMaxcut,
                Format.WCNF,
                CorpusSelection.Layout.Flat("maxsat_instances/master_set/weighted/maxcut", "wcnf"),
            ),
            flatSuite(
                "maxsat-haplotyping",
                "Pinned MSE 2024 weighted haplotyping instance (fetched through ZIP ranges)",
                ExternalCollections.maxsatHaplotyping,
                Format.WCNF,
                CorpusSelection.Layout.Flat("", "wcnf", familyOf = ::seriesFamily),
            ),
            mpsSuite(
                ExternalCollections.netlibLp,
                "Netlib classic feasible LP benchmark collection (fetched, 93 .mps)",
            ),
            mpsSuite(
                ExternalCollections.netlibInfeas,
                "Netlib and Meszaros infeasible LP benchmark collection (fetched, 34 .mps)",
                category = Category.UNSAT,
            ),
            mpsSuite(
                ExternalCollections.kenningtonLp,
                "Netlib Kennington medium-to-large network-dominated LP collection (fetched, 16 .mps)",
            ),
            mpsSuite(
                ExternalCollections.meszarosProblematic,
                "Meszaros numerically ill-conditioned LP benchmark collection (fetched, 9 .mps)",
            ),
            mpsSuite(
                ExternalCollections.meszarosMisc,
                "Meszaros diverse LP collection (fetched, 244 .mps; 1/family by default)",
                defaultPerFamily = 1,
            ),
            mpsSuite(
                ExternalCollections.meszarosStochlp,
                "Meszaros two-stage stochastic LP collection (fetched, 119 .mps; 1/family by default)",
                defaultPerFamily = 1,
            ),
            mpsSuite(
                ExternalCollections.marosMeszaros,
                "Maros-Meszaros convex continuous QP repository in QPS/MPS format (fetched, 138 .mps)",
            ),
            flatSuite(
                "qplib",
                "QPLIB quadratic programming library in LP format (fetched per-instance, 453 .lp)",
                ExternalCollections.qplib,
                Format.LP,
                CorpusSelection.Layout.Flat("qplib/html/lp", "lp"),
            ),
            flatSuite(
                "orlib-bqp",
                "OR-Library unconstrained binary quadratic programming (QUBO/MIQP) in LP format (fetched, 85 .lp)",
                ExternalCollections.orlibBqp,
                Format.LP,
                CorpusSelection.Layout.Flat("", "lp", familyOf = ::miplibStem),
            ),
            mpsSuite(
                ExternalCollections.orlibPmedcap,
                "OR-Library capacitated p-median facility-location MIPs in MPS format (fetched, 20 .mps)",
            ),
            mpsSuite(
                ExternalCollections.orlibStein,
                "OR-Library graph Steiner tree (set B) multicommodity-flow MIPs in MPS format (fetched, 18 .mps)",
            ),
            flatSuite(
                "minlplib",
                "MINLPLib mixed-integer and continuous nonlinear library in AMPL NL format " +
                    "(fetched per-instance, ~1609 .nl; 1/family by default)",
                ExternalCollections.minlplib,
                Format.AMPL_NL,
                CorpusSelection.Layout.Flat("minlplib/nl", "nl", familyOf = ::miplibStem),
                defaultPerFamily = 1,
            ),
        ) + ExternalCollections.smtlibOther.map(::archiveSuite)
    }

    // Groups the parameterizations of a series (`AircraftAssemblyLine-1-178-00-0_c23`) into one family.
    private fun seriesFamily(name: String): String = name.substringBefore('-')

    private fun pbSuite(
        id: String,
        description: String,
        collection: ExternalCollection,
        directory: String,
        extension: String = "opb",
        defaultPerFamily: Int? = 1,
    ) = flatSuite(
        id, description, collection, Format.OPB,
        CorpusSelection.Layout.Flat(directory, extension, familyOf = { it.substringBeforeLast('/', it) }),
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

    private fun mpsSuite(
        collection: ExternalCollection,
        description: String,
        directory: String = "",
        id: String = collection.id,
        category: Category = Category.OPTIMIZATION,
        defaultPerFamily: Int? = null,
    ) = flatSuite(
        id, description, collection, Format.MPS,
        CorpusSelection.Layout.Flat(directory, "mps", familyOf = ::miplibStem), category, defaultPerFamily,
    )

    // The extraction is flat, so without stripping the parameterization suffix (`neos-1122047` → `neos`) every
    // instance would be its own family and a per-family cap would be inert.
    private fun miplibStem(name: String): String =
        name.substringAfterLast('/').substringBefore('.').replace(PARAM_SUFFIX, "").lowercase()

    private val PARAM_SUFFIX = Regex("""[-_]\d+$""")
}

private fun flatSuite(
    id: String,
    description: String,
    collection: ExternalCollection,
    format: Format,
    layout: CorpusSelection.Layout.Flat,
    category: Category = Category.OPTIMIZATION,
    defaultPerFamily: Int? = null,
): DynamicSuite = DynamicSuite(
    id,
    description,
    defaultPerFamily,
    sourceLayout = ArchiveSourceLayout(collection, layout, category, format),
) { selection ->
    CorpusSelection.select(collection, layout, selection, category, format)
}

private fun archiveSuite(logic: String): DynamicSuite = flatSuite(
    "smtlib-${logic.lowercase().replace("_", "")}",
    "SMT-LIB $logic non-incremental set (fetched; 1/family by default)",
    ExternalCollections.smtlibGround.getValue(logic),
    Format.SMTLIB,
    CorpusSelection.Layout.Flat("non-incremental/$logic", "smt2"),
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
            collection, CorpusSelection.Layout.Flat("", "mps"), models.toList(), Category.OPTIMIZATION, Format.MPS,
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
            CorpusSelection.Layout.Flat("", "cnf"),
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
