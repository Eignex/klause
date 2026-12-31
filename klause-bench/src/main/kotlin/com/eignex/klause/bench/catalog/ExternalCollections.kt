package com.eignex.klause.bench.catalog

import com.eignex.klause.bench.source.OrLibrary

internal object ExternalCollections {
    val minizincChallenge = ExternalCollection(
        id = "mzn-challenge",
        url = "https://github.com/MiniZinc/mzn-challenge.git",
        license = "MIT (recent years); per-problem LICENSE files for older years where known",
        reason = "the actively-maintained per-year MiniZinc Challenge archive",
        fetch = FetchMethod.GitClone(depth = 1),
        includesWithinDeclaredDirs = true,
    )
    val libminizincTests = ExternalCollection(
        id = "libminizinc-tests",
        url = "https://github.com/MiniZinc/libminizinc.git",
        license = "MPL-2.0",
        reason = "owned by MiniZinc CI; tracked upstream rather than copied",
        fetch = FetchMethod.GitClone(depth = 1),
        includesWithinDeclaredDirs = true,
    )
    val hakank = ExternalCollection(
        id = "hakank",
        url = "https://github.com/rasros/hakank.git",
        license = "MIT (Hakan Kjellerstrand)",
        reason = "the minizinc/ models from hakank/hakank; upstream is no longer maintained " +
            "following its author's passing, so fixes for models that no longer flatten under " +
            "current MiniZinc live in this derived copy",
        fetch = FetchMethod.GitClone(depth = 1),
        includeDirs = listOf("minizinc/lib"),
        includesWithinDeclaredDirs = true,
    )
    val miplib2017MittelmannLarge = setOf(
        "neos-2075418-temuka.mps",
        "neos-3402454-bohle.mps",
        "neos-5114902-kasavu.mps",
        "neos-5157194-moruya.mps",
        "roi5alpha10n8.mps",
        "square41.mps",
        "square47.mps",
        "supportcase19.mps",
        "uc720-7-4-4-8.mps",
    )

    val miplib2017 = ExternalCollection(
        id = "miplib2017",
        url = "https://miplib.zib.de/downloads/collection.zip",
        license = "MIPLIB 2017 (academic; freely available for research)",
        reason = "1065-instance MIP library; the ZIP directory selects the <=16MB instances plus the " +
            "9 larger Mittelmann benchmark/infeasibility members, and only selected original members are fetched",
        fetch = FetchMethod.SelectiveZip("mps", alwaysInclude = miplib2017MittelmannLarge),
        maxFileMb = 16,
    )
    val satlibUf20 =
        satlibArchive("uf20-91", "RND3SAT/uf20-91.tar.gz", "1000-instance set; fetched rather than vendored wholesale")

    private fun xcspAggregate(track: String, count: Int) = ExternalCollection(
        id = "xcsp3-${track.lowercase()}-22to25",
        url = "https://www.cril.univ-artois.fr/~lecoutre/compets/${track}22to25.zip",
        license = "XCSP3 competition (academic benchmarks)",
        reason = "$count main-track $track instances (2022–2025 aggregate); fetched rather than vendored",
        fetch = FetchMethod.Zip,
    )

    val xcsp3Cop = xcspAggregate("COP", 1000)
    val xcsp3Csp = xcspAggregate("CSP", 800)

    val smtlibArithmetic = listOf("QF_LIA", "QF_LRA", "QF_NRA", "QF_IDL", "QF_RDL", "QF_LIRA")
    val smtlibOther = listOf(
        "QF_ABV", "QF_ALIA", "QF_ANIA", "QF_AUFBV", "QF_AUFLIA", "QF_AUFNIA", "QF_AX",
        "QF_BV", "QF_DT", "QF_NIA", "QF_NIRA", "QF_UF", "QF_UFBV", "QF_UFBVDT",
        "QF_UFDT", "QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA", "QF_UFIDL", "QF_UFLIA",
        "QF_UFLIRA", "QF_UFLRA", "QF_UFNIA", "QF_UFNIRA", "QF_UFNRA",
    )
    val smtlibGround = (smtlibArithmetic + smtlibOther).associateWith { logic ->
        ExternalCollection(
            id = "smtlib-${logic.lowercase()}",
            url = "https://zenodo.org/records/24841428/files/$logic.tar.zst?download=1",
            license = if (logic in smtlibArithmetic && logic != "QF_NRA") {
                "SMT-LIB (per-family licenses)"
            } else {
                "SMT-LIB (per-family licenses; preserve source attribution)"
            },
            reason = "Ground benchmarks distributed as per-logic archives",
            fetch = FetchMethod.TarballZst,
        )
    }

    private fun satlibRnd(name: String) =
        satlibArchive(name, "RND3SAT/$name.tar.gz", "1000-instance RND3SAT family; fetched rather than vendored")

    private fun satlibClassic(id: String, path: String) =
        satlibArchive(id, path, "small classic structured DIMACS family; fetched rather than vendored")

    private fun satlibArchive(id: String, path: String, reason: String) = ExternalCollection(
        id = "satlib-$id",
        url = "https://www.cs.ubc.ca/~hoos/SATLIB/Benchmarks/SAT/$path",
        license = "SATLIB (public benchmarks)",
        reason = reason,
        fetch = FetchMethod.Tarball,
    )

    // The category is coarse suite metadata; the reference oracle decides each instance verdict.
    val dimacsClassic: List<Pair<ExternalCollection, Category>> = listOf(
        satlibClassic("aim", "DIMACS/AIM/aim.tar.gz") to Category.SAT,
        satlibClassic("jnh", "DIMACS/JNH/jnh.tar.gz") to Category.SAT,
        satlibClassic("dubois", "DIMACS/DUBOIS/dubois.tar.gz") to Category.UNSAT,
        satlibClassic("parity", "DIMACS/PARITY/parity.tar.gz") to Category.SAT,
        satlibClassic("ii", "DIMACS/II/inductive-inference.tar.gz") to Category.SAT,
        satlibClassic("phole", "DIMACS/PHOLE/pigeon-hole.tar.gz") to Category.UNSAT,
        satlibClassic("ais", "AIS/ais.tar.gz") to Category.SAT,
    )

    val pbComp2024 = ExternalCollection(
        id = "pb-comp-2024",
        url = "https://www.cril.univ-artois.fr/PB24/benchs/selected-PB24.tar",
        license = "Pseudo-Boolean Competition (academic benchmarks)",
        reason = "255MB PB'24 selected-benchmark set; fetched rather than vendored",
        fetch = FetchMethod.Tar,
    )

    val pbComp2025 = ExternalCollection(
        id = "pb-comp-2025",
        url = "https://www.cril.univ-artois.fr/PB25/benchs/selected-PB25.tar",
        license = "Pseudo-Boolean Competition (academic benchmarks)",
        reason = "357MB PB'25 selected-benchmark set; fetched rather than vendored",
        fetch = FetchMethod.Tar,
    )

    // The archive lists 598 instances, but 111 paths exceed the ustar 100-char name limit.
    val pb07Other = ExternalCollection(
        id = "pb07-other",
        url = "http://www.cril.univ-artois.fr/PB07/benchs/PB07-OTHER.tar",
        license = "PB Evaluation (academic benchmarks)",
        reason = "31MB PB'07 native pseudo-Boolean set (487 crafted instances); fetched rather than vendored",
        fetch = FetchMethod.Tar,
    )
    val maxsatExactUnweighted = ExternalCollection(
        id = "mse24-exact-unweighted",
        url = "https://www.cs.helsinki.fi/group/coreo/MSE2024-instances/mse24-exact-unweighted.zip",
        license = "MaxSAT Evaluation (academic benchmarks)",
        reason = "1.9GB MSE'24 exact unweighted track (flat `*.wcnf.xz`); fetched rather than vendored",
        fetch = FetchMethod.SelectiveZip("wcnf"),
    )
    val maxsatExactWeighted = ExternalCollection(
        id = "mse24-exact-weighted",
        url = "https://www.cs.helsinki.fi/group/coreo/MSE2024-instances/mse24-exact-weighted.zip",
        license = "MaxSAT Evaluation (academic benchmarks)",
        reason = "4.4GB MSE'24 exact weighted track (flat `*.wcnf.xz`); fetched rather than vendored",
        fetch = FetchMethod.SelectiveZip("wcnf"),
    )

    val maxsatLibMaxcut = ExternalCollection(
        id = "maxsat-lib-weighted-maxcut",
        url = "https://www.cs.toronto.edu/maxsat-lib/maxsat-instances/downloads/weighted/maxcut_wt.zip",
        license = "MaxSAT Evaluation (academic benchmarks)",
        reason = "438KiB MaxSAT LIB weighted MaxCut family; fetched rather than vendored",
        fetch = FetchMethod.Zip,
    )

    val maxsatHaplotyping = ExternalCollection(
        id = "mse24-weighted-haplotyping-pinned-v1",
        url = maxsatExactWeighted.url,
        license = maxsatExactWeighted.license,
        reason = "one original weighted source selected from the MSE'24 ZIP without fetching unrelated instances",
        fetch = FetchMethod.ZipMember(
            "haplotyping-pedigrees_wt-ped2.B.recomb1-0.01-3.wcnf.xz",
            "ecb87265f5a647882414411190438a41faf8a8c8cf442a8c92e0cb940c146e9f",
        ),
    )

    val miplib2010 = ExternalCollection(
        id = "miplib2010",
        url = "https://miplib2010.zib.de/download/miplib2010-1.1.3-complete.tgz",
        license = "MIPLIB 2010 (academic; freely available for research)",
        reason = "361-instance collection, ~1.4GB; fetched once and filtered to the <=16MB instances",
        fetch = FetchMethod.Tarball,
        maxFileMb = 16,
    )
    val miplib2003 = ExternalCollection(
        id = "miplib2003",
        url = "https://miplib2010.zib.de/miplib2003/download/miplib2003.tar",
        license = "MIPLIB 2003 (academic; freely available for research)",
        reason = "60-instance library; fetched rather than vendored",
        fetch = FetchMethod.Tar,
    )
    val miplib3 = ExternalCollection(
        // The versioned cache id distinguishes collections with named files.
        id = "miplib3-mps",
        url = "https://miplib2010.zib.de/miplib3/miplib3.tar.gz",
        license = "MIPLIB 3 (academic; freely available for research)",
        reason = "65-instance classic library; its MPS files have no extension and are named on fetch",
        fetch = FetchMethod.Tarball,
        extensionless = "NAME" to "mps",
    )

    val orLibrary: List<ExternalCollection> = listOf(
        orLibrary(
            "scp",
            "set covering",
            OrLibrary::setCovering,
            (41..49) + 410 + (51..59) + 510 + (61..65),
            listOf("a", "b", "c", "d", "e", "nre", "nrf", "nrg", "nrh"),
            listOf("scpclr10", "scpclr11", "scpclr12", "scpclr13") +
                (6..11).map { "scpcyc" + it.toString().padStart(2, '0') },
        ),
        orLibrary(
            "spp",
            "set partitioning (airline crew)",
            OrLibrary::setPartitioning,
            files = (1..43).map { "sppnw" + it.toString().padStart(2, '0') },
        ),
        orLibrary(
            "cap",
            "capacitated warehouse location",
            OrLibrary::warehouseLocation,
            files = listOf(
                41, 42, 43, 44, 51, 61, 62, 63, 64, 71, 72, 73, 74, 81, 82, 83, 84, 91, 92, 93, 94,
                101, 102, 103, 104, 111, 112, 113, 114, 121, 122, 123, 124, 131, 132, 133, 134,
            ).map { "cap$it" },
        ),
        orLibrary("gap", "generalised assignment", OrLibrary::generalisedAssignment, files = (1..12).map { "gap$it" }),
        orLibrary(
            "mknap",
            "multidimensional knapsack",
            OrLibrary::multidimensionalKnapsack,
            files = (1..9).map { "mknapcb$it" },
        ),
        orLibrary("binpack", "bin packing", OrLibrary::binPacking, files = (1..8).map { "binpack$it" }),
        orLibrary("airland", "aircraft landing", OrLibrary::aircraftLanding, files = (1..13).map { "airland$it" }),
    )

    val orlibBqp = ExternalCollection(
        id = "orlib-bqp",
        url = "https://people.brunel.ac.uk/~mastjjb/jeb/orlib/files",
        license = "OR-Library (J.E. Beasley; freely available for research)",
        reason = "85 classic compact unconstrained binary quadratic (QUBO/MIQP) instances converted to LP",
        fetch = FetchMethod.Files(
            listOf("bqp50.txt", "bqp100.txt", "bqp250.txt", "bqp500.txt", "bqpgka.txt"),
            "lp",
            OrLibrary::binaryQuadratic,
        ),
    )

    val orlibPmedcap = orLibrary(
        "pmedcap",
        "capacitated p-median",
        OrLibrary::capacitatedPMedian,
        files = listOf("pmedcap1"),
    )

    val orlibStein = orLibrary(
        "stein",
        "Steiner problem in graphs (set B)",
        OrLibrary::steinerTree,
        files = (1..18).map { "steinb$it" },
    )

    private fun orLibrary(
        id: String,
        what: String,
        convert: (String, String) -> List<Pair<String, String>>,
        scp: List<Int> = emptyList(),
        scpSets: List<String> = emptyList(),
        files: List<String> = emptyList(),
    ) = ExternalCollection(
        id = "orlib-$id",
        url = "https://people.brunel.ac.uk/~mastjjb/jeb/orlib/files",
        license = "OR-Library (J.E. Beasley; freely available for research)",
        reason = "OR-Library $what, read from its own text format and written as MPS",
        fetch = FetchMethod.Files(
            (scp.map { "scp$it" } + scpSets.flatMap { set -> (1..5).map { "scp$set$it" } } + files).map { "$it.txt" },
            "mps",
            convert,
        ),
    )

    val satlib: List<Pair<ExternalCollection, Category>> get() =
        dimacsClassic + (satlibUf20 to Category.SAT) +
            satlibLadder.map { (name, col) -> col to if (name.startsWith("uf")) Category.SAT else Category.UNSAT }

    // Ordered by variable count.
    val satlibLadder: Map<String, ExternalCollection> = listOf(
        "uf50-218", "uf75-325", "uf100-430", "uf125-538", "uf150-645",
        "uf175-753", "uf200-860", "uf225-960", "uf250-1065",
        "uuf50-218", "uuf75-325", "uuf100-430", "uuf125-538", "uuf150-645",
        "uuf175-753", "uuf200-860", "uuf225-960", "uuf250-1065",
    ).associateWith { satlibRnd(it) }

    private val gzippedMpc = FetchMethod.HttpMps(emps = true) { "$it.gz" }

    val netlibLp = ExternalCollection(
        id = "netlib-lp",
        url = "https://www.netlib.org/lp/data",
        license = "Netlib LP test set (public academic benchmarks; David M. Gay)",
        reason = "93 classic feasible Netlib LP instances in MPC format; fetched rather than vendored",
        fetch = FetchMethod.HttpMps(emps = true) { it },
    )

    val netlibInfeas = ExternalCollection(
        id = "netlib-infeas",
        url = "https://old.sztaki.hu/~meszaros/public_ftp/lptestset/infeas",
        license = "Netlib / Meszaros infeasible LP test set (academic; J.W. Chinneck & C. Meszaros)",
        reason = "34 infeasible LP instances in gzipped MPC format; fetched rather than vendored",
        fetch = gzippedMpc,
    )

    val kenningtonLp = ExternalCollection(
        id = "kennington-lp",
        url = "https://www.netlib.org/lp/data/kennington",
        license = "Netlib Kennington LP collection (public academic benchmarks; Carolan et al. 1990)",
        reason = "16 medium-to-large network-dominated LPs in gzipped MPC format; fetched rather than vendored",
        fetch = gzippedMpc,
    )

    val meszarosProblematic = ExternalCollection(
        id = "meszaros-problematic",
        url = "https://old.sztaki.hu/~meszaros/public_ftp/lptestset/problematic",
        license = "Meszaros LP test set (academic; Csaba Meszaros, MTA SZTAKI)",
        reason = "9 numerically ill-conditioned LP instances in gzipped MPC format; fetched rather than vendored",
        fetch = gzippedMpc,
    )

    val meszarosMisc = ExternalCollection(
        id = "meszaros-misc",
        url = "https://old.sztaki.hu/~meszaros/public_ftp/lptestset",
        license = "Meszaros LP test set (academic; Csaba Meszaros, MTA SZTAKI)",
        reason = "244 diverse LP instances from Meszaros misc/ and New/ (gzipped MPC); " +
            "fetched rather than vendored",
        fetch = FetchMethod.HttpMps(emps = true) { name ->
            val dir = when (name) {
                "karted", "tp-6", "ts-palko" -> "New"
                else -> "misc"
            }
            "$dir/$name.gz"
        },
    )

    val meszarosStochlp = ExternalCollection(
        id = "meszaros-stochlp",
        url = "https://old.sztaki.hu/~meszaros/public_ftp/lptestset/stochlp",
        license = "Meszaros LP test set (academic; Csaba Meszaros, MTA SZTAKI)",
        reason = "119 two-stage stochastic LP instances (gzipped MPC); " +
            "fetched rather than vendored",
        fetch = gzippedMpc,
    )

    val marosMeszaros = ExternalCollection(
        id = "maros-meszaros",
        url = "https://www.doc.ic.ac.uk/~im",
        license = "Maros-Meszaros QP repository (academic; freely available for research)",
        reason = "138 convex continuous QPs in QPS/MPS format across QPDATA1-3.ZIP; fetched rather than vendored",
        fetch = FetchMethod.ZipArchives(
            urls = listOf("QPDATA1.ZIP", "QPDATA2.ZIP", "QPDATA3.ZIP"),
            renameExtension = "qps" to "mps",
        ),
    )

    val qplib = ExternalCollection(
        id = "qplib",
        url = "https://qplib.zib.de/qplib.zip",
        license = "QPLIB (CC-BY 4.0; Furini et al., Mathematical Programming Computation 2019)",
        reason = "453-instance quadratic programming library (~779MB archive); selective ZIP fetches only " +
            "selected .lp members",
        fetch = FetchMethod.SelectiveZip("lp", subDir = "qplib/html/lp"),
    )

    val minlplib = ExternalCollection(
        id = "minlplib",
        url = "https://www.minlplib.org/minlplib_nl.zip",
        license = "MINLPLib (CC-BY 4.0)",
        reason = "~1609-instance MINLP and continuous NLP library in AMPL .nl format (~189MB archive); " +
            "selective ZIP fetches only selected .nl members",
        fetch = FetchMethod.SelectiveZip("nl", subDir = "minlplib/nl"),
    )
}
