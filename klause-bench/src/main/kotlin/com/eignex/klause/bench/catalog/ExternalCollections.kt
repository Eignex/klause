package com.eignex.klause.bench.catalog

import com.eignex.klause.bench.source.OrLibrary

internal object ExternalCollections {
    val minizincChallenge = ExternalCollection(
        id = "mzn-challenge",
        url = "https://github.com/MiniZinc/mzn-challenge.git",
        license = "MIT (recent years); per-problem LICENSE files for older years where known",
        reason = "the actively-maintained per-year MiniZinc Challenge archive",
        fetch = FetchMethod.GitClone(depth = 1),
    )
    val libminizincTests = ExternalCollection(
        id = "libminizinc-tests",
        url = "https://github.com/MiniZinc/libminizinc.git",
        license = "MPL-2.0",
        reason = "owned by MiniZinc CI; tracked upstream rather than copied",
        fetch = FetchMethod.GitClone(depth = 1),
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
    val satlibUf20 = ExternalCollection(
        id = "satlib-uf20-91",
        url = "https://www.cs.ubc.ca/~hoos/SATLIB/Benchmarks/SAT/RND3SAT/uf20-91.tar.gz",
        license = "SATLIB (public benchmarks)",
        reason = "1000-instance set; fetched rather than vendored wholesale",
        fetch = FetchMethod.Tarball,
    )
    val satlibUuf50 = ExternalCollection(
        id = "satlib-uuf50-218",
        url = "https://www.cs.ubc.ca/~hoos/SATLIB/Benchmarks/SAT/RND3SAT/uuf50-218.tar.gz",
        license = "SATLIB (public benchmarks)",
        reason = "1000-instance set; fetched rather than vendored wholesale",
        fetch = FetchMethod.Tarball,
    )

    val all = listOf(minizincChallenge, libminizincTests, hakank, satlibUf20, satlibUuf50)

    // 2022-2025 come from the curated main-track aggregates instead of the overlapping per-year archives.
    private fun xcsp(year: Int, mb: Int) = ExternalCollection(
        id = "xcsp3-$year",
        url = "https://www.cril.univ-artois.fr/~lecoutre/compets/instancesXCSP${year % 100}.zip",
        license = "XCSP3 competition (academic benchmarks)",
        reason = "${mb}MB competition archive; fetched rather than vendored",
        fetch = FetchMethod.Zip,
    )

    private fun xcspAggregate(track: String, count: Int) = ExternalCollection(
        id = "xcsp3-${track.lowercase()}-22to25",
        url = "https://www.cril.univ-artois.fr/~lecoutre/compets/${track}22to25.zip",
        license = "XCSP3 competition (academic benchmarks)",
        reason = "$count main-track $track instances (2022–2025 aggregate); fetched rather than vendored",
        fetch = FetchMethod.Zip,
    )

    val xcsp3Cop = xcspAggregate("COP", 1000)
    val xcsp3Csp = xcspAggregate("CSP", 800)
    val xcsp3Competition = listOf(
        xcsp(2017, 102),
        xcsp(2018, 69),
        xcsp(2019, 136),
        xcsp3Cop,
        xcsp3Csp,
    )

    private fun smtlibArchive(
        logic: String,
        reason: String,
        license: String = "SMT-LIB (per-family licenses)",
    ) = ExternalCollection(
        id = "smtlib-${logic.lowercase()}",
        url = "https://zenodo.org/records/24841428/files/$logic.tar.zst?download=1",
        license = license,
        reason = reason,
        fetch = FetchMethod.TarballZst,
    )

    val smtlibGround: Map<String, ExternalCollection> = listOf(
        "QF_ABV", "QF_ABVFP", "QF_ABVFPLRA", "QF_ALIA", "QF_ANIA", "QF_AUFBV", "QF_AUFBVFP",
        "QF_AUFLIA", "QF_AUFNIA", "QF_AX", "QF_BV", "QF_BVFP", "QF_BVFPLRA", "QF_DT", "QF_FP",
        "QF_FPLRA", "QF_NIA", "QF_NIRA", "QF_S", "QF_SLIA", "QF_SNIA", "QF_UF", "QF_UFBV",
        "QF_UFBVDT", "QF_UFDT", "QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA", "QF_UFFP",
        "QF_UFFPDTNIRA", "QF_UFIDL", "QF_UFLIA", "QF_UFLIRA", "QF_UFLRA", "QF_UFNIA",
        "QF_UFNIRA", "QF_UFNRA",
    ).associateWith { logic ->
        smtlibArchive(
            logic,
            license = "SMT-LIB (per-family licenses; preserve source attribution)",
            reason = "ground arithmetic, bitvector, array, datatype, floating-point, string and free-function " +
                "benchmarks; fetched rather than vendored",
        )
    }

    val smtlibQuantified: Map<String, ExternalCollection> = listOf(
        "ABV", "ABVFP", "ABVFPLRA", "ALIA", "ANIA", "AUFBV", "AUFBVDTLIA", "AUFBVDTNIA",
        "AUFBVDTNIRA", "AUFBVFP", "AUFBVFPDTNIRA", "AUFDTLIA", "AUFDTLIRA", "AUFDTNIRA",
        "AUFFPDTNIRA", "AUFLIA", "AUFLIRA", "AUFNIA", "AUFNIRA", "BV", "BVFP", "BVFPLRA",
        "FP", "FPLRA", "LIA", "LRA", "NIA", "NRA", "UF", "UFBV", "UFBVDT", "UFBVDTLIA",
        "UFBVDTNIA", "UFBVDTNIRA", "UFBVFP", "UFBVFPDTNIRA", "UFBVLIA", "UFDT", "UFDTLIA",
        "UFDTLIRA", "UFDTNIA", "UFDTNIRA", "UFFPDTNIRA", "UFIDL", "UFLIA", "UFLRA", "UFNIA",
        "UFNIRA",
    ).associateWith { logic ->
        smtlibArchive(
            logic,
            license = "SMT-LIB (per-family licenses; preserve source attribution)",
            reason = "quantified SMT-LIB benchmarks; fetched rather than vendored",
        )
    }

    val smtlibQfLia = smtlibArchive(
        "QF_LIA",
        reason = "large benchmark set (656MB compressed, ~13k instances); fetched rather than vendored",
    )

    val smtlibQfLra = smtlibArchive(
        "QF_LRA",
        reason = "real-arithmetic benchmark set (173MB compressed, ~1.7k instances); fetched rather than vendored",
    )

    val smtlibQfNra = smtlibArchive(
        "QF_NRA",
        reason = "210801606-byte compressed archive; fetched, not redistributed; " +
            "logic tag does not certify polynomial membership",
        license = "SMT-LIB (per-family licenses; preserve source attribution)",
    )

    val smtlibQfLira = smtlibArchive(
        "QF_LIRA",
        reason = "small mixed int/real benchmark set (0.2MB compressed); fetched rather than vendored",
    )

    val smtlibQfIdl = smtlibArchive(
        "QF_IDL",
        reason = "integer difference-logic benchmark set (408MB compressed); fetched rather than vendored",
    )

    val smtlibQfRdl = smtlibArchive(
        "QF_RDL",
        reason = "real difference-logic benchmark set (9.5MB compressed); fetched rather than vendored",
    )

    private fun satlibRnd(name: String) = ExternalCollection(
        id = "satlib-$name",
        url = "https://www.cs.ubc.ca/~hoos/SATLIB/Benchmarks/SAT/RND3SAT/$name.tar.gz",
        license = "SATLIB (public benchmarks)",
        reason = "1000-instance RND3SAT family; fetched rather than vendored",
        fetch = FetchMethod.Tarball,
    )

    private fun satlibClassic(id: String, path: String) = ExternalCollection(
        id = "satlib-$id",
        url = "https://www.cs.ubc.ca/~hoos/SATLIB/Benchmarks/SAT/$path",
        license = "SATLIB (public benchmarks)",
        reason = "small classic structured DIMACS family; fetched rather than vendored",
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

    // The id carries the version, so a redrawn list never mixes into this cache, corpus pack or reference rows.
    val satcompCompact = ExternalCollection(
        id = "satcomp-compact-v1",
        url = "https://benchmark-database.de",
        license = "SAT Competition benchmarks (public for research; cite GBD and the competition proceedings)",
        reason = "40 pinned instances, ~13MB as .cnf.xz; fetched per instance by content hash rather than vendored",
        fetch = FetchMethod.GbdFiles(SatCompCompact.instances),
    )
    val satcompXor = ExternalCollection(
        id = "satcomp-xor-v1",
        url = "https://benchmark-database.de",
        license = "SAT Competition benchmarks (public for research; cite GBD and the competition proceedings)",
        reason = "published small graph parity encodings; fetched by pinned content hash rather than vendored",
        fetch = FetchMethod.GbdFiles(SatCompXor.instances),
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
        fetch = FetchMethod.Zip,
    )
    val maxsatExactWeighted = ExternalCollection(
        id = "mse24-exact-weighted",
        url = "https://www.cs.helsinki.fi/group/coreo/MSE2024-instances/mse24-exact-weighted.zip",
        license = "MaxSAT Evaluation (academic benchmarks)",
        reason = "4.4GB MSE'24 exact weighted track (flat `*.wcnf.xz`); fetched rather than vendored",
        fetch = FetchMethod.Zip,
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

    val mittelmannLp = ExternalCollection(
        id = "mittelmann-lp",
        url = "https://plato.asu.edu/ftp/lptestset",
        license = "Mittelmann LPopt/LPfeas benchmark collection (academic; per-source attributions)",
        reason = "46 public LPopt/LPfeas instances outside MIPLIB 2010 (plain .mps.bz2 and Netlib MPC); " +
            "fetched rather than vendored",
        fetch = FetchMethod.HttpFiles(
            listOf(
                "Dual2_5000", "L2CTA3D", "Primal2_1000", "a2864", "datt256_lp", "dlr1", "dlr2", "ex10",
                "fhnw-binschedule1", "graph40-40", "irish-electricity", "neos-3025225", "neos-5052403-cygnet",
                "neos-5251015", "physiciansched3-3", "qap15", "rmine15", "s82", "s100", "s250r10",
                "savsched1", "scpm1", "set-cover-model", "square41", "supportcase10", "thk_48", "thk_63",
                "tpl-tub-ws1617", "woodlands09",
            ).map { RemoteFile("$it.mps.bz2", "$it.mps") } + listOf(
                "L1_sixm250obs" to "L1_sixm250obs.bz2",
                "L1_sixm1000obs" to "L1_sixm1000obs.bz2",
                "Linf_520c" to "Linf_520c.bz2",
                "bdry2" to "bdry2.bz2",
                "fome13" to "fome/fome13.bz2",
                "cont1" to "misc/cont1.bz2",
                "cont11" to "misc/cont11.bz2",
                "neos" to "misc/neos.bz2",
                "neos3" to "misc/neos3.bz2",
                "ns1687037" to "misc/ns1687037.bz2",
                "ns1688926" to "misc/ns1688926.bz2",
                "stormG2_1000" to "misc/stormG2_1000.bz2",
                "nug08-3rd" to "nug/nug08-3rd.bz2",
                "pds-100" to "pds/pds-100.bz2",
                "rail4284" to "rail/rail4284.bz2",
                "stat96v2" to "https://old.sztaki.hu/~meszaros/public_ftp/lptestset/misc/stat96v2.gz",
                "degme" to "https://old.sztaki.hu/~meszaros/public_ftp/lptestset/New/degme.gz",
            ).map { (name, remote) -> RemoteFile(remote, "$name.mps", emps = true) },
        ),
    )

    val mittelmannNetworkLp = ExternalCollection(
        id = "mittelmann-network-lp",
        url = "https://plato.asu.edu/ftp/lptestset/network",
        license = "Mittelmann Large Network-LP benchmark collection (academic)",
        reason = "10 downloadable large network-flow LPs (.mps.bz2); fetched rather than vendored",
        fetch = FetchMethod.HttpFiles(
            listOf(
                "16_n14", "i_n13", "lo10", "long15", "netlarge1",
                "netlarge2", "netlarge3", "netlarge6", "square15", "wide15",
            ).map { RemoteFile("$it.mps.bz2", "$it.mps") },
        ),
    )

    val mittelmannMilpPath = ExternalCollection(
        id = "mittelmann-milp-path",
        url = "https://plato.asu.edu/ftp/path",
        license = "Mittelmann pathological MILP benchmark collection (academic)",
        reason = "45 pathological MILP instances (.mps.gz); fetched rather than vendored",
        fetch = FetchMethod.HttpFiles(
            listOf(
                "bc", "chrom_1024", "chrom_256", "chrom_512", "neos-849702",
                "ns1943024", "ns1952667", "ns1954122", "ns2017839", "ns2034125",
                "ns2070961", "ns2071214", "ns2081729", "ns2082847", "ns2164569",
                "ns2267839", "ns2319318", "ns2319914", "ns2326618", "ns2350781",
                "ns2369235", "ns2382816", "ns2394796", "ns2441809", "ns2494475",
                "ns2844866", "ns29903", "ns2996139", "ns3134812", "ns3337549",
                "ns3360030", "ns3555904", "ns3633010", "ns3974959", "ns4165869",
                "ns4228793", "ns43503", "ns4636843", "ns476799", "ns4976508",
                "ns5013590", "u30t24ramp", "u40t24ramp", "u40t24wc", "u50t24wc",
            ).map { RemoteFile("$it.mps.gz", "$it.mps") },
        ),
    )

    val mittelmannCconvQp = ExternalCollection(
        id = "mittelmann-cconv-qp",
        url = "https://plato.asu.edu/ftp/cconv",
        license = "Mittelmann continuous convex QP supplement (academic)",
        reason = "10 additional continuous convex QPs in Mittelmann's cconvex table (.mps.gz); " +
            "fetched rather than vendored",
        fetch = FetchMethod.HttpFiles(
            listOf(
                "QP8585", "QP8803", "bdry3", "co5_1", "cont5",
                "dist3", "dtoc", "hub1", "rqp1", "twod",
            ).map { RemoteFile("$it.mps.gz", "$it.mps") },
        ),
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
