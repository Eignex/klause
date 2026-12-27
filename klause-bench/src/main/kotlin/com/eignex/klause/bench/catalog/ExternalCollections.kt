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
    val satlibUf20 = ExternalCollection(
        id = "satlib-uf20-91",
        url = "https://www.cs.ubc.ca/~hoos/SATLIB/Benchmarks/SAT/RND3SAT/uf20-91.tar.gz",
        license = "SATLIB (public benchmarks)",
        reason = "1000-instance set; fetched rather than vendored wholesale",
        fetch = FetchMethod.Tarball,
    )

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
        "QF_ABV", "QF_ALIA", "QF_ANIA", "QF_AUFBV", "QF_AUFLIA", "QF_AUFNIA", "QF_AX",
        "QF_BV", "QF_DT", "QF_NIA", "QF_NIRA", "QF_UF", "QF_UFBV", "QF_UFBVDT",
        "QF_UFDT", "QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA", "QF_UFIDL", "QF_UFLIA",
        "QF_UFLIRA", "QF_UFLRA", "QF_UFNIA", "QF_UFNIRA", "QF_UFNRA",
    ).associateWith { logic ->
        smtlibArchive(
            logic,
            license = "SMT-LIB (per-family licenses; preserve source attribution)",
            reason = "ground arithmetic, bitvector, array, datatype and free-function benchmarks; " +
                "fetched rather than vendored",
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
    val satcompMedium = ExternalCollection(
        id = "satcomp-medium-v1",
        url = "https://benchmark-database.de",
        license = "SAT Competition benchmarks (public for research; cite GBD and the competition proceedings)",
        reason = "100 pinned medium SAT Comp instances (50 SAT / 50 UNSAT), ~20MB as .cnf.xz; " +
            "fetched per instance by content hash rather than vendored",
        fetch = FetchMethod.GbdFiles(SatCompMedium.instances),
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

    val netlibLp = ExternalCollection(
        id = "netlib-lp",
        url = "https://www.netlib.org/lp/data",
        license = "Netlib LP test set (public academic benchmarks; David M. Gay)",
        reason = "93 classic feasible Netlib LP instances in MPC format; fetched rather than vendored",
        fetch = FetchMethod.HttpFiles(
            listOf(
                "25fv47", "80bau3b", "adlittle", "afiro", "agg", "agg2", "agg3", "bandm", "beaconfd",
                "blend", "bnl1", "bnl2", "boeing1", "boeing2", "bore3d", "brandy", "capri", "cycle",
                "czprob", "d2q06c", "d6cube", "degen2", "degen3", "dfl001", "e226", "etamacro",
                "fffff800", "finnis", "fit1d", "fit1p", "fit2d", "fit2p", "forplan", "ganges",
                "gfrd-pnc", "greenbea", "greenbeb", "grow15", "grow22", "grow7", "israel", "kb2",
                "lotfi", "maros", "maros-r7", "modszk1", "nesm", "perold", "pilot", "pilot4",
                "pilot87", "pilot.ja", "pilotnov", "pilot.we", "recipe", "sc105", "sc205", "sc50a",
                "sc50b", "scagr25", "scagr7", "scfxm1", "scfxm2", "scfxm3", "scorpion", "scrs8",
                "scsd1", "scsd6", "scsd8", "sctap1", "sctap2", "sctap3", "seba", "share1b", "share2b",
                "shell", "ship04l", "ship04s", "ship08l", "ship08s", "ship12l", "ship12s", "sierra",
                "stair", "standata", "standgub", "standmps", "stocfor1", "stocfor2",
                "tuff", "vtp.base", "wood1p", "woodw",
            ).map { RemoteFile(it, "$it.mps", emps = true) },
        ),
    )

    val netlibInfeas = ExternalCollection(
        id = "netlib-infeas",
        url = "https://old.sztaki.hu/~meszaros/public_ftp/lptestset/infeas",
        license = "Netlib / Meszaros infeasible LP test set (academic; J.W. Chinneck & C. Meszaros)",
        reason = "34 infeasible LP instances in gzipped MPC format; fetched rather than vendored",
        fetch = FetchMethod.HttpFiles(
            listOf(
                "bgdbg1", "bgetam", "bgindy", "bgprtr", "box1", "ceria3d", "chemcom", "cplex1",
                "cplex2", "ex72a", "ex73a", "forest6", "galenet", "gams10am", "gams30am", "gams60am",
                "gas11", "gosh", "gran", "greenbei", "itest2", "itest6", "klein1", "klein2", "klein3",
                "mondou2", "pang", "pilot4i", "qual", "reactor", "refinery", "self", "vol1", "woodinfe",
            ).map { RemoteFile("$it.gz", "$it.mps", emps = true) },
        ),
    )

    val kenningtonLp = ExternalCollection(
        id = "kennington-lp",
        url = "https://www.netlib.org/lp/data/kennington",
        license = "Netlib Kennington LP collection (public academic benchmarks; Carolan et al. 1990)",
        reason = "16 medium-to-large network-dominated LPs in gzipped MPC format; fetched rather than vendored",
        fetch = FetchMethod.HttpFiles(
            listOf(
                "cre-a", "cre-b", "cre-c", "cre-d", "ken-07", "ken-11", "ken-13", "ken-18",
                "osa-07", "osa-14", "osa-30", "osa-60", "pds-02", "pds-06", "pds-10", "pds-20",
            ).map { RemoteFile("$it.gz", "$it.mps", emps = true) },
        ),
    )

    val meszarosProblematic = ExternalCollection(
        id = "meszaros-problematic",
        url = "https://old.sztaki.hu/~meszaros/public_ftp/lptestset/problematic",
        license = "Meszaros LP test set (academic; Csaba Meszaros, MTA SZTAKI)",
        reason = "9 numerically ill-conditioned LP instances in gzipped MPC format; fetched rather than vendored",
        fetch = FetchMethod.HttpFiles(
            listOf(
                "de063155", "de063157", "de080285", "gen", "gen1", "gen2", "gen4", "iprob", "l30",
            ).map { RemoteFile("$it.gz", "$it.mps", emps = true) },
        ),
    )

    val meszarosMisc = ExternalCollection(
        id = "meszaros-misc",
        url = "https://old.sztaki.hu/~meszaros/public_ftp/lptestset",
        license = "Meszaros LP test set (academic; Csaba Meszaros, MTA SZTAKI)",
        reason = "244 diverse LP instances from Meszaros misc/ and New/ (gzipped MPC); " +
            "fetched rather than vendored",
        fetch = FetchMethod.HttpFiles(
            listOf(
                "aa01", "aa03", "aa3", "aa4", "aa5", "aa6", "air02", "air03", "air04", "air05", "air06",
                "aircraft", "bas1lp", "baxter", "car4", "cari", "ch", "co5", "co9", "complex", "cq5",
                "cq9", "cr42", "crew1", "dano3mip", "dbic1", "dbir1", "dbir2", "delf000", "delf001",
                "delf002", "delf003", "delf004", "delf005", "delf006", "delf007", "delf008", "delf009",
                "delf010", "delf011", "delf012", "delf013", "delf014", "delf015", "delf017", "delf018",
                "delf019", "delf020", "delf021", "delf022", "delf023", "delf024", "delf025", "delf026",
                "delf027", "delf028", "delf029", "delf030", "delf031", "delf032", "delf033", "delf034",
                "delf035", "delf036", "df2177", "disp3", "dsbmip", "e18", "ex3sta1", "farm", "gams10a",
                "gams30a", "ge", "iiasa", "jendrec1", "kent", "kl02", "kleemin3", "kleemin4", "kleemin5",
                "kleemin6", "kleemin7", "kleemin8", "l9", "large000", "large001", "large002", "large003",
                "large004", "large005", "large006", "large007", "large008", "large009", "large010",
                "large011", "large012", "large013", "large014", "large015", "large016", "large017",
                "large018", "large019", "large020", "large021", "large022", "large023", "large024",
                "large025", "large026", "large027", "large028", "large029", "large030", "large031",
                "large032", "large033", "large034", "large035", "large036", "lp22", "lpl1", "lpl2",
                "lpl3", "mod2", "model1", "model10", "model11", "model2", "model3", "model4", "model5",
                "model6", "model7", "model8", "model9", "multi", "nemsafm", "nemscem", "nemsemm1",
                "nemsemm2", "nemspmm1", "nemspmm2", "nemswrld", "nl", "nsct1", "nsct2", "nsic1", "nsic2",
                "nsir1", "nsir2", "nug05", "nug06", "nug07", "nug08", "nug12", "nug15", "nw14", "orna1",
                "orna2", "orna3", "orna4", "orna7", "orswq2", "p0033", "p0040", "p010", "p0201", "p0282",
                "p0291", "p05", "p0548", "p19", "p2756", "p6000", "pcb1000", "pcb3000", "pf2177",
                "pldd000b", "pldd001b", "pldd002b", "pldd003b", "pldd004b", "pldd005b", "pldd006b",
                "pldd007b", "pldd008b", "pldd009b", "pldd010b", "pldd011b", "pldd012b", "primagaz",
                "problem", "progas", "qiulp", "r05", "rat1", "rat5", "rat7a", "refine", "rlfddd",
                "rlfdual", "rlfprim", "rosen1", "rosen10", "rosen2", "rosen7", "rosen8", "route",
                "seymourl", "slptsk", "small000", "small001", "small002", "small003", "small004",
                "small005", "small006", "small007", "small008", "small009", "small010", "small011",
                "small012", "small013", "small014", "small015", "small016", "south31", "stat96v1",
                "stat96v3", "stat96v4", "stat96v5", "sws", "t0331-4l", "testbig", "ulevimin", "us04",
                "world", "zed",
            ).map { RemoteFile("misc/$it.gz", "$it.mps", emps = true) } + listOf(
                "karted", "tp-6", "ts-palko",
            ).map { RemoteFile("New/$it.gz", "$it.mps", emps = true) },
        ),
    )

    val meszarosStochlp = ExternalCollection(
        id = "meszaros-stochlp",
        url = "https://old.sztaki.hu/~meszaros/public_ftp/lptestset/stochlp",
        license = "Meszaros LP test set (academic; Csaba Meszaros, MTA SZTAKI)",
        reason = "119 two-stage stochastic LP instances (gzipped MPC); " +
            "fetched rather than vendored",
        fetch = FetchMethod.HttpFiles(
            listOf(
                "aircraft", "cep1", "deter0", "deter1", "deter2", "deter3", "deter4", "deter5",
                "deter6", "deter7", "deter8", "fxm2-16", "fxm2-6", "fxm3_16", "fxm3_6", "fxm4_6",
                "pgp2", "pltexpa2-16", "pltexpa2-6", "pltexpa3_16", "pltexpa3_6", "pltexpa4_6",
                "sc205-2r-100", "sc205-2r-16", "sc205-2r-1600", "sc205-2r-200", "sc205-2r-27",
                "sc205-2r-32", "sc205-2r-4", "sc205-2r-400", "sc205-2r-50", "sc205-2r-64", "sc205-2r-8",
                "sc205-2r-800", "scagr7-2b-16", "scagr7-2b-4", "scagr7-2b-64", "scagr7-2c-16",
                "scagr7-2c-4", "scagr7-2c-64", "scagr7-2r-108", "scagr7-2r-16", "scagr7-2r-216",
                "scagr7-2r-27", "scagr7-2r-32", "scagr7-2r-4", "scagr7-2r-432", "scagr7-2r-54",
                "scagr7-2r-64", "scagr7-2r-8", "scagr7-2r-864", "scfxm1-2b-16", "scfxm1-2b-4",
                "scfxm1-2b-64", "scfxm1-2c-4", "scfxm1-2r-128", "scfxm1-2r-16", "scfxm1-2r-256",
                "scfxm1-2r-27", "scfxm1-2r-32", "scfxm1-2r-4", "scfxm1-2r-64", "scfxm1-2r-8",
                "scfxm1-2r-96", "scrs8-2b-16", "scrs8-2b-4", "scrs8-2b-64", "scrs8-2c-16",
                "scrs8-2c-32", "scrs8-2c-4", "scrs8-2c-64", "scrs8-2c-8", "scrs8-2r-128",
                "scrs8-2r-16", "scrs8-2r-256", "scrs8-2r-27", "scrs8-2r-32", "scrs8-2r-4",
                "scrs8-2r-512", "scrs8-2r-64", "scrs8-2r-64b", "scrs8-2r-8", "scsd8-2b-16",
                "scsd8-2b-4", "scsd8-2b-64", "scsd8-2c-16", "scsd8-2c-4", "scsd8-2c-64",
                "scsd8-2r-108", "scsd8-2r-16", "scsd8-2r-216", "scsd8-2r-27", "scsd8-2r-32",
                "scsd8-2r-4", "scsd8-2r-432", "scsd8-2r-54", "scsd8-2r-64", "scsd8-2r-8",
                "scsd8-2r-8b", "sctap1-2b-16", "sctap1-2b-4", "sctap1-2b-64", "sctap1-2c-16",
                "sctap1-2c-4", "sctap1-2c-64", "sctap1-2r-108", "sctap1-2r-16", "sctap1-2r-216",
                "sctap1-2r-27", "sctap1-2r-32", "sctap1-2r-4", "sctap1-2r-480", "sctap1-2r-54",
                "sctap1-2r-64", "sctap1-2r-8", "sctap1-2r-8b", "stormg2-125", "stormg2-27", "stormg2-8",
            ).map { RemoteFile("$it.gz", "$it.mps", emps = true) },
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
