#!/usr/bin/env bash
set -Eeuo pipefail
trap 'printf "Witness checker failed at line %s\n" "$LINENO" >&2' ERR

# Compile the original model with every decision fixed by a DZN assignment.
# The request supplies model digests and bytes, then each point's identity and bytes.
compilerHash=$1
modelHash=$2
modelBase64=$3
objectiveName=$4
shift 4
(( $# >= 8 && $# % 6 == 2 ))
[[ ${@: -2:1} == --output ]]
output=${@: -1}
root=$(cd "$(dirname "$0")/../.." && pwd)
runtime="$root/klause-bench/build/lab-runtime/minizinc"
compiler="$runtime/bin/minizinc"
config="$root/klause-mzn-lib/share/minizinc/solvers/klause.msc"
mkdir -p "$output"
output=$(cd "$output" && pwd)

verify_bytes() {
    local file=$1 hash=$2 observed remainder
    [[ $hash =~ ^[0-9a-f]{64}$ ]]
    read -r observed remainder < <(sha256sum "$file")
    [[ $observed == "$hash" ]]
}

verify_bytes "$compiler" "$compilerHash"
"$compiler" --version > "$output/compiler-version.txt"
printf '%s' "$modelBase64" | base64 -d > "$output/model.mzn"
verify_bytes "$output/model.mzn" "$modelHash"
[[ $objectiveName =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]]
printf 'constraint trace_stdout("SOURCE_OBJECTIVE=" ++ show(fix(%s)) ++ "\\n", true);\n' \
    "$objectiveName" > "$output/trace.mzn"

compile() {
    local dir=$1 result=$2
    shift 2
    "$compiler" --compile --solver "$config" --stdlib-dir "$runtime/share/minizinc" -G std \
        --random-seed 1 --json-stream --no-output-ozn \
        -D 'mzn_ignore_symmetry_breaking_constraints=false; mzn_ignore_redundant_constraints=false;' \
        --fzn "$dir/$result.fzn" "$output/trace.mzn" "$output/model.mzn" \
        "$dir/source.dzn" "$dir/point.dzn" "$@" > "$dir/$result.out" 2> "$dir/$result.err" || {
        cat "$dir/$result.out" "$dir/$result.err" >&2
        return 1
    }
}

mkdir -p "$output/points"
index=0
while [[ $# -gt 2 ]]; do
    name=$1
    objective=$2
    dataHash=$3
    dataBase64=$4
    witnessHash=$5
    witnessBase64=$6
    shift 6
    [[ $name =~ ^[A-Za-z0-9_.-]+(/[A-Za-z0-9_.-]+)*$ && $objective =~ ^-?[0-9]+$ ]]
    dir="$output/points/$index"
    ((index += 1))
    mkdir -p "$dir"
    printf '%s' "$dataBase64" | base64 -d > "$dir/source.dzn"
    verify_bytes "$dir/source.dzn" "$dataHash"
    printf '%s' "$witnessBase64" | base64 -d > "$dir/witness.dzn"
    verify_bytes "$dir/witness.dzn" "$witnessHash"
    [[ $(awk -v line="_objective = $objective;" '$0 == line { n++ } END { print n+0 }' "$dir/witness.dzn") == 1 ]]
    sed '/^_objective = /d' "$dir/witness.dzn" > "$dir/point.dzn"

    compile "$dir" source
    awk -v value="$objective" '
        index($0, "\"type\": \"trace\"") && index($0, "\"message\": \"SOURCE_OBJECTIVE=" value "\\n\"") { matches++ }
        END { exit (matches != 1) }
    ' "$dir/source.out"
    awk '
        /^constraint / { failed = 1 }
        /^var / {
            if ($2 !~ /^-?[0-9]+\.\.-?[0-9]+:$/) failed = 1
            split($2, bounds, /\.\./)
            sub(/:$/, "", bounds[2])
            if (bounds[1] != bounds[2]) failed = 1
        }
        /^solve / { solvers++ }
        END { exit (failed || solvers != 1) }
    ' "$dir/source.fzn"

    printf 'constraint %s != %s;\n' "$objectiveName" "$objective" > "$dir/wrong-objective.mzn"
    compile "$dir" wrong-objective "$dir/wrong-objective.mzn"
    awk '$0 == "constraint bool_eq(false,true);" { rejected=1 } END { exit !rejected }' "$dir/wrong-objective.fzn"
    printf '%s\t%s\t%s\t%s\tvalid\trejected\n' "$name" "$objective" "$dataHash" "$witnessHash"
done > "$output/receipts.tsv"

cd "$output"
find . -type f ! -name SHA256SUMS | LC_ALL=C sort | while IFS= read -r file; do
    sha256sum "$file"
done > SHA256SUMS
