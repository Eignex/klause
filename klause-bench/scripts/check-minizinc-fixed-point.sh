#!/usr/bin/env bash
set -Eeuo pipefail
trap 'printf "Witness checker failed at line %s\n" "$LINENO" >&2' ERR

# Compile the original model with every decision fixed by a DZN assignment.
# The request supplies base64-encoded sources and the integer objective name.
request=$1
[[ $2 == --output ]]
output=$3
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

verify_bytes "$compiler" "$(jq -er .compilerSha256 <<< "$request")"
"$compiler" --version > "$output/compiler-version.txt"
jq -er .modelBase64 <<< "$request" | base64 -d > "$output/model.mzn"
verify_bytes "$output/model.mzn" "$(jq -er .modelSha256 <<< "$request")"
objectiveName=$(jq -er .objectiveName <<< "$request")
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
        "$dir/source.dzn" "$dir/point.dzn" "$@" > "$dir/$result.out" 2> "$dir/$result.err"
}

mkdir -p "$output/points"
for index in $(jq -er '.points | keys[]' <<< "$request"); do
    point=$(jq -ec --argjson index "$index" '.points[$index]' <<< "$request")
    dir="$output/points/$index"
    mkdir -p "$dir"
    jq -er .dataBase64 <<< "$point" | base64 -d > "$dir/source.dzn"
    verify_bytes "$dir/source.dzn" "$(jq -er .dataSha256 <<< "$point")"
    jq -er .witnessBase64 <<< "$point" | base64 -d > "$dir/witness.dzn"
    verify_bytes "$dir/witness.dzn" "$(jq -er .witnessSha256 <<< "$point")"
    objective=$(jq -er .objective <<< "$point")
    [[ $objective =~ ^-?[0-9]+$ ]]
    [[ $(awk -v line="_objective = $objective;" '$0 == line { n++ } END { print n+0 }' "$dir/witness.dzn") == 1 ]]
    sed '/^_objective = /d' "$dir/witness.dzn" > "$dir/point.dzn"

    compile "$dir" source
    [[ $(awk -v line="SOURCE_OBJECTIVE=$objective" '$0 == line { n++ } END { print n+0 }' "$dir/source.out") == 1 ]]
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
    jq -c '{name,objective,dataSha256,witnessSha256,status:"valid",objectiveNegation:"rejected"}' <<< "$point"
done > "$output/receipts.jsonl"

cd "$output"
find . -type f ! -name SHA256SUMS | LC_ALL=C sort | while IFS= read -r file; do
    sha256sum "$file"
done > SHA256SUMS
