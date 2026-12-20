#!/usr/bin/env bash
set -euo pipefail

: "${LAB_WORKTREE:?lab profile worktree is required}"
: "${OUT:?lab profile output directory is required}"

cd "$LAB_WORKTREE"
mkdir -p "$OUT"
if [[ -n "${LAB_CORPUS:-}" && -d "$LAB_CORPUS" ]]; then
  capture_cache="$LAB_CORPUS"
else
  capture_cache=$(mktemp -d "${OUT%/*}/corpus-features.XXXXXX")
  capture_cache=$(realpath -- "$capture_cache")
  trap 'rm -rf -- "$capture_cache"' EXIT
fi
export LAB_CORPUS_KEEP_PACKED=true

java="${JAVA_HOME:+$JAVA_HOME/bin/}java"
jvm=(
  --enable-native-access=ALL-UNNAMED
  -Xmx1024m -XX:ActiveProcessorCount=1
  "-Dklause.workspace.root=$LAB_WORKTREE"
  "-Dklause.bench.corpusCache=$capture_cache"
  -Dklause.bench.corpus.shared=false -Dklause.bench.declaredInputs=false
  -cp "$LAB_WORKTREE/klause-bench/build/install/klause-bench/lib/*"
)

"$java" "${jvm[@]}" com.eignex.klause.bench.target.BenchCli \
  select "$@" files=false features=false > "$OUT/selection.jsonl"
test -s "$OUT/selection.jsonl"
"$java" "${jvm[@]}" com.eignex.klause.bench.source.CommittedCorpusFeatures \
  "$capture_cache" "$OUT" --selection "$OUT/selection.jsonl"
chmod 644 "$OUT/klause-bench/corpus-features"/*.tsv.gz
