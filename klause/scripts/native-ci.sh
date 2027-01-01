#!/usr/bin/env bash
set -euo pipefail

(($# > 0)) || { echo "usage: native-ci.sh <task>..." >&2; exit 2; }
cache_option=${NATIVE_CACHE_OPTION:---build-cache}
test_repeat=${NATIVE_TEST_REPEAT:-1}
max_workers=${NATIVE_MAX_WORKERS:-4}
jvmargs=${NATIVE_GRADLE_JVMARGS:--Xmx6g -XX:MaxMetaspaceSize=1g -XX:+UseParallelGC}
options=(
  --no-daemon
  "--max-workers=$max_workers"
  "-Dorg.gradle.jvmargs=$jvmargs"
  --console=plain
  --info
  --stacktrace
  "$cache_option"
)
tasks=("$@")
repeat_tasks=(:klause-solver:linuxX64Test)
for task in "${tasks[@]}"; do
  if [[ "$task" == ":klause-solver:linuxX64TestParallel" || "$task" == "linuxX64TestAll" ]]; then
    repeat_tasks=(
      :klause-solver:linuxX64TestShard1
      :klause-solver:linuxX64TestShard2
      :klause-solver:linuxX64TestShard3
      :klause-solver:linuxX64TestShard4
    )
    break
  fi
done
log=$(mktemp)
trap 'rm -f "$log"' EXIT

recovered_kotlin_metadata() {
  grep -Fq "A problem occurred configuring project ':buildSrc'." "$log" || return 1
  grep -Fq "Could not resolve all artifacts for configuration 'classpath'." "$log" || return 1
  grep -Fq 'Could not find org.jetbrains.kotlin:kotlin-gradle-plugins-bom:' "$log" || return 1
  # A task failure must never rerun compilation or tests.
  if grep -q '^> Task ' "$log"; then return 1; fi

  local urls url status
  mapfile -t urls < <(sed -nE 's@^Resource missing\. \[HTTP (GET|HEAD): (https://repo\.maven\.apache\.org/maven2/org/jetbrains/kotlin/[a-zA-Z0-9._/-]+\.pom)\]$@\2@p' "$log" | sort -u)
  ((${#urls[@]} > 0 && ${#urls[@]} <= 10)) || return 1
  for url in "${urls[@]}"; do
    status=$(curl --silent --show-error --location --head --output /dev/null --write-out '%{http_code}' \
      --connect-timeout 5 --max-time 10 "$url") || return 1
    [[ "$status" == 200 ]] || return 1
  done
}

if ./gradlew "${options[@]}" "${tasks[@]}" 2>&1 | tee "$log"; then
  :
else
  statuses=("${PIPESTATUS[@]}")
  ((statuses[0] != 0)) || exit "${statuses[1]}"
  recovered_kotlin_metadata || exit "${statuses[0]}"
  printf '\nKotlin metadata is available after a configuration-time miss; retrying once with refreshed dependencies.\n'
  # Gradle caches missing metadata per repository; discard that negative entry.
  ./gradlew "${options[@]}" --refresh-dependencies "${tasks[@]}"
fi

# Separate processes give every iteration fresh test fixtures and runtime state.
for ((iteration = 2; iteration <= test_repeat; iteration++)); do
  printf '\nNative test process %s of %s\n' "$iteration" "$test_repeat"
  ./gradlew "${options[@]}" "${repeat_tasks[@]}" --rerun
done
