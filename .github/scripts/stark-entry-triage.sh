#!/usr/bin/env bash
# The step of .github/workflows/stark-entry-triage.yml, in a file so that it can be run locally:
#   bash .github/scripts/stark-entry-triage.sh <head commit> [true|false: the entry is the author's own]
# Run it from a checkout of main. It fetches the commit when it is missing and never checks it out.
# Exit codes: 0 pass or no entry touched, 1 refused, 2 could not run.
set -euo pipefail
head=$1
own=${2:-false}
[[ "$head" =~ ^[0-9a-f]{40}$ ]] || { echo "not a full commit id"; exit 2; }
summary=${GITHUB_STEP_SUMMARY:-/dev/null}
say() { echo "$1" | tee -a "$summary"; }

base=$(git rev-parse HEAD)
git cat-file -e "$head^{commit}" 2>/dev/null || git fetch --quiet --no-tags --no-recurse-submodules origin "$head" || { say "Triage could not run: the commit could not be fetched."; exit 2; }

rc=0
git diff --quiet --no-ext-diff --no-textconv "$base...$head" -- stark/submission || rc=$?
if [ "$rc" -eq 0 ]; then say "No entry is touched: triage does not apply."; exit 0; fi
if [ "$rc" -ne 1 ]; then say "Triage could not run (git exit $rc)."; exit 2; fi

args=("$base" --head "$head" --json)
if [ "$own" = true ]; then args+=(--own-entry); fi
out=$(mktemp)
rc=0
node_modules/.bin/tsx src/stark/triage.ts "${args[@]}" > "$out" 2>&1 || rc=$?
# file names chosen by the pull request must not be read as workflow commands
stop=$(od -An -N16 -tx1 /dev/urandom | tr -d ' \n')
echo "::stop-commands::$stop"
cat "$out"
echo "::$stop::"
rm -f "$out"
case "$rc" in
  0) say "Triage passed. This is not a score: the maintainer scores the entry." ;;
  1) say "Triage refused the change. The findings are in the log. No entry code was run." ;;
  *) say "Triage could not run (exit $rc)." ;;
esac
exit "$rc"
