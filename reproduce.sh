#!/bin/sh
set -eu

repo_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
output_dir=${1:-"$repo_dir/results"}
replay_python=${REPLAY_PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1

mkdir -- "$output_dir"
input_dir=$(mktemp -d)
trap 'rm -rf "$input_dir"' EXIT
"$replay_python" -m zipfile -e "$repo_dir/data/pools.zip" "$input_dir"
ln -s "$repo_dir/data" "$input_dir/data"

phase4="$output_dir/phase4"
phase5="$output_dir/phase5"
scripts="$repo_dir/experiments"
"$replay_python" -u "$scripts/phase4/run.py" "$phase4" --root "$input_dir"
"$replay_python" -u "$scripts/phase5/e4.py" "$phase5" "$phase4" --root "$input_dir"
"$replay_python" "$scripts/phase5/summary.py" "$phase5" "$phase4" "$output_dir/tables"
"$replay_python" "$scripts/phase5/draw.py" "$phase5" "$phase4" "$output_dir/figures"
printf 'Results written to %s\n' "$output_dir"
