# When Is Information Useless?

Suppose you have to pick 4 models out of 8 for a batch of tasks, and two different task distributions share the exact same individual and pairwise success rates—so second-order statistics cannot tell them apart. If someone hands you a noisy clue about which batch you are facing, how much information can it carry before it actually changes your choice?

This repository holds the code, data, and Lean 4 proofs for *When Is Information Useless? Decision Value and Rate–Distortion in Model Portfolio Selection* ([PDF](https://github.com/Wellshh/information-is-useless/releases/download/v2.1/Information-Theory-Report-v2.1.pdf)) by Junyan Bai. It grew out of an EDA/routing subproblem in my research and became my final Open Question project for **EE411 (Information Theory and Coding)** at SUSTech, taught by Prof. Rui Wang ([syllabus](https://mirrors.sustech.edu.cn/courses/syllabus/html/EE411.html)).

![Zero-gain plateau geometry comparing a binary symmetric channel and a binary erasure channel at equal mutual information](docs/overview.png)

## Main findings

- **Zero-gain capacity:** A signal yields no expected gain as long as the posterior stays inside the prior-optimal portfolio's interval $[L, U]$. Asymmetric signals (such as Z-channels) can waste strictly more bits than a BSC with the same payoff.
- **Channel reversals:** Giving a BSC and a BEC the same mutual information does not determine which one is better. Their ranking crosses once in a simple parity family, and exactly three times in an explicit 8-bit construction (formalized in Lean).
- **Real benchmarks:** Across 388 matched batch pairs from LiveCodeBench, MBPP, and ASlib SAT12-ALL, there are 16 three-reversal pairs under relative coverage (11 under raw coverage) and 8 two-reversal pairs at prior kinks under raw coverage. At 0.5 bit, dropping channel symmetry accounts for almost the entire gap to the rate–distortion frontier, though absolute gains remain small (median ~0.034 pp).

## Quick start

Requires a POSIX shell and Python 3.11+ (standard library only, no extra packages).

```sh
git clone https://github.com/Wellshh/information-is-useless.git
cd information-is-useless
./reproduce.sh
```

Outputs are written to `results/`. To pick a different output folder or Python interpreter, run `REPLAY_PYTHON=python3.14 ./reproduce.sh my-results`.

- `results/phase4/` — main run: coverage counts, parity checks, BSC/BEC reversal brackets, and 0.5-bit frontiers.
- `results/phase5/` — follow-up checks: raw coverage, multi-budget sweep (`0.10/0.25/0.50/0.75` bit), biased priors, and MBPP deduplication.
- `results/tables/` — LaTeX table rows used in the report.
- `results/figures/` — standalone TikZ sources for the empirical figures (compile with Tectonic or TeX Live with `standalone`, TikZ, and `newtx`).

In `results/phase5/panels.csv`, the pooled counts of 0/1/2/3 interior reversals are `5/367/0/16` (relative coverage) and `75/294/8/11` (raw coverage). To verify exact checksums against the macOS arm64 / Python 3.14.5 run (minor last-digit float differences can occur on other platforms):

```sh
cd results && shasum -a 256 -c ../experiments/expected.sha256
```

## Lean 4 proofs

With `elan` and `git` installed (the first build fetches the pinned Lean 4.24.0 toolchain and Mathlib cache):

```sh
cd lean
lake exe cache get
lake build
```

A good entry point is `lean/InfoAudit/EndToEnd.lean`, which proves `InfoAudit.Raw.row_to_reversals` directly from the 28,000-row distributions to all three exact reversal brackets.

## Repo layout

- `data/` — binary outcome matrices (`lcb`, `mbpp`, `sat60/300/1200`, deduplicated `unique`) and the 500 8-model pools in `pools.zip`. The three SAT cutoffs reuse the same tasks and pools.
- `experiments/phase4/` — main Python scripts (exact envelopes, interval-checked root finding, Blahut–Arimoto frontiers).
- `experiments/phase5/` — sensitivity checks, summary tables, and TikZ figure scripts.
- `lean/` — Lean 4.24.0 formalization (`InfoAudit`).
- `docs/` — README preview image.

## Data sources and licenses

- **Code:** [MIT](LICENSE) (citation metadata in [CITATION.cff](CITATION.cff)).
- **LiveCodeBench & MBPP:** derived from [LLMRouterBench](https://huggingface.co/datasets/NPULH/LLMRouterBench/tree/b95870f9e60c589e82f7972c91ffa8de9ca89f85) ([MIT license](data/licenses/LLMRouterBench-MIT.txt)).
- **SAT12-ALL (60s / 300s / 1200s):** derived from [ASlib SAT12-ALL](https://github.com/coseal/aslib_data/tree/551b22beef8df17de59286b4822ef720e0aa4d6f/SAT12-ALL) by L. Xu, F. Hutter, H. Hoos, and K. Leyton-Brown; please cite [Bischl et al. (2016)](https://doi.org/10.1016/j.artint.2016.04.003) ([GPLv3](data/licenses/ASlib-GPL-3.0.txt)).
