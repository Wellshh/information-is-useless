# When Is Information Useless?

> This work grew out of a subproblem in my research on electronic design automation (EDA) and combinatorial optimization. For my final Open Question project in SUSTech's EE411 (Information Theory and Coding), taught by Professor Wang Rui, I abstracted it into a question about how information affects portfolio selection. [Course syllabus](https://mirrors.sustech.edu.cn/courses/syllabus/html/EE411.html)

Reproduction code for Junyan Bai's *When Is Information Useless? Decision Value and Rate–Distortion in Model Portfolio Selection*, report v2.1. The experiments compare binary symmetric, binary erasure, and optimized channels on 388 matched task-batch pairs from five benchmark panels. [Report PDF](https://github.com/Wellshh/information-is-useless/releases/download/v2.1/Information-Theory-Report-v2.1.pdf)

## Reproduce the experiments

Use a POSIX shell and Python 3.11 or newer. The numerical run uses only the Python standard library and the bundled inputs.

```sh
git clone --branch v2.1 https://github.com/Wellshh/information-is-useless.git
cd information-is-useless
./reproduce.sh
```

The runner creates `results/`. To choose a fresh output directory or select the reference interpreter, run `REPLAY_PYTHON=python3.14 ./reproduce.sh replay-v21`.

| Output | Contents |
| --- | --- |
| `results/phase4/` | E0–E3 coverage counts, parity controls, reversal brackets, and channel frontiers |
| `results/phase5/` | E4 raw-coverage, multi-budget, biased-prior, and deduplication results |
| `results/tables/` | LaTeX table rows |
| `results/figures/` | Standalone TikZ sources for the channel and prior figures |

In `results/phase5/panels.csv`, the pooled counts of zero through three reversals are `5/367/0/16` for relative coverage and `75/294/8/11` for raw coverage. [Reference digests](experiments/expected.sha256) come from the v2.1 run on macOS arm64 with Python 3.14.5. From `results/`, compare the artifacts with `shasum -a 256 -c ../experiments/expected.sha256`. Floating-point outputs can vary with the platform.

Compile the empirical figures with Tectonic or a TeX Live installation that includes TikZ, `standalone`, and `newtx`.

## Check the Lean proofs

With elan and Git installed, run the following. The first build fetches the pinned Lean 4.24.0 and Mathlib dependencies.

```sh
cd lean
lake exe cache get
lake build
```

The `InfoAudit` library includes the formal three-reversal construction in `InfoAudit/EndToEnd.lean`.

## Data and licensing

Reproduction starts from the frozen outcome matrices and all 500 archived candidate pools in `data/pools.zip`. Each matrix column is a candidate and each row is a task. The three SAT panels use the same tasks and pools at different runtime cutoffs.

- LiveCodeBench and MBPP outcomes are drawn from [LLMRouterBench](https://huggingface.co/datasets/NPULH/LLMRouterBench/tree/b95870f9e60c589e82f7972c91ffa8de9ca89f85). The derived matrices and MBPP deduplication fixture retain the [upstream MIT notice](data/licenses/LLMRouterBench-MIT.txt).
- The binarized solver outcomes derive from [ASlib SAT12-ALL](https://github.com/coseal/aslib_data/tree/551b22beef8df17de59286b4822ef720e0aa4d6f/SAT12-ALL) by thresholding solved runs at 60, 300, and 1,200 seconds. The scenario is credited to L. Xu, F. Hutter, H. Hoos, and K. Leyton-Brown. Please cite [Bischl et al. (2016)](https://doi.org/10.1016/j.artint.2016.04.003). The ASlib data retain the [upstream GPLv3 license](data/licenses/ASlib-GPL-3.0.txt).

The project code is [MIT-licensed](LICENSE). Software citation metadata is in [CITATION.cff](CITATION.cff).
