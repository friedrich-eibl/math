# math

Friedrich Eibl

Partial results on problems from [erdosproblems.com](https://www.erdosproblems.com), each with a paper and a Lean 4 + Mathlib formalization. None of these problems is solved here; each folder proves a bound or a related result.

## Results

| Problem | Result | Formalized in Lean | Status |
|---|---|---|---|
| [#452](https://www.erdosproblems.com/452) ([folder](erdos-452)) | Lower bound H(x) ≥ c · log x · log log log x / (log log x)², a log log log x factor above the Chinese remainder construction | In full | Provisional review at [erdosproblemaday.com](https://erdosproblemaday.com/submission/y7n933); the reviewer's rebuild of the Lean proof is pending |
| [#1088](https://www.erdosproblems.com/1088) ([folder](erdos-1088)) | f_d(n) ≤ 2^{C_n √d}, removing the log factor from the 2^{O(√d log d)} bound of Howe–Huffman–Kohlmeyer–Kruer, who first answered Erdős's o(d) question; plus one extra point in the lower bound, f_d(n) ≥ C(d+1, s) + 2 | In full | Verified at [erdosproblemaday.com](https://erdosproblemaday.com/submission/r4m9dy); formal-conjectures issue [#10672](https://github.com/google-deepmind/formal-conjectures/issues/10672) |
| [#938](https://www.erdosproblems.com/938) ([folder](erdos-938)) | First nontrivial upper bounds we know of for progressions of consecutive powerful numbers: A(X) ≪ X^{9/20}, R(X) ≪ X^{2/5}, A(X) ≪ X^{27/64+ε}, and A(X) ≪ X^ε under abc; extends Andrei's computation to 643 triples below 10³⁶ | The X^{9/20} and X^{2/5} bounds, the unboundedness equivalence, and the abc corollary (abc as an explicit hypothesis). The 27/64 bound and the Pell result are not formalized | Not yet reviewed |

Each folder's README states exactly what is proved, and its `lean/README.md` lists the deviations from the paper and a file-by-file map.

## Layout

Each `erdos-<n>/` folder has

* `paper/`: the write-up (`.tex` and `.pdf`),
* `lean/`: a Lean project; `Statement.lean` holds the formal statements and is the only part that must be checked by hand,
* for #938, `computation/`: certificates and two independent checkers (`./verify.sh`).

## Checking a Lean proof

Requires [elan](https://github.com/leanprover/elan). Every project is pinned to Lean `v4.37.0-rc2` and the same Mathlib commit.

```
cd erdos-<n>/lean
lake exe cache get          # downloads prebuilt Mathlib
lake build
lake env lean CheckAxioms.lean
```

`CheckAxioms.lean` runs `#print axioms` on the main theorems. The expected output is only `propext`, `Classical.choice` and `Quot.sound`, and the sources contain no `sorry`. A GitHub Actions workflow rebuilds the #452 proof on every change.

## Use of AI

These results were produced with AI assistance. The arguments were first drafted with OpenAI ChatGPT, and the Lean formalizations were written with Anthropic Claude. The Lean proofs check the stated theorems mechanically, but the formal statements, the unformalized parts and the literature claims still need human review.
