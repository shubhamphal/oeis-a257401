# The Exact Asymptotic Diameter of the n x n x n Rubik's Cube (OEIS A257401)

This repository provides a complete, self-contained Lean 4 determination of the exact leading constant in the asymptotic worst-case solution length (God's number) of the $n \times n \times n$ Rubik's cube in both the half-turn slice turn metric (STM) and the quarter-turn slice metric (SQTM), together with the exact asymptotic Cayley diameter of the full $n \times n \times n$ supercube group in both metrics and the companion 12-page AMS paper in [`paper/oeis_a257401.pdf`](paper/oeis_a257401.pdf) ([LaTeX source](paper/oeis_a257401.tex)).

## Mathematical summary

In the slice turn metric on the $n \times n \times n$ Rubik's cube, a single move rotates any axis-orthogonal slice by $90^\circ$, $180^\circ$, or $270^\circ$ (in SQTM, only $90^\circ$ and $270^\circ$ rotations are unit moves), and a state is solved when each of the six faces has a uniform distinct color. Demaine, Demaine, Eisenstat, Lubiw, and Winslow (*Algorithms -- ESA 2011*, LNCS 6942, pp. 689-700; arXiv:1106.5736) proved that $\mathrm{diam}(n) = \Theta(n^2 / \log n)$ with counting lower bound $(\frac{1}{4}\log(24!/(4!)^6) - o(1))\,n^2/\log n$; Ben Whitmore (May 31, 2021) conjectured on [OEIS A257401](https://oeis.org/A257401) (cf. [OEIS A256573](https://oeis.org/A256573)) that this lower bound is asymptotically exact; and Mrzyglocki, Rokicki, Perroni-Scharf, and Demaine (arXiv:2611.11018, 2026) achieved $(30.5 + o(1))\,n^2/\log_2 n$, within a factor of $2.3677$ of the lower bound.

Over only two Mathlib imports (`Mathlib.Analysis.SpecialFunctions.Log.Basic` and `Mathlib.GroupTheory.Perm.Sign`), using a twelve-pass balanced quarter-turn telescoping conjugation stream across disjoint row and column strips, pure Niklas three-cycle generation of $G_0 = A_{24} \times A_{24}$, uniform gap-independent coupled Doeblin minorization on $G_0 \times G_0$, an amplified Paley-Zygmund product covering code reaching the exact Shannon limit, functorial reflection-equivariant $O(n)$ core and single-depth reductions, and binary divide-and-conquer over interior slice depths, we prove:

1. **Exact asymptotic diameter in STM** (`OeisA257401.oeis_a257401`): $\lim_{n \to \infty} \mathrm{diam}(n)\log n / n^2 = \frac{1}{4}\log(24!/(4!)^6) \approx 8.9291016040$ (equivalently $\frac{1}{4}\log_2(24!/(4!)^6) \approx 12.8819706037$ in base $2$), resolving Whitmore's OEIS A257401 conjecture.
2. **Exact asymptotic diameter in SQTM and metric equivalence** (`OeisA257401.quarterTurnDiameter_asymptotic`, `OeisA257401.quarterTurnDiameter_div_diameter_tendsto_one`): $\lim_{n \to \infty} \mathrm{diam}_{\mathrm{QT}}(n)\log n / n^2 = \frac{1}{4}\log(24!/(4!)^6)$ and $\lim_{n \to \infty} \mathrm{diam}_{\mathrm{QT}}(n)/\mathrm{diam}(n) = 1$.
3. **Exact asymptotic supercube Cayley diameter in STM and SQTM** (`OeisA257401.supercubeDiameter_asymptotic`, `OeisA257401.supercubeQTDiameter_asymptotic`): Both $\mathrm{diam}^{\mathrm{sup}}(n)\log n / n^2$ and $\mathrm{diam}^{\mathrm{sup}}_{\mathrm{QT}}(n)\log n / n^2$ converge to $\frac{1}{4}\log(24!/2) \approx 13.5228955544$ ($\approx 19.5094143548$ in base $2$).

## Repository layout

- `OeisA257401.lean` (9,348 lines): Complete, self-contained formalization (namespace `OeisA257401`, 335 declarations: 25 public, 310 private) over two Mathlib imports, with zero `sorry`, zero `decide` or `native_decide`, zero heartbeat overrides, and strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (163 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying all five exported theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/oeis_a257401.tex`, `paper/oeis_a257401.pdf`: Self-contained 12-page AMS mathematical paper aligned declaration-by-declaration with `OeisA257401.lean`.
- `formalization.yaml`: Palomar `v0.4` formalization manifest.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib build configuration.

## Building and verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and license

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
