# Sharp local tests for rotation near Newtonian central lines

Amos Poznanski · Research manuscript and Lean 4 development · Apache-2.0

[Paper](CentralLines.pdf) · [LaTeX source](manuscript/CentralLines.tex) · [Proof audit](VERIFICATION.md) · [Lean statements](Challenge.lean) · [Lean proofs](Solution.lean) · [Project metadata](formalization.yaml)

A measurement is one initial derivative of order one through four of one half squared pair distance. The geometry is known. The aim is to bound the instantaneous rotation residual whenever all chosen readings are small. A position-dependent choice is made before the velocity is known.

For a finite inclusive speed cap above reference rotation the sharp count is 2N−1 below a panel threshold and 2N at or above it. For one fixed list throughout the neighborhood the cost is 4N−6. We classify the triples that admit the smaller count uniformly without a speed cap, derive the symmetric speed threshold, construct two four-body examples for every finite cap, and give a six-body obstruction. The manuscript states the assumptions and remaining open cases.

## What Palomar compares

The substantive formalization is here. The accompanying manuscript is the mathematical source. The central comparisons are the exact capped test for two normalized quadratics and the exceptional mass among the six symmetric quadratics. The other targets verify supporting algebraic results. [VERIFICATION.md](VERIFICATION.md) describes the scope of each. The paper also contains analytic arguments and exact computations outside Lean.

Lean 4.36.0 is pinned. There are no external Lean packages. From this directory run

```sh
lake build
lake comparator
```

The independent Challenge file has 20 deliberate statement placeholders. Solution imports only Init and has no proof holes. On Linux, Comparator uses bubblewrap. The optional stronger check is `lake comparator --paranoid`. This repository includes local logs with the limitations described in the proof audit.

## Reproducing the mathematics

Tested on Linux x86-64 with Python 3.12.16, NumPy 2.3.5, SymPy 1.14.0, GNU C++ 14.2 and GMP development headers. No GPU or training input is required. With these dependencies installed, run

```sh
bash checks/run.sh
python3 checks/brackets.py
python3 checks/fixed.py
```

The first command compiles two small C++ helpers in a temporary directory, reconstructs all 142,506 five-row panels, evaluates the exact certificates and checks four deterministic tables byte for byte. The other commands verify rational endpoint signs and test linearized ranks. On a fresh checkout preserve CSV bytes. Run `sha256sum --check --quiet SHA256SUMS` to check the delivered sources and evidence.

For the manuscript use a standard TeX Live installation with pdfLaTeX and the AMS, geometry, fancyhdr, hyperref, xcolor and booktabs packages. From the repository root run

```sh
pdflatex -halt-on-error manuscript/CentralLines.tex
pdflatex -halt-on-error manuscript/CentralLines.tex
pdflatex -halt-on-error manuscript/CentralLines.tex
```

A recompiled PDF can have a different timestamp or font map. Check the original hashes before rebuilding.

## Credits and review

Amos Poznanski directed the research. OpenAI Codex developed the mathematical arguments, formal proof code, verification programs and manuscript with prior project material. QFON experiments motivated the question. The conclusions do not rely on a learned score. Review is internal and AI-assisted. No external referee review, priority determination or registry acceptance is claimed.
