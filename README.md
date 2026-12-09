# Breaking the $\mathrm{mad}(G) < 7$ Barrier for Tuza's Conjecture: $\mathrm{mad}(G) < 249/35$ for General Graphs

Companion code, Lean 4.36.0 formalization, and AST-audited zero-float positive-witness archive for:

> **Lluis Eriksson**, *Breaking the $\mathrm{mad}(G) < 7$ Barrier for Tuza's Conjecture: $\mathrm{mad}(G) < 249/35$ for General Graphs via Arbitrary-Core Cluster Reducibility and Asymmetric Discharging* (2026), AIRR.SCIENCE record **`ARR-2026-0PKPPVR9PP97M8VC`** (`https://airr.science/papers/ARR-2026-0PKPPVR9PP97M8VC/`).

## Main Result

Every finite simple graph $G$ (with no $K_4$-free or bounded-maximum-degree restriction) satisfying
$$\mathrm{mad}(G) < \frac{249}{35} = 7 + \frac{4}{35} \approx 7.1142857$$
satisfies Tuza's Conjecture $\tau(G) \le 2\nu(G)$. This breaks Puleo's (2015) eleven-year-old $\mathrm{mad}(G) < 7$ barrier for unrestricted graphs and recovers $\Delta(G) \le 7$ as a one-line corollary.

## Verification Stack

1. **Lean 4.36.0 (`lean/`, Init-only, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`):**
   - `TuzaGeneral/Basic.lean`: constructive $\nu, \tau$, packing-transversal reduction, star & 2-vertex reduction.
   - `TuzaGeneral/ClusterTheory.lean`: arbitrary-core cluster reducibility (Theorem 2.1), Full-Link Clearing Lemma (Corollary 2.3), forced-$V_{\ge 8}$ arithmetic bound.
   - `TuzaGeneral/HallExpansion.lean`: standalone Halmos–Vaughan Hall Marriage Theorem & Strict Hall independent-set cap (Lemma 2.4).
   - `TuzaGeneral/Discharging.lean`: choice-free (`[propext, Quot.sound]`) exact integer-scaled discharging at `498 / 70 = 249 / 35` across all $d \ge 5$, global double-counting contradiction, and $\Delta(G) \le 7$ corollary.
   - `TuzaGeneral/SmallCerts.lean`, `Certs1vD7.lean`, `CertsPairs67.lean`, `CertsPairs57.lean`, `CertsPair58.lean`, `CertsD8Cap.lean`: **584** kernel-decided (`by decide`, at most `[propext]`) cluster reduction certificates covering 100% of $d \le 7$ non-star 1v reductions (`46`), `(5,5)/(5,6)/(6,6)/(6,7)/(5,7)/(7,5,7)` (`322`), `(5,8)` codegree-4 (`145`), and `d = 8 (n_5 = 3)` (`71`).
   - `TuzaGeneral/AuditAxioms.lean`: `#print axioms` audit confirming zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`.

2. **Pure-Stdlib Zero-Float Positive-Witness Verifier (`src/verify_zero_float.py`, `C01`–`C08`):**
   - Zero third-party imports (no `networkx`, `scipy`, `numpy`, `pysat`, `z3`), AST-audited zero-float (`C01`).
   - Independently verifies by brute force all **1,121** star witnesses and all **4,540** cluster reduction witnesses (including all `2,608` `(7,7)` codegree-$k \ge 4$ witnesses and all `1,348` `d = 9` heavy-cap cores), exact `fractions.Fraction` discharging, and adversarial witness corruption rejection in `< 5 s`.
   - `pytest -v tests/test_tuza_general.py` (`12/12` passing).

## Quick Reproduction

```bash
python3 src/verify_zero_float.py
pytest -v tests/test_tuza_general.py
cd lean && lake build && lake env lean TuzaGeneral/AuditAxioms.lean
```
