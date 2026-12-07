# Formalization of *Extensions of measure* (Łoś–Marczewski, 1949)

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

This repository contains a standalone Lean 4 formalization of J. Łoś and Edward Marczewski, *"Extensions of measure"* (*Fundamenta Mathematicae* **36** (1949), 267–276), proving all definitions, lemmas, propositions, examples, counterexamples, and main theorems (Theorems 1–5 and §9 summary tables) without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Extensions of measure*
- **Author(s)**: J. Łoś, Edward Marczewski
- **Publication**: *Fundamenta Mathematicae* 36 (1949), 267–276
- **Copyright**: Copyright © J. Łoś, Edward Marczewski (retained under CC BY 4.0).
- **Source**: <https://doi.org/10.4064/fm-36-1-267-276> (`los-marczewski-extensions-measure-1949`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Lean 4 Formalization License**: Apache-2.0
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.los_marczewski_extensions_measure_1949` under `Papers/los_marczewski_extensions_measure_1949/`:

- `Defs.lean` (§§0–5): Measures (`BooleanMeasure`), extensions (`IsExtension`), `IsTwoValued`, `IsFinite`, `σ`-fields (`SigmaSubalgebra`), `σ`-measures (`IsSigmaMeasure`), one-element field extensions `[M, Z]` (`BooleanSubalgebra.adjoin`), interior/exterior measures (`innerMeasure`, `outerMeasure`), §3 bounds, §4 Lemma (`innerAdjoinMeasure`, `outerAdjoinMeasure`), canonical extensions (`lowerCanonicalExtension`, `upperCanonicalExtension`, `canonicalMixture`), Theorem 1, §4 (i)–(iii) (Sikorski value-closure extension, two-valued extension, prime ideal theorem), Theorem 2 (`μ_e(Z) < +∞`), and Theorem 3 (`μ_e(Z) = +∞`).
- `Unicity.lean` (§§6–7): Symmetric-set construction (`SymCarrier`, `absProj`, `symImage`, `posSubset`, `liftPosSubset`, `symSubalgebra`), §6 (i)–(iv), proposition `(*)` (`proposition_star_of_theorem3`, `proposition_star`), Ulam–Tarski theorem `(**)` (`ulam_tarski_theorem`), Examples A and B (§7 (i)), Jarník's unicity theorem for `μ̲` (§7 (ii)), unicity for `μ̄` (§7 (iii)), and sharpness counterexamples (§7 (iv)–(v)).
- `Main.lean` (§§8–9 & Witnesses): `σ`-field extension `sigmaAdjoin` (§8 (i)), countable additivity of canonical extensions (Theorem 4), direct proof of the Szpilrajn–Marczewski (1934) Borel meagre-measure lemma (`szpilrajn_marczewski_borel_Ioc`), Theorem 5 (`theorem5`), unified general extension theorem (`general_extension_theorem`), §9 table summaries (`section9_extensions_summary`, `section9_sigma_extensions_summary`, `main_theorem`), and unconditional non-vacuity/non-collapse witnesses (`nonvacuous_canonical_finite_witness`, `nonvacuous_infinite_outer_witness`, `nonvacuous_sigmaMeasure_witness`).

## Main Results

| Source Section / Result | Source Span | Lean Declaration (`Papers.los_marczewski_extensions_measure_1949.*`) |
| :--- | :--- | :--- |
| §0 Measures, extensions, two-valued, `σ`-measures | `main.tex:35–48` | `BooleanMeasure`, `IsExtension`, `IsTwoValued`, `IsFinite`, `SigmaSubalgebra`, `IsSigmaMeasure` |
| §1 (i) `[M, Z'] = [M, Z]` | `main.tex:57` | `adjoin_compl` |
| §1 (ii) Minimality of `[M, Z]` | `main.tex:59` | `adjoin_minimal` |
| §1 (iii) Disjoint representation in `[M, Z]` | `main.tex:61–65` | `exists_disjoint_adjoin_repr` |
| §2 Interior and exterior measures `μ_i`, `μ_e` | `main.tex:67–71` | `innerMeasure`, `outerMeasure` |
| §2 (i) `μ_i(A) + μ_e(B) = μ(A + B)` | `main.tex:75–78` | `innerMeasure_add_outerMeasure` |
| §2 (ii) Additivity under disjoint `M`-bounds | `main.tex:80–83` | `innerMeasure_sup_of_disjoint_bound`, `outerMeasure_sup_of_disjoint_bound` |
| §3 (i) `(*)` Extension bounds `μ_i(N) ≤ ν(N) ≤ μ_e(N)` | `main.tex:87–90` | `innerMeasure_le_extension_le_outerMeasure` |
| §4 Lemma: `μ_i(E · Z)` and `μ_e(E · Z)` are measures | `main.tex:103–129` | `innerAdjoinMeasure`, `outerAdjoinMeasure` |
| §4 Theorem 1 (`μ̲`, `μ̄`, `(1')`, `(2')`) | `main.tex:132–146` | `lowerCanonicalExtension`, `upperCanonicalExtension`, `theorem1` |
| §4 (i) Extension preserving closure of value set | `main.tex:155` | `exists_extension_closure_range_eq` |
| §4 (ii) Two-valued finite extension | `main.tex:159` | `exists_twoValued_finite_extension` |
| §4 (iii) Prime ideal extension | `main.tex:163` | `exists_prime_ideal_ge` |
| §4 Theorem 2 (`μ_e(Z) < +∞`) | `main.tex:168–184` | `theorem2_convex_equiv`, `canonicalMixture`, `theorem2` |
| §5 Theorem 3 (`μ_e(Z) = +∞`) | `main.tex:190–233` | `theorem3` |
| §6 (i)–(iii) Symmetric sets `I^*`, `E^*`, `M^*` | `main.tex:242–250` | `SymCarrier`, `symSubalgebra`, `liftPosSubset_mem_adjoin`, `symSubalgebra_sandwich` |
| §6 (iv) & `(*)` Effective implication from Thm 3 | `main.tex:254–264` | `proposition_star_of_theorem3`, `proposition_star` |
| §6 `(**)` Ulam–Tarski measure on `P(ℤ_{>0})` | `main.tex:268` | `ulam_tarski_theorem` |
| §7 (i) Examples A and B (non-unicity) | `main.tex:280–294` | `nonunique_canonical_example_A`, `nonunique_canonical_example_B` |
| §7 (ii) Unicity of `μ̲` when `μ_i(Z) < +∞` (Jarník) | `main.tex:298–347` | `unique_lowerCanonicalExtension` |
| §7 (iii) Unicity of `μ̄` when `μ_e(Z) < +∞` | `main.tex:351–355` | `unique_upperCanonicalExtension` |
| §7 (iv) Sharpness of `μ_i(Z) < +∞` (Jarník) | `main.tex:359–367` | `nonunique_lower_when_inner_top` |
| §7 (v) Sharpness of `μ_e(Z) < +∞` | `main.tex:371–375` | `nonunique_upper_when_outer_top` |
| §8 (i) `[M, Z]` is a `σ`-field | `main.tex:380` | `sigmaAdjoin`, `sigmaAdjoin_minimal` |
| §8 Theorem 4 (Canonical `σ`-extensions) | `main.tex:385` | `innerAdjoinMeasure_isSigmaMeasure`, `outerAdjoinMeasure_isSigmaMeasure`, `theorem4` |
| Szpilrajn–Marczewski (1934) lemma | `main.tex:407` | `szpilrajn_marczewski_borel_Ioc` (private in `Main.lean`) |
| §8 Theorem 5 (Counterexample for `σ`-extensions) | `main.tex:393–408` | `theorem5` |
| §§3–5 General extension & §9 Summary tables | `main.tex:98,410–458` | `general_extension_theorem`, `section9_extensions_summary`, `section9_sigma_extensions_summary`, `main_theorem` |
| Unconditional non-vacuity witnesses | — | `nonvacuous_canonical_finite_witness`, `nonvacuous_infinite_outer_witness`, `nonvacuous_sigmaMeasure_witness` |

## Formalization Notes

1. **Print/OCR omission in §1 (i) (`main.tex:57`)**: The staged TeX transcription reads `[M Z] = [M, Z]` due to a missing prime symbol on the left-hand side; the intended identity `[M, Z'] = [M, Z]` is formalized and proved in `Defs.lean` as `adjoin_compl`.
2. **Direct proof of Szpilrajn–Marczewski (1934) (`main.tex:407`)**: In the proof of §8 Theorem 5, the paper cites E. Szpilrajn-Marczewski (*Fund. Math.* 22 (1934), p. 305, Corollaire) to conclude that a Borel `σ`-measure on `(0, 1]` vanishing on all meagre Borel subsets satisfies `ν(Z) = 0` or `ν(Z) = +∞`. Rather than postulating an external axiom, we include a complete self-contained proof (`szpilrajn_marczewski_borel_Ioc`) and deduce `¬ IsMeagre (Set.univ : Set (Set.Ioc 0 1))` from `PaperLib.Topology.Baire.BanachCategory.not_isMeagre_Ioo_zero_one_real`. Every declaration in this package uses only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
3. **Non-vacuity witnesses**: `Main.lean` includes explicit witnesses on `Set (Fin 2)` demonstrating that all custom structures and predicates (`BooleanMeasure`, `IsExtension`, `IsTwoValued`, `IsFinite`, `SigmaSubalgebra`, `IsSigmaMeasure`) and hypotheses (`μ_i(Z) < μ_e(Z) < +∞`, `μ_e(Z) = +∞`) are jointly inhabited on nontrivial algebras with distinct canonical extensions and nonzero finite values.
