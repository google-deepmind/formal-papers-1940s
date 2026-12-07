# Formalization of *Remarks on measure and category* (Marczewski & Sikorski, 1949)

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Edward Marczewski and Roman Sikorski, *"Remarks on measure and category"*,
*Colloquium Mathematicum* 2 (1949), 13–19 (<https://doi.org/10.4064/cm-2-1-13-19>). All results,
counterexamples, and non-vacuity witnesses are formalized `sorry`-free under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Remarks on measure and category*
- **Author(s)**: Edward Marczewski, Roman Sikorski
- **Copyright**: Copyright © Edward Marczewski, Roman Sikorski (retained under CC BY 4.0).
- **Source**: `marczewski-sikorski-measure-category-1949` (<https://doi.org/10.4064/cm-2-1-13-19>)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source publication. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Main Results

| Source Result / Section (`main.tex`) | Lean Module | Lean Declaration(s) (`Papers.marczewski_sikorski_measure_category_1949.*`) |
| :--- | :--- | :--- |
| $F_\sigma$ sets & $G_\delta$/$F_\sigma$ duality (`main.tex:31`) | `Defs` | `IsFSigma`, `isGδ_compl_iff_isFSigma` |
| Decomposition `(*)` (`main.tex:26-30`) | `Defs` | `HasMeasureCategoryDecomposition` |
| Footnote 2: Disjoint $G_\delta / F_\sigma$ refinement (`main.tex:31`) | `Defs` | `exists_isFSigma_superset_isMeagre`, `hasMeasureCategoryDecomposition_iff_exists_disjoint_isGδ_isFSigma` |
| Footnote 3: Isolated positive-mass obstruction (`main.tex:36`) | `Defs` | `not_isMeagre_singleton_of_isOpen`, `not_hasMeasureCategoryDecomposition_of_exists_isolated_pos` |
| Property `($\delta$)` (`main.tex:66`) | `Defs` | `HasPropertyDelta` |
| Cardinals of measure zero (`main.tex:88`) | `Defs` | `CardinalHasMeasureZero` |
| Almost isomorphism of measures (`main.tex:137-148`) | `Defs` | `AreAlmostIsomorphic`, `AreAlmostIsomorphic.refl`, `.symm`, `.trans` |
| Section 1, Theorem `(i)` (`main.tex:48-50`) | `Defs` | `theorem_i` |
| Section 1, Theorem `(ii)` (`main.tex:52-55`) | `Defs` | `theorem_ii` |
| Hausdorff property `($\delta$)` & Theorem `(iii)` (`main.tex:59-66`) | `Defs` | `hasPropertyDelta_hausdorffMeasure`, `theorem_iii`, `hausdorffMeasure_singleton_of_pos`, `theorem_iii_real`, `theorem_iii_euclidean`, `theorem_iii_plane_linear`, `not_theorem_iii_zero` |
| Section 1, Theorem `(iv)` (`main.tex:68-81`) | `Defs` | `theorem_iv` |
| Section 1, Theorem `(v)` (`main.tex:83-86`) | `Defs` | `theorem_v` |
| Weakly inaccessible cardinals (`main.tex:90`, Footnote 11) | `Defs` | `IsWeaklyInaccessible` |
| Ulam's theorem [11] (`main.tex:90`) | `Defs` | `ulam_cardinalHasMeasureZero_of_forall_le_not_isWeaklyInaccessible`, `ulam_cardinalHasMeasureZero_of_lt_isWeaklyInaccessible` |
| Countable atomic support (`main.tex:111`) | `Defs` | `sigmaFinite_countable_support_pos` |
| Marczewski–Sikorski (1947) decomposition [4] (`main.tex:96`) | `StoneMeasure` | `marczewski_sikorski_1947_decomposition` |
| Section 1, Theorem `(vi)` (`main.tex:94-107, 35`) | `StoneMeasure` | `theorem_vi`, `theorem_vi_below_weakly_inaccessible` |
| Non-$\sigma$-finite sharpness example on $\aleph_1$ (`main.tex:109`) | `StoneMeasure` | `counterexample_vi_not_sigmaFinite` |
| Atomic-support extension (`main.tex:111`) | `StoneMeasure` | `theorem_vi_of_no_isolated_atomic_support`, `theorem_vi_of_no_isolated_points` |
| Section 2, Theorem `(vii)` (`main.tex:115-125`) | `StoneMeasure` | `theorem_vii_mappings` |
| Continuity outside meagre / Baire property (`main.tex:127`) | `StoneMeasure` | `theorem_vii_mappings_continuousOn_compl_meagre`, `theorem_vii_mappings_secondCountable_continuousOn_compl_meagre`, `exists_isMeagre_continuousOn_of_baireMeasurable`, `theorem_vii_mappings_baireMeasurable` |
| Section 2, Theorem `(viii)` (`main.tex:133-135`) | `StoneMeasure` | `theorem_viii` |
| Non-$\sigma$-finite pushforward sharpness (`main.tex:135`) | `StoneMeasure` | `counterexample_viii_pushforward_not_sigmaFinite` |
| Stone representation space & clopen basis (`main.tex:155-156`) | `Defs` | `StoneSpace`, `StoneSpace.exists_isClopen_separating`, `StoneSpace.nonempty_clopen_of_ne_bot`, `StoneSpace.isOpen_iff_exists_clopen` |
| `Baire / Meagre` quotient & Section 3 Theorem `(vii)` (`main.tex:44, 155-167`) | `StoneMeasure` | `closure_isOpen_eq_clopen`, `exists_unique_clopen_residualEq`, `stone_borel_measure_exists`, `stone_borel_measure_exists_of_sigmaFinite`, `stone_borel_measure_exists_of_isFiniteMeasure`, `stone_borel_measure_finite_witness` |
| Non-localizable sharpness counterexample (`main.tex:155, 162`) | `StoneMeasure` | `counterexample_section3_non_localizable` |
| Joint-hypothesis non-vacuity witnesses | `StoneMeasure` | `witness_aleph1_hasMeasureZero`, `witness_metric_separable_decomp`, `witness_nonseparable_theorem_vi`, `witness_mappings_vii_and_viii`, `witness_section3_stone_measure` |

## Formalization Notes

1. **Positive dimension $\alpha > 0$ in Theorem `(iii)` (`main.tex:59-63`)**: Property `($\delta$)` holds for every $\alpha$-dimensional Hausdorff measure with $0 \le \alpha$ (`hasPropertyDelta_hausdorffMeasure`), whereas decomposition `(*)` requires $\alpha > 0$ (`theorem_iii`, and `0 < n` in `theorem_iii_euclidean`), so singletons have measure zero (`hausdorffMeasure_singleton_of_pos`). At $\alpha = 0$, $\mathcal{H}^0$ is counting measure on $\mathbb{R}$ ($\mathcal{H}^0(\{x\}) = 1$), and `not_theorem_iii_zero` shows decomposition `(*)` fails.
2. **Atomic-support reduction in Footnote 3 (`main.tex:36, 111`)**: Writing $X_0 = \{x \in \mathscr{X} \mid \mu(\{x\}) > 0\}$, Footnote 3 notes that when $X_0$ contains no isolated point (identified in `main.tex:36` with $X_0$ being of the first category), the problem reduces to $\mu(\cdot \setminus X_0)$ on $\mathscr{X} \setminus X_0$. For $\sigma$-finite Borel measures in metric spaces (`sigmaFinite_countable_support_pos`), $X_0$ is countable, so having no isolated point of $\mathscr{X}$ inside $X_0$ genuinely implies $X_0$ is meagre (`theorem_vi_of_no_isolated_atomic_support`, `theorem_vi_of_no_isolated_points`).
3. **Subspace separability in Section 2 `(vii)` outside a meagre set (`main.tex:127`)**: Relaxing continuity on all of $\mathscr{X}_0$ to continuity on $\mathscr{X}_0 \setminus K$ for a meagre set $K$ preserves the proof of `(vii)` whenever the comeagre subspace $\mathscr{X}_0 \setminus K$ is separable (`theorem_vii_mappings_continuousOn_compl_meagre`). Separability of subspaces of arbitrary topological spaces is not hereditary in general, so this hypothesis is explicit and is discharged automatically whenever $\mathscr{X}_0$ is second-countable (`theorem_vii_mappings_secondCountable_continuousOn_compl_meagre`, and `theorem_vii_mappings_baireMeasurable` via Kuratowski's continuity theorem `exists_isMeagre_continuousOn_of_baireMeasurable`).
4. **Pushforward intermediate step in Section 2 `(viii)` (`main.tex:133-135`)**: The theorem statement `(viii)` holds in full generality (`theorem_viii`), whereas the proof sketch at `main.tex:135` asserts that $\mu(X) = \nu(f^{-1}(X))$ is $\sigma$-finite. When $f$ is many-to-one, $\nu \circ f^{-1}$ need not be $\sigma$-finite even for Lebesgue-like products: `counterexample_viii_pushforward_not_sigmaFinite` exhibits $\nu = \mathrm{count} \times \mathrm{volume}$ on $\mathbb{N} \times \mathbb{R}$ and $f = \mathrm{Prod.snd} : \mathbb{N} \times \mathbb{R} \to \mathbb{R}$, where every positive-measure Borel set has infinite pushforward measure. The formalization proves `theorem_viii` cleanly by first passing from $\sigma$-finite $\nu$ to an equivalent finite measure $\nu_1$ (`exists_finiteMeasure_equiv_null`), so that $\nu_1 \circ f^{-1}$ is finite and hence $\sigma$-finite.
5. **Localizability and Wecken completeness in Section 3 `(vii)` (`main.tex:155-167`)**: The third section's theorem is numbered `(vii)` in the original article (following `(viii)`). At `main.tex:162`, the proof cites Wecken [12] for the completeness of the measure algebra quotient $\boldsymbol{F}/\boldsymbol{N}$, which holds iff the underlying measure $\nu$ is localizable (`MeasureTheory.IsLocalizable ν`; satisfied automatically by all finite and $\sigma$-finite measures). The formalization proves the full construction and cardinality/atomless conclusions under `[IsLocalizable ν]` (`stone_borel_measure_exists` and specializations `stone_borel_measure_exists_of_sigmaFinite`, `stone_borel_measure_exists_of_isFiniteMeasure`, plus the `[0, 1]` Lebesgue witness `stone_borel_measure_finite_witness`), and proves in `counterexample_section3_non_localizable` that the conclusion of Section 3 `(vii)` fails for the non-localizable semifinite counting measure on $(\mathbb{R}, \Sigma_{\mathrm{cc}})$.
