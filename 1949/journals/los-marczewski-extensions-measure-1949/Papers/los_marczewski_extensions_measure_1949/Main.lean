module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Łoś, Edward Marczewski, "Extensions of
   measure", los-marczewski-extensions-measure-1949 (https://doi.org/10.4064/fm-36-1-267-276).
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.los_marczewski_extensions_measure_1949.Defs
public import Papers.los_marczewski_extensions_measure_1949.Unicity

import Mathlib.Data.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import PaperLib.Topology.Baire.BanachCategory

/-!
# $\sigma$-Extensions, §9 Summary, and Witnesses (Łoś–Marczewski 1949, §§8–9)

This module serves as the top-level public entry point for the Lean 4 formalization of
J. Łoś and E. Marczewski, *"Extensions of measure"* (Fund. Math. 36, 1949, pp. 267–276),
formalizing §§8–9 and unconditional non-vacuity witnesses:

- **§8 (i)** (`sigmaAdjoin`, `sigmaAdjoin_minimal`) and **§8 Theorem 4** (`theorem4`).
- **Szpilrajn–Marczewski (1934) lemma** (`szpilrajn_marczewski_borel_Ioc`) and **§8 Theorem 5**
  (`theorem5`).
- **§3 & §9 Summaries** (`general_extension_theorem`, `section9_extensions_summary`,
  `section9_sigma_extensions_summary`, `main_theorem`).
- **Unconditional non-vacuity witnesses** (`nonvacuous_canonical_finite_witness`,
  `nonvacuous_infinite_outer_witness`, `nonvacuous_sigmaMeasure_witness`).
-/

public section

namespace Papers.los_marczewski_extensions_measure_1949

open scoped ENNReal

/-! ### §8 (i) and Theorem 4. $\sigma$-Fields and $\sigma$-Extensions -/

section SigmaCanonical

variable {α : Type*} [SigmaBooleanAlgebra α]

/-- **§8 (i)** (`main.tex:380`): If `M` is a `σ`-field in a `σ`-Boolean algebra `α`, then
`[M, Z]` is a `σ`-field (`SigmaSubalgebra α`). -/
@[nolint defsWithUnderscore, expose]
def sigmaAdjoin (M : SigmaSubalgebra α) (Z : α) : SigmaSubalgebra α where
  toBooleanSubalgebra := M.toBooleanSubalgebra.adjoin Z
  csup_mem' s hs := by
    have hs' : ∀ n, s n ∈ M.toBooleanSubalgebra.adjoin Z := hs
    choose A hA B hB hrep using fun n ↦ BooleanSubalgebra.mem_adjoin_iff.mp (hs' n)
    change SigmaBooleanAlgebra.csup s ∈ M.toBooleanSubalgebra.adjoin Z
    rw [BooleanSubalgebra.mem_adjoin_iff]
    refine ⟨SigmaBooleanAlgebra.csup A, M.csup_mem hA,
      SigmaBooleanAlgebra.csup B, M.csup_mem hB, ?_⟩
    rw [SigmaBooleanAlgebra.csup_inf, SigmaBooleanAlgebra.csup_inf,
      ← SigmaBooleanAlgebra.csup_sup]
    exact SigmaBooleanAlgebra.csup_congr hrep

@[simp]
theorem sigmaAdjoin_toBooleanSubalgebra (M : SigmaSubalgebra α) (Z : α) :
    (sigmaAdjoin M Z).toBooleanSubalgebra = M.toBooleanSubalgebra.adjoin Z := rfl

/-- **§8 (i), minimality** (`main.tex:380`): `[M, Z]` is the smallest `σ`-field in `α` including
`M` and `Z`. -/
theorem sigmaAdjoin_minimal (M : SigmaSubalgebra α) (Z : α) :
    M.toBooleanSubalgebra ≤ (sigmaAdjoin M Z).toBooleanSubalgebra ∧
    Z ∈ sigmaAdjoin M Z ∧
    ∀ N : SigmaSubalgebra α, M.toBooleanSubalgebra ≤ N.toBooleanSubalgebra → Z ∈ N →
      (sigmaAdjoin M Z).toBooleanSubalgebra ≤ N.toBooleanSubalgebra :=
  let h := adjoin_minimal M.toBooleanSubalgebra Z
  ⟨h.1, h.2.1, fun N hM hZ ↦ h.2.2 N.toBooleanSubalgebra hM hZ⟩

/-- Countable version of §1 (iii) (`main.tex:382`): any sequence of pairwise disjoint elements
in `[M, Z]` admits pairwise disjoint `M`-coefficient sequences. -/
private theorem exists_pairwise_disjoint_adjoin_repr {M : SigmaSubalgebra α} {Z : α}
    (E : ℕ → (sigmaAdjoin M Z).toBooleanSubalgebra)
    (hdisj : Pairwise (Function.onFun Disjoint E)) :
    ∃ A B : ℕ → M.toBooleanSubalgebra,
      Pairwise (Function.onFun Disjoint A) ∧
      Pairwise (Function.onFun Disjoint B) ∧
      (∀ n, (E n : α) ⊓ Z = (A n : α) ⊓ Z) ∧
      (∀ n, (E n : α) ⊓ Zᶜ = (B n : α) ⊓ Zᶜ) := by
  choose A₀ hA₀ B₀ hB₀ hrep using fun n ↦ BooleanSubalgebra.mem_adjoin_iff.mp (E n).2
  let A : ℕ → M.toBooleanSubalgebra := fun n ↦
    ⟨A₀ n, hA₀ n⟩ \ (Finset.range n).sup (fun k ↦ (⟨A₀ k, hA₀ k⟩ : M.toBooleanSubalgebra))
  let B : ℕ → M.toBooleanSubalgebra := fun n ↦
    ⟨B₀ n, hB₀ n⟩ \ (Finset.range n).sup (fun k ↦ (⟨B₀ k, hB₀ k⟩ : M.toBooleanSubalgebra))
  have hdisj_seq : ∀ (f : ℕ → M.toBooleanSubalgebra),
      Pairwise (Function.onFun Disjoint fun n ↦ f n \ (Finset.range n).sup f) := by
    intro f i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · change Disjoint (f i \ (Finset.range i).sup f) (f j \ (Finset.range j).sup f)
      have hfi_le : f i ≤ (Finset.range j).sup f := Finset.le_sup (Finset.mem_range.mpr hlt)
      exact disjoint_sdiff_self_right.mono_left (sdiff_le.trans hfi_le)
    · exact absurd rfl hij
    · change Disjoint (f i \ (Finset.range i).sup f) (f j \ (Finset.range j).sup f)
      have hfj_le : f j ≤ (Finset.range i).sup f := Finset.le_sup (Finset.mem_range.mpr hgt)
      exact (disjoint_sdiff_self_right.mono_left (sdiff_le.trans hfj_le)).symm
  refine ⟨A, B, hdisj_seq _, hdisj_seq _, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hEZ : (E n : α) ⊓ Z = A₀ n ⊓ Z := by
      rw [hrep n, inf_sup_right, inf_assoc (B₀ n) Zᶜ Z, compl_inf_self, inf_bot_eq, sup_bot_eq,
        inf_assoc, inf_idem]
    rw [hEZ]
    apply le_antisymm _ (inf_le_inf_right Z sdiff_le)
    change A₀ n ⊓ Z ≤ (A₀ n \
      (((Finset.range n).sup (fun k ↦ (⟨A₀ k, hA₀ k⟩ : M.toBooleanSubalgebra)) :
        M.toBooleanSubalgebra) : α)) ⊓ Z
    rw [sdiff_eq, inf_right_comm, le_inf_iff]
    refine ⟨le_rfl, le_compl_iff_disjoint_right.mpr ?_⟩
    have hsup_coe : (((Finset.range n).sup (fun k ↦ (⟨A₀ k, hA₀ k⟩ :
        M.toBooleanSubalgebra)) : M.toBooleanSubalgebra) : α) ≤
        (Finset.range n).sup A₀ := by
      let f : ℕ → M.toBooleanSubalgebra := fun k ↦ ⟨A₀ k, hA₀ k⟩
      change (((Finset.range n).sup f : M.toBooleanSubalgebra) : α) ≤ (Finset.range n).sup A₀
      induction Finset.range n using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        rw [Finset.sup_insert, Finset.sup_insert]
        exact sup_le_sup le_rfl ih
    refine Disjoint.mono_right hsup_coe ?_
    rw [Finset.disjoint_sup_right]
    intro k hk
    have hkn : k ≠ n := (Finset.mem_range.mp hk).ne
    have hEk_En : Disjoint (E k : α) (E n : α) :=
      disjoint_iff.mpr (congrArg Subtype.val (hdisj hkn).eq_bot)
    have hAZ_disj : Disjoint (A₀ k ⊓ Z) (A₀ n ⊓ Z) := by
      have hk_ez : (E k : α) ⊓ Z = A₀ k ⊓ Z := by
        rw [hrep k, inf_sup_right, inf_assoc (B₀ k) Zᶜ Z, compl_inf_self, inf_bot_eq, sup_bot_eq,
          inf_assoc, inf_idem]
      rw [← hk_ez, ← hEZ]
      exact hEk_En.mono inf_le_left inf_le_left
    rw [disjoint_iff] at hAZ_disj ⊢
    calc (A₀ n ⊓ Z) ⊓ A₀ k = (A₀ k ⊓ Z) ⊓ (A₀ n ⊓ Z) := by
          rw [inf_comm (A₀ n ⊓ Z) (A₀ k), ← inf_idem Z]; ac_rfl
      _ = ⊥ := hAZ_disj
  · have hEZc : (E n : α) ⊓ Zᶜ = B₀ n ⊓ Zᶜ := by
      rw [hrep n, inf_sup_right, inf_assoc (A₀ n) Z Zᶜ, inf_compl_self, inf_bot_eq, bot_sup_eq,
        inf_assoc, inf_idem]
    rw [hEZc]
    apply le_antisymm _ (inf_le_inf_right Zᶜ sdiff_le)
    change B₀ n ⊓ Zᶜ ≤ (B₀ n \
      (((Finset.range n).sup (fun k ↦ (⟨B₀ k, hB₀ k⟩ : M.toBooleanSubalgebra)) :
        M.toBooleanSubalgebra) : α)) ⊓ Zᶜ
    rw [sdiff_eq, inf_right_comm, le_inf_iff]
    refine ⟨le_rfl, le_compl_iff_disjoint_right.mpr ?_⟩
    have hsup_coe : (((Finset.range n).sup (fun k ↦ (⟨B₀ k, hB₀ k⟩ :
        M.toBooleanSubalgebra)) : M.toBooleanSubalgebra) : α) ≤
        (Finset.range n).sup B₀ := by
      let f : ℕ → M.toBooleanSubalgebra := fun k ↦ ⟨B₀ k, hB₀ k⟩
      change (((Finset.range n).sup f : M.toBooleanSubalgebra) : α) ≤ (Finset.range n).sup B₀
      induction Finset.range n using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        rw [Finset.sup_insert, Finset.sup_insert]
        exact sup_le_sup le_rfl ih
    refine Disjoint.mono_right hsup_coe ?_
    rw [Finset.disjoint_sup_right]
    intro k hk
    have hkn : k ≠ n := (Finset.mem_range.mp hk).ne
    have hEk_En : Disjoint (E k : α) (E n : α) :=
      disjoint_iff.mpr (congrArg Subtype.val (hdisj hkn).eq_bot)
    have hBZ_disj : Disjoint (B₀ k ⊓ Zᶜ) (B₀ n ⊓ Zᶜ) := by
      have hk_ezc : (E k : α) ⊓ Zᶜ = B₀ k ⊓ Zᶜ := by
        rw [hrep k, inf_sup_right, inf_assoc (A₀ k) Z Zᶜ, inf_compl_self, inf_bot_eq, bot_sup_eq,
          inf_assoc, inf_idem]
      rw [← hk_ezc, ← hEZc]
      exact hEk_En.mono inf_le_left inf_le_left
    rw [disjoint_iff] at hBZ_disj ⊢
    calc (B₀ n ⊓ Zᶜ) ⊓ B₀ k = (B₀ k ⊓ Zᶜ) ⊓ (B₀ n ⊓ Zᶜ) := by
          rw [inf_comm (B₀ n ⊓ Zᶜ) (B₀ k), ← inf_idem Zᶜ]; ac_rfl
      _ = ⊥ := hBZ_disj

/-- Helper: `csup` on `M.toBooleanSubalgebra` agrees with `csup` in `α`. -/
private def csupSub {M : SigmaSubalgebra α} (s : ℕ → M.toBooleanSubalgebra) :
    M.toBooleanSubalgebra :=
  ⟨SigmaBooleanAlgebra.csup (fun n ↦ (s n : α)), M.csup_mem (fun n ↦ (s n).2)⟩

private theorem innerMeasure_finset_sup_of_disjoint_bound {M : BooleanSubalgebra α}
    (μ : BooleanMeasure M) (s : Finset ℕ) (A : ℕ → α) (m₀ : ℕ → M)
    (hA : ∀ n, A n ≤ (m₀ n : α)) (hdisj : Pairwise (Function.onFun Disjoint m₀)) :
    innerMeasure μ (s.sup A) = ∑ n ∈ s, innerMeasure μ (A n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
    have hle_s : s.sup A ≤ ((s.sup m₀ : M) : α) := by
      refine Finset.sup_le fun k hk ↦ (hA k).trans ?_
      exact (Finset.le_sup hk : m₀ k ≤ s.sup m₀)
    have hdj : Disjoint (m₀ n) (s.sup m₀) :=
      Finset.disjoint_sup_right.mpr fun k hk ↦ hdisj (fun hkn ↦ hn (hkn ▸ hk))
    rw [Finset.sup_insert, Finset.sum_insert hn,
      innerMeasure_sup_of_disjoint_bound μ (hA n) hle_s hdj, ih]

/-- Countable §2 (ii), interior part (`main.tex:382`). -/
private theorem innerMeasure_csup_of_disjoint_bound {M : SigmaSubalgebra α}
    {μ : BooleanMeasure M.toBooleanSubalgebra} (hσ : IsSigmaMeasure μ)
    (A : ℕ → α) (m₀ : ℕ → M.toBooleanSubalgebra)
    (hA : ∀ n, A n ≤ (m₀ n : α)) (hdisj : Pairwise (Function.onFun Disjoint m₀)) :
    innerMeasure μ (SigmaBooleanAlgebra.csup A) = ∑' n, innerMeasure μ (A n) := by
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    have hk_le : (k.1 : α) ≤ SigmaBooleanAlgebra.csup (fun n ↦ (m₀ n : α)) :=
      k.2.trans (SigmaBooleanAlgebra.csup_mono hA)
    have hk_eq : (k.1 : α) =
        SigmaBooleanAlgebra.csup (fun n ↦ ((k.1 ⊓ m₀ n : M.toBooleanSubalgebra) : α)) := by
      have hcoe : (fun n ↦ ((k.1 ⊓ m₀ n : M.toBooleanSubalgebra) : α)) =
          fun n ↦ (k.1 : α) ⊓ (m₀ n : α) := funext fun _ ↦ rfl
      rw [hcoe, ← SigmaBooleanAlgebra.inf_csup, inf_eq_left.mpr hk_le]
    have hk_sub : k.1 = csupSub (fun n ↦ k.1 ⊓ m₀ n) := Subtype.ext hk_eq
    have hk_disj : Pairwise (Function.onFun Disjoint fun n ↦ k.1 ⊓ m₀ n) :=
      fun i j hij ↦ (hdisj hij).mono inf_le_right inf_le_right
    have hk_bound : ∀ n, ((k.1 ⊓ m₀ n : M.toBooleanSubalgebra) : α) ≤ A n := by
      intro n
      calc ((k.1 ⊓ m₀ n : M.toBooleanSubalgebra) : α) = (k.1 : α) ⊓ (m₀ n : α) := rfl
        _ ≤ SigmaBooleanAlgebra.csup A ⊓ (m₀ n : α) := inf_le_inf_right _ k.2
        _ = SigmaBooleanAlgebra.csup (fun j ↦ A j ⊓ (m₀ n : α)) := SigmaBooleanAlgebra.csup_inf _ _
        _ ≤ A n := SigmaBooleanAlgebra.csup_le fun j ↦ by
          by_cases hjn : j = n
          · subst hjn; exact inf_le_left
          · have hbot : (m₀ j : α) ⊓ (m₀ n : α) = ⊥ :=
              congrArg Subtype.val (hdisj hjn).eq_bot
            exact (inf_le_inf_right _ (hA j)).trans (hbot.le.trans bot_le) |>.trans bot_le
    have hμ_csup := hσ (fun n ↦ k.1 ⊓ m₀ n) hk_disj
    change μ (csupSub fun n ↦ k.1 ⊓ m₀ n) = ∑' n, μ (k.1 ⊓ m₀ n) at hμ_csup
    rw [← hk_sub] at hμ_csup
    rw [hμ_csup]
    exact tsum_le_tsum fun n ↦ apply_le_innerMeasure μ (hk_bound n)
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← innerMeasure_finset_sup_of_disjoint_bound μ s A m₀ hA hdisj]
    exact innerMeasure_mono μ (Finset.sup_le fun n _ ↦ SigmaBooleanAlgebra.le_csup A n)

/-- Countable §2 (ii), exterior part (`main.tex:382`). -/
private theorem outerMeasure_csup_of_disjoint_bound {M : SigmaSubalgebra α}
    {μ : BooleanMeasure M.toBooleanSubalgebra} (hσ : IsSigmaMeasure μ)
    (A : ℕ → α) (m₀ : ℕ → M.toBooleanSubalgebra)
    (hA : ∀ n, A n ≤ (m₀ n : α)) (hdisj : Pairwise (Function.onFun Disjoint m₀)) :
    outerMeasure μ (SigmaBooleanAlgebra.csup A) = ∑' n, outerMeasure μ (A n) := by
  apply le_antisymm
  · by_cases htop : ∑' n, outerMeasure μ (A n) = ⊤
    · rw [htop]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hterm : ∀ n : ℕ, ∃ k : M.toBooleanSubalgebra,
          A n ≤ (k : α) ∧ μ k ≤ outerMeasure μ (A n) + (ε : ℝ≥0∞) / 2 ^ (n + 1) := by
        intro n
        have hlt : outerMeasure μ (A n) < outerMeasure μ (A n) + (ε : ℝ≥0∞) / 2 ^ (n + 1) := by
          have hne : outerMeasure μ (A n) ≠ ⊤ :=
            ne_top_of_le_ne_top htop (le_tsum (fun k ↦ outerMeasure μ (A k)) n)
          have hpos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 ^ (n + 1) :=
            ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') (by simp)
          exact ENNReal.lt_add_right hne hpos.ne'
        rcases iInf_lt_iff.mp hlt with ⟨k, hk⟩
        exact ⟨k.1, k.2, hk.le⟩
      choose k hk_ge hk_le using hterm
      let k' : ℕ → M.toBooleanSubalgebra := fun n ↦ k n ⊓ m₀ n
      have hk'_ge : ∀ n, A n ≤ (k' n : α) := fun n ↦ le_inf (hk_ge n) (hA n)
      have hk'_disj : Pairwise (Function.onFun Disjoint k') :=
        fun i j hij ↦ (hdisj hij).mono inf_le_right inf_le_right
      have hcsup_le : SigmaBooleanAlgebra.csup A ≤ (csupSub k' : α) :=
        SigmaBooleanAlgebra.csup_mono hk'_ge
      calc outerMeasure μ (SigmaBooleanAlgebra.csup A)
          ≤ μ (csupSub k') := outerMeasure_le_apply μ hcsup_le
        _ = ∑' n, μ (k' n) := hσ k' hk'_disj
        _ ≤ ∑' n, (outerMeasure μ (A n) + (ε : ℝ≥0∞) / 2 ^ (n + 1)) :=
          tsum_le_tsum fun n ↦ (μ.mono inf_le_left).trans (hk_le n)
        _ = (∑' n, outerMeasure μ (A n)) + ∑' n : ℕ, (ε : ℝ≥0∞) / 2 ^ (n + 1) :=
          tsum_add
        _ = (∑' n, outerMeasure μ (A n)) + ε := by
          congr 1
          simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_left]
          have hgeom : (∑' n : ℕ, ((2 : ℝ≥0∞) ^ (n + 1))⁻¹) = 1 := by
            have h := ENNReal.tsum_geometric_add_one (2⁻¹ : ℝ≥0∞)
            simp only [ENNReal.inv_pow] at h ⊢
            rw [h]
            norm_num
            exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
          rw [hgeom, mul_one]
  · refine le_iInf fun k ↦ ?_
    let k' : ℕ → M.toBooleanSubalgebra := fun n ↦ k.1 ⊓ m₀ n
    have hk'_disj : Pairwise (Function.onFun Disjoint k') :=
      fun i j hij ↦ (hdisj hij).mono inf_le_right inf_le_right
    have hk'_ge : ∀ n, A n ≤ (k' n : α) :=
      fun n ↦ le_inf ((SigmaBooleanAlgebra.le_csup A n).trans k.2) (hA n)
    have hcsup_le : csupSub k' ≤ k.1 :=
      SigmaBooleanAlgebra.csup_le fun n ↦ inf_le_left
    calc ∑' n, outerMeasure μ (A n)
        ≤ ∑' n, μ (k' n) := tsum_le_tsum fun n ↦ outerMeasure_le_apply μ (hk'_ge n)
      _ = μ (csupSub k') := (hσ k' hk'_disj).symm
      _ ≤ μ k.1 := μ.mono hcsup_le

/-- `innerAdjoinMeasure μ Z` is a `σ`-measure when `μ` is a `σ`-measure. -/
theorem innerAdjoinMeasure_isSigmaMeasure {M : SigmaSubalgebra α}
    {μ : BooleanMeasure M.toBooleanSubalgebra} (hσ : IsSigmaMeasure μ) (Z : α) :
    IsSigmaMeasure (M := sigmaAdjoin M Z) (innerAdjoinMeasure μ Z) := by
  intro E hdisj
  rcases exists_pairwise_disjoint_adjoin_repr E hdisj with ⟨A, _, hAdisj, _, hEZ, _⟩
  have hcsupZ : (SigmaBooleanAlgebra.csup (fun n ↦ (E n : α))) ⊓ Z =
      SigmaBooleanAlgebra.csup (fun n ↦ (A n : α) ⊓ Z) := by
    rw [SigmaBooleanAlgebra.csup_inf]
    exact SigmaBooleanAlgebra.csup_congr hEZ
  change innerMeasure μ ((SigmaBooleanAlgebra.csup (fun n ↦ (E n : α))) ⊓ Z) =
    ∑' n, innerMeasure μ ((E n : α) ⊓ Z)
  rw [hcsupZ]
  simp_rw [hEZ]
  exact innerMeasure_csup_of_disjoint_bound hσ (fun n ↦ (A n : α) ⊓ Z) A
    (fun _ ↦ inf_le_left) hAdisj

/-- `outerAdjoinMeasure μ Z` is a `σ`-measure when `μ` is a `σ`-measure. -/
theorem outerAdjoinMeasure_isSigmaMeasure {M : SigmaSubalgebra α}
    {μ : BooleanMeasure M.toBooleanSubalgebra} (hσ : IsSigmaMeasure μ) (Z : α) :
    IsSigmaMeasure (M := sigmaAdjoin M Z) (outerAdjoinMeasure μ Z) := by
  intro E hdisj
  rcases exists_pairwise_disjoint_adjoin_repr E hdisj with ⟨A, _, hAdisj, _, hEZ, _⟩
  have hcsupZ : (SigmaBooleanAlgebra.csup (fun n ↦ (E n : α))) ⊓ Z =
      SigmaBooleanAlgebra.csup (fun n ↦ (A n : α) ⊓ Z) := by
    rw [SigmaBooleanAlgebra.csup_inf]
    exact SigmaBooleanAlgebra.csup_congr hEZ
  change outerMeasure μ ((SigmaBooleanAlgebra.csup (fun n ↦ (E n : α))) ⊓ Z) =
    ∑' n, outerMeasure μ ((E n : α) ⊓ Z)
  rw [hcsupZ]
  simp_rw [hEZ]
  exact outerMeasure_csup_of_disjoint_bound hσ (fun n ↦ (A n : α) ⊓ Z) A
    (fun _ ↦ inf_le_left) hAdisj

private theorem isSigmaMeasure_add {M : SigmaSubalgebra α}
    {μ₁ μ₂ : BooleanMeasure M.toBooleanSubalgebra}
    (h₁ : IsSigmaMeasure μ₁) (h₂ : IsSigmaMeasure μ₂) :
    IsSigmaMeasure (μ₁ + μ₂) := by
  intro s hs
  simp only [BooleanMeasure.add_apply]
  rw [h₁ s hs, h₂ s hs, tsum_add]

private theorem isSigmaMeasure_smul {M : SigmaSubalgebra α} (c : ℝ≥0∞)
    {μ : BooleanMeasure M.toBooleanSubalgebra} (h : IsSigmaMeasure μ) :
    IsSigmaMeasure (c • μ) := by
  intro s hs
  simp only [BooleanMeasure.smul_apply]
  rw [h s hs, ENNReal.tsum_mul_left]

/-- **§8 Theorem 4** (`main.tex:385`): If `μ` is a `σ`-measure in a `σ`-field `M` in `α`, then
the canonical extensions `μ̲`, `μ̄`, and `(1 - ϑ) μ̲ + ϑ μ̄` are `σ`-extensions. -/
theorem theorem4 {M : SigmaSubalgebra α} {μ : BooleanMeasure M.toBooleanSubalgebra}
    (hσ : IsSigmaMeasure μ) (Z : α) :
    IsSigmaMeasure (M := sigmaAdjoin M Z) (lowerCanonicalExtension μ Z) ∧
    IsSigmaMeasure (M := sigmaAdjoin M Z) (upperCanonicalExtension μ Z) ∧
    (∀ ϑ : ℝ≥0∞, IsSigmaMeasure (M := sigmaAdjoin M Z) (canonicalMixture μ Z ϑ)) := by
  have hlow : IsSigmaMeasure (M := sigmaAdjoin M Z) (lowerCanonicalExtension μ Z) := by
    intro E hdisj
    have h1 := innerAdjoinMeasure_isSigmaMeasure hσ Z E hdisj
    have h2 : outerMeasure μ ((SigmaBooleanAlgebra.csup (fun n ↦ (E n : α))) ⊓ Zᶜ) =
        ∑' n, outerMeasure μ ((E n : α) ⊓ Zᶜ) := by
      have hdisj' : Pairwise (Function.onFun Disjoint
          (fun n ↦ (⟨(E n : α), by
            rw [sigmaAdjoin_toBooleanSubalgebra, adjoin_compl M.toBooleanSubalgebra Z]
            exact (E n).2⟩ :
            (sigmaAdjoin M Zᶜ).toBooleanSubalgebra))) := fun i j hij ↦ by
        rw [Function.onFun, disjoint_iff]
        exact Subtype.ext (congrArg (Subtype.val : (sigmaAdjoin M Z).toBooleanSubalgebra → α)
          (hdisj hij).eq_bot)
      exact outerAdjoinMeasure_isSigmaMeasure hσ Zᶜ _ hdisj'
    change innerMeasure μ ((SigmaBooleanAlgebra.csup (fun n ↦ (E n : α))) ⊓ Z) +
      outerMeasure μ ((SigmaBooleanAlgebra.csup (fun n ↦ (E n : α))) ⊓ Zᶜ) =
      ∑' n, (innerMeasure μ ((E n : α) ⊓ Z) + outerMeasure μ ((E n : α) ⊓ Zᶜ))
    rw [tsum_add]
    exact congrArg₂ (· + ·) h1 h2
  have hup : IsSigmaMeasure (M := sigmaAdjoin M Z) (upperCanonicalExtension μ Z) := by
    intro E hdisj
    have h1 := outerAdjoinMeasure_isSigmaMeasure hσ Z E hdisj
    have h2 : innerMeasure μ ((SigmaBooleanAlgebra.csup (fun n ↦ (E n : α))) ⊓ Zᶜ) =
        ∑' n, innerMeasure μ ((E n : α) ⊓ Zᶜ) := by
      have hdisj' : Pairwise (Function.onFun Disjoint
          (fun n ↦ (⟨(E n : α), by
            rw [sigmaAdjoin_toBooleanSubalgebra, adjoin_compl M.toBooleanSubalgebra Z]
            exact (E n).2⟩ :
            (sigmaAdjoin M Zᶜ).toBooleanSubalgebra))) := fun i j hij ↦ by
        rw [Function.onFun, disjoint_iff]
        exact Subtype.ext (congrArg (Subtype.val : (sigmaAdjoin M Z).toBooleanSubalgebra → α)
          (hdisj hij).eq_bot)
      exact innerAdjoinMeasure_isSigmaMeasure hσ Zᶜ _ hdisj'
    change outerMeasure μ ((SigmaBooleanAlgebra.csup (fun n ↦ (E n : α))) ⊓ Z) +
      innerMeasure μ ((SigmaBooleanAlgebra.csup (fun n ↦ (E n : α))) ⊓ Zᶜ) =
      ∑' n, (outerMeasure μ ((E n : α) ⊓ Z) + innerMeasure μ ((E n : α) ⊓ Zᶜ))
    rw [tsum_add]
    exact congrArg₂ (· + ·) h1 h2
  refine ⟨hlow, hup, fun ϑ ↦ isSigmaMeasure_add (isSigmaMeasure_smul _ hlow)
    (isSigmaMeasure_smul _ hup)⟩

end SigmaCanonical

/-! ### §8 Theorem 5. Counterexample for Non-Effective $\sigma$-Extensions -/

section Theorem5Counterexample

private def unitIoc : Set ℝ := Set.Ioc (0 : ℝ) 1

private theorem unitIoc_pos : ∀ x ∈ unitIoc, (0 : ℝ) < x := fun _ hx ↦ hx.1

private def borelSigmaUnitIoc : SigmaSubalgebra (Set unitIoc) where
  carrier := {s : Set unitIoc | @MeasurableSet unitIoc (borel unitIoc) s}
  supClosed' _ ha _ hb := MeasurableSet.union (m := borel unitIoc) ha hb
  infClosed' _ ha _ hb := MeasurableSet.inter (m := borel unitIoc) ha hb
  compl_mem' ha := MeasurableSet.compl (m := borel unitIoc) ha
  bot_mem' := @MeasurableSet.empty unitIoc (borel unitIoc)
  csup_mem' s hs := by
    change @MeasurableSet unitIoc (borel unitIoc) (⋃ n, s n)
    exact MeasurableSet.iUnion (m := borel unitIoc) hs

private theorem borelSigmaUnitIoc_mem_of_isOpen {s : Set unitIoc} (hs : IsOpen s) :
    s ∈ borelSigmaUnitIoc.toBooleanSubalgebra := by
  change @MeasurableSet unitIoc (borel unitIoc) s
  change @MeasurableSet unitIoc (MeasurableSpace.generateFrom {t | IsOpen t}) s
  exact MeasurableSpace.measurableSet_generateFrom hs

private theorem borelSigmaUnitIoc_mem_singleton (x : unitIoc) :
    ({x} : Set unitIoc) ∈ borelSigmaUnitIoc.toBooleanSubalgebra :=
  borelSigmaUnitIoc.toBooleanSubalgebra.compl_mem
    (borelSigmaUnitIoc_mem_of_isOpen isClosed_singleton.isOpen_compl)
  |> fun h ↦ by simpa only [compl_compl] using h

/-- Countable subadditivity of a `σ`-measure on a `SigmaSubalgebra (Set X)`. -/
private theorem isSigmaMeasure_iUnion_le {X : Type*} {M : SigmaSubalgebra (Set X)}
    {μ : BooleanMeasure M.toBooleanSubalgebra} (hσ : IsSigmaMeasure μ)
    (s : ℕ → M.toBooleanSubalgebra) :
    μ ⟨⋃ n, (s n : Set X), M.csup_mem (fun n ↦ (s n).2)⟩ ≤ ∑' n, μ (s n) := by
  classical
  let d : ℕ → M.toBooleanSubalgebra := fun n ↦ s n \ (Finset.range n).sup s
  have hdisj : Pairwise (Function.onFun Disjoint d) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · change Disjoint (s i \ (Finset.range i).sup s) (s j \ (Finset.range j).sup s)
      have hsi : s i ≤ (Finset.range j).sup s := Finset.le_sup (Finset.mem_range.mpr hlt)
      exact disjoint_sdiff_self_right.mono_left (sdiff_le.trans hsi)
    · exact absurd rfl hij
    · change Disjoint (s i \ (Finset.range i).sup s) (s j \ (Finset.range j).sup s)
      have hsj : s j ≤ (Finset.range i).sup s := Finset.le_sup (Finset.mem_range.mpr hgt)
      exact (disjoint_sdiff_self_right.mono_left (sdiff_le.trans hsj)).symm
  have hunion : (⋃ n, (s n : Set X)) = ⋃ n, (d n : Set X) := by
    apply subset_antisymm
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      let m := Nat.find (p := fun k ↦ x ∈ (s k : Set X)) ⟨n, hn⟩
      have hm : x ∈ (s m : Set X) := Nat.find_spec (p := fun k ↦ x ∈ (s k : Set X)) ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨m, hm, ?_⟩
      have hsup_eq : (((Finset.range m).sup s : M.toBooleanSubalgebra) : Set X) =
          ⋃ k ∈ Finset.range m, (s k : Set X) := by
        induction Finset.range m using Finset.induction_on with
        | empty => simp
        | @insert k t hk ih =>
          rw [Finset.sup_insert]
          change ((s k : Set X) ∪ (((t.sup s : M.toBooleanSubalgebra) : Set X))) =
            ⋃ k₁ ∈ insert k t, (s k₁ : Set X)
          rw [ih]
          ext y
          simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, exists_prop,
            exists_eq_or_imp]
      rw [hsup_eq, Set.mem_iUnion₂]
      push Not
      intro k hk
      exact Nat.find_min (p := fun j ↦ x ∈ (s j : Set X)) ⟨n, hn⟩ (Finset.mem_range.mp hk)
    · exact Set.iUnion_mono fun n ↦ sdiff_le
  have hEq : (⟨⋃ n, (s n : Set X), M.csup_mem (fun n ↦ (s n).2)⟩ : M.toBooleanSubalgebra) =
      ⟨SigmaBooleanAlgebra.csup (fun n ↦ (d n : Set X)), M.csup_mem (fun n ↦ (d n).2)⟩ :=
    Subtype.ext hunion
  rw [hEq, hσ d hdisj]
  exact tsum_le_tsum fun n ↦ μ.mono sdiff_le

/-- Continuity from below for a `σ`-measure on a `SigmaSubalgebra (Set X)`. -/
private theorem isSigmaMeasure_iUnion_of_monotone {X : Type*} {M : SigmaSubalgebra (Set X)}
    {μ : BooleanMeasure M.toBooleanSubalgebra} (hσ : IsSigmaMeasure μ)
    {c : ℕ → M.toBooleanSubalgebra} (hc : Monotone c) :
    μ ⟨⋃ n, (c n : Set X), M.csup_mem (fun n ↦ (c n).2)⟩ = ⨆ n, μ (c n) := by
  classical
  let d : ℕ → M.toBooleanSubalgebra := fun n ↦ match n with
    | 0 => c 0
    | k + 1 => c (k + 1) \ c k
  have hdisj : Pairwise (Function.onFun Disjoint d) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rcases j with _ | j
      · omega
      · have hij_le : i ≤ j := Nat.lt_succ_iff.mp hlt
        have hdi_le : d i ≤ c j := by
          rcases i with _ | i
          · exact hc hij_le
          · exact sdiff_le.trans (hc hij_le)
        exact disjoint_sdiff_self_right.mono_left hdi_le
    · exact absurd rfl hij
    · rcases i with _ | i
      · omega
      · have hji_le : j ≤ i := Nat.lt_succ_iff.mp hgt
        have hdj_le : d j ≤ c i := by
          rcases j with _ | j
          · exact hc hji_le
          · exact sdiff_le.trans (hc hji_le)
        exact (disjoint_sdiff_self_right.mono_left hdj_le).symm
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), μ (d n) = μ (c N) := by
    intro N
    induction N with
    | zero => simp [d]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, add_comm]
      exact μ.map_sdiff_add_map_of_le (hc (Nat.le_succ k))
  have hunion : (⋃ n, (c n : Set X)) = ⋃ n, (d n : Set X) := by
    apply subset_antisymm
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      let m := Nat.find (p := fun k ↦ x ∈ (c k : Set X)) ⟨n, hn⟩
      have hm : x ∈ (c m : Set X) := Nat.find_spec (p := fun k ↦ x ∈ (c k : Set X)) ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      cases hm_eq : m with
      | zero => simpa [d, hm_eq] using hm
      | succ k =>
        change x ∈ (c (k + 1) \ c k : Set X)
        rw [hm_eq] at hm
        refine ⟨hm, fun hmem ↦ ?_⟩
        have hlt : k < m := hm_eq ▸ Nat.lt_succ_self k
        exact Nat.find_min (p := fun j ↦ x ∈ (c j : Set X)) ⟨n, hn⟩ hlt hmem
    · exact Set.iUnion_mono fun n ↦ match n with
        | 0 => le_rfl
        | _ + 1 => sdiff_le
  have hEq : (⟨⋃ n, (c n : Set X), M.csup_mem (fun n ↦ (c n).2)⟩ : M.toBooleanSubalgebra) =
      ⟨SigmaBooleanAlgebra.csup (fun n ↦ (d n : Set X)), M.csup_mem (fun n ↦ (d n).2)⟩ :=
    Subtype.ext hunion
  rw [hEq, hσ d hdisj, ENNReal.tsum_eq_iSup_nat]
  apply le_antisymm
  · refine iSup_le fun N ↦ ?_
    calc ∑ n ∈ Finset.range N, μ (d n) ≤ ∑ n ∈ Finset.range (N + 1), μ (d n) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ N))
      _ = μ (c N) := hpartial N
      _ ≤ ⨆ n, μ (c n) := le_iSup (fun n ↦ μ (c n)) N
  · refine iSup_le fun N ↦ ?_
    rw [← hpartial N]
    exact le_iSup (fun m ↦ ∑ n ∈ Finset.range m, μ (d n)) (N + 1)

/-- **Szpilrajn–Marczewski (1934) lemma** (`main.tex:407`): Every finite Borel `σ`-measure on
`(0, 1]` vanishing on all meagre Borel sets is identically zero. -/
private theorem szpilrajn_marczewski_borel_Ioc
    (ν : BooleanMeasure borelSigmaUnitIoc.toBooleanSubalgebra)
    (hσ : IsSigmaMeasure ν)
    (hfin : ν ⊤ ≠ ⊤)
    (hmeagre : ∀ s : borelSigmaUnitIoc.toBooleanSubalgebra, IsMeagre (s : Set unitIoc) → ν s = 0) :
    ν ⊤ = 0 := by
  have hno_iso : ∀ x : unitIoc, ¬ IsOpen ({x} : Set unitIoc) := by
    intro x hopen
    rw [isOpen_induced_iff] at hopen
    rcases hopen with ⟨U, hU_open, hU_eq⟩
    have hxU : (x : ℝ) ∈ U := by
      have : x ∈ (Subtype.val ⁻¹' U : Set unitIoc) := hU_eq ▸ Set.mem_singleton x
      exact this
    rcases Metric.isOpen_iff.mp hU_open (x : ℝ) hxU with ⟨ε, hε, hball⟩
    have hx_pos : 0 < (x : ℝ) := x.2.1
    have hx_le : (x : ℝ) ≤ 1 := x.2.2
    have hδ_pos : 0 < min (ε / 2) ((x : ℝ) / 2) := lt_min (by positivity) (by positivity)
    have hy_val_pos : 0 < (x : ℝ) - min (ε / 2) ((x : ℝ) / 2) := by
      have : min (ε / 2) ((x : ℝ) / 2) ≤ (x : ℝ) / 2 := min_le_right _ _
      linarith
    let y : unitIoc := ⟨(x : ℝ) - min (ε / 2) ((x : ℝ) / 2), hy_val_pos, by linarith⟩
    have hy_ball : (y : ℝ) ∈ Metric.ball (x : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by dsimp [y]; linarith)]
      have : min (ε / 2) ((x : ℝ) / 2) ≤ ε / 2 := min_le_left _ _
      dsimp [y]
      linarith
    have hy_sing : y ∈ ({x} : Set unitIoc) := by
      rw [← hU_eq]
      exact hball hy_ball
    have hy_eq : y = x := Set.mem_singleton_iff.mp hy_sing
    have : (y : ℝ) = (x : ℝ) := congrArg Subtype.val hy_eq
    dsimp [y] at this
    linarith
  have hsing_meagre : ∀ x : unitIoc, IsMeagre ({x} : Set unitIoc) := by
    intro x
    refine IsNowhereDense.isMeagre ?_
    change interior (closure ({x} : Set unitIoc)) = ∅
    rw [isClosed_singleton.closure_eq]
    by_contra hne
    rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨z, hz⟩
    have hz_sing : z ∈ ({x} : Set unitIoc) := interior_subset hz
    rw [Set.mem_singleton_iff] at hz_sing
    subst hz_sing
    have : interior ({z} : Set unitIoc) = {z} :=
      subset_antisymm interior_subset (Set.singleton_subset_iff.mpr hz)
    exact hno_iso z (this ▸ isOpen_interior)
  let qSet : Set unitIoc := {x : unitIoc | ∃ q : ℚ, (x : ℝ) = q}
  have hq_count : qSet.Countable :=
    Set.Countable.mono
      (show qSet ⊆ Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ) from
        fun x ⟨q, hq⟩ ↦ ⟨q, hq.symm⟩)
      ((Set.countable_range ((↑) : ℚ → ℝ)).preimage Subtype.coe_injective)
  have hq_ne : qSet.Nonempty := ⟨⟨1, by simp [unitIoc]⟩, 1, by simp⟩
  obtain ⟨q, hq_surj⟩ := hq_count.exists_eq_range hq_ne
  have hq_dense : Dense (Set.range q) := by
    rw [← hq_surj]
    rw [dense_iff_inter_open]
    intro U hU_open hU_ne
    rw [isOpen_induced_iff] at hU_open
    rcases hU_open with ⟨V, hV_open, rfl⟩
    rcases hU_ne with ⟨x, hxV⟩
    rcases Metric.isOpen_iff.mp hV_open (x : ℝ) hxV with ⟨ε, hε, hball⟩
    have hx_pos : 0 < (x : ℝ) := x.2.1
    have hx_le : (x : ℝ) ≤ 1 := x.2.2
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn
      (max_lt hx_pos (by linarith) : max 0 ((x : ℝ) - ε) < (x : ℝ))
    have hr_in : (r : ℝ) ∈ unitIoc :=
      ⟨lt_of_le_of_lt (le_max_left _ _) hr_gt, hr_lt.le.trans hx_le⟩
    have hr_V : (r : ℝ) ∈ V := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      have : (x : ℝ) - ε < r := lt_of_le_of_lt (le_max_right _ _) hr_gt
      linarith)
    exact ⟨⟨r, hr_in⟩, hr_V, ⟨r, rfl⟩⟩
  have hball_tend : ∀ n : ℕ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ m : ℕ,
      ν ⟨Metric.ball (q n) (1 / ((m : ℝ) + 1)),
        borelSigmaUnitIoc_mem_of_isOpen Metric.isOpen_ball⟩ < ε := by
    intro n ε hε
    let B : ℕ → borelSigmaUnitIoc.toBooleanSubalgebra := fun m ↦
      ⟨Metric.ball (q n) (1 / ((m : ℝ) + 1)),
        borelSigmaUnitIoc_mem_of_isOpen Metric.isOpen_ball⟩
    have hB_anti : Antitone B := fun i j hij x hx ↦ by
      rw [Metric.mem_ball] at hx ⊢
      have hdiv : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by gcongr
      exact hx.trans_le hdiv
    let C : ℕ → borelSigmaUnitIoc.toBooleanSubalgebra := fun m ↦ B 0 \ B m
    have hC_mono : Monotone C := fun i j hij ↦ sdiff_le_sdiff_left (hB_anti hij)
    have hB_inter : (⋂ m : ℕ, (B m : Set unitIoc)) = {q n} := by
      ext y
      simp only [Set.mem_iInter, Set.mem_singleton_iff, B, Metric.mem_ball]
      constructor
      · intro hy
        rw [← dist_eq_zero]
        apply le_antisymm _ dist_nonneg
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
        rw [zero_add]
        exact (hy m).le.trans hm.le
      · rintro rfl m
        simp only [dist_self, one_div, inv_pos]; positivity
    have hC_union : (⋃ m : ℕ, (C m : Set unitIoc)) = (B 0 : Set unitIoc) \ {q n} := by
      rw [← hB_inter]
      ext y
      simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_iInter, C, not_forall]
      constructor
      · rintro ⟨m, hy0, hym⟩; exact ⟨hy0, m, hym⟩
      · rintro ⟨hy0, m, hym⟩; exact ⟨m, hy0, hym⟩
    have hν_C : ν ⟨⋃ m, (C m : Set unitIoc), borelSigmaUnitIoc.csup_mem (fun m ↦ (C m).2)⟩ =
        ⨆ m, ν (C m) := isSigmaMeasure_iUnion_of_monotone hσ hC_mono
    have hq_zero : ν ⟨{q n}, borelSigmaUnitIoc_mem_singleton (q n)⟩ = 0 :=
      hmeagre ⟨{q n}, borelSigmaUnitIoc_mem_singleton (q n)⟩ (hsing_meagre (q n))
    have hB0_diff : ν ⟨(B 0 : Set unitIoc) \ {q n},
        borelSigmaUnitIoc.toBooleanSubalgebra.sdiff_mem (B 0).2
          (borelSigmaUnitIoc_mem_singleton (q n))⟩ = ν (B 0) := by
      have hsing_le : (⟨{q n}, borelSigmaUnitIoc_mem_singleton (q n)⟩ :
          borelSigmaUnitIoc.toBooleanSubalgebra) ≤ B 0 := fun y hy ↦ by
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact Metric.mem_ball_self (by positivity : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1))
      have hadd := ν.map_sdiff_add_map_of_le hsing_le
      rw [hq_zero, add_zero] at hadd
      exact hadd
    have hC_eq_sub : ∀ m, ν (C m) = ν (B 0) - ν (B m) := fun m ↦ by
      refine ν.map_sdiff_of_le (hB_anti (Nat.zero_le m)) ?_
      exact ne_top_of_le_ne_top hfin (ν.mono le_top)
    have hB0_ne : ν (B 0) ≠ ⊤ := ne_top_of_le_ne_top hfin (ν.mono le_top)
    have hEq_iSup : ν (B 0) = ⨆ m, (ν (B 0) - ν (B m)) := by
      have hsub : (⟨⋃ m, (C m : Set unitIoc), borelSigmaUnitIoc.csup_mem (fun m ↦ (C m).2)⟩ :
          borelSigmaUnitIoc.toBooleanSubalgebra) =
          ⟨(B 0 : Set unitIoc) \ {q n},
            borelSigmaUnitIoc.toBooleanSubalgebra.sdiff_mem (B 0).2
              (borelSigmaUnitIoc_mem_singleton (q n))⟩ :=
        Subtype.ext hC_union
      rw [hsub, hB0_diff] at hν_C
      simpa [hC_eq_sub] using hν_C
    by_contra hno
    push Not at hno
    have hbound : ∀ m, ν (B 0) - ν (B m) ≤ ν (B 0) - ε :=
      fun m ↦ tsub_le_tsub_left (hno m) _
    have hle : ν (B 0) ≤ ν (B 0) - ε := by
      conv_lhs => rw [hEq_iSup]
      exact iSup_le hbound
    by_cases hB0_zero : ν (B 0) = 0
    · exact absurd (hB0_zero ▸ hno 0) (not_le_of_gt hε)
    · by_cases hε_le : ε ≤ ν (B 0)
      · exact absurd hle (not_le_of_gt (ENNReal.sub_lt_self hB0_ne hB0_zero hε.ne'))
      · have hzero : ν (B 0) - ε = 0 := tsub_eq_zero_of_le (not_le.mp hε_le).le
        rw [hzero] at hle
        exact hB0_zero (le_antisymm hle bot_le)
  have hbound_k : ∀ k : ℕ, ν ⊤ ≤ ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k
    let εk : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹
    have hεk_pos : 0 < εk := ENNReal.inv_pos.mpr
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
    have hm_ex : ∀ n : ℕ, ∃ m : ℕ,
        ν ⟨Metric.ball (q n) (1 / ((m : ℝ) + 1)),
          borelSigmaUnitIoc_mem_of_isOpen Metric.isOpen_ball⟩ < εk / 2 ^ (n + 1) := by
      intro n
      exact hball_tend n (εk / 2 ^ (n + 1)) (ENNReal.div_pos hεk_pos.ne' (by simp))
    choose m hm using hm_ex
    let U : Set unitIoc := ⋃ n : ℕ, Metric.ball (q n) (1 / ((m n : ℝ) + 1))
    have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hU_mem : U ∈ borelSigmaUnitIoc.toBooleanSubalgebra :=
      borelSigmaUnitIoc_mem_of_isOpen hU_open
    have hU_dense : Dense U := by
      refine hq_dense.mono ?_
      rintro _ ⟨n, rfl⟩
      exact Set.mem_iUnion.mpr ⟨n, Metric.mem_ball_self (by positivity)⟩
    have hUc_meagre : IsMeagre Uᶜ := by
      refine IsNowhereDense.isMeagre ?_
      change interior (closure Uᶜ) = ∅
      rw [hU_open.isClosed_compl.closure_eq, interior_compl, hU_dense.closure_eq, Set.compl_univ]
    have hUc_zero : ν ⟨Uᶜ, borelSigmaUnitIoc.toBooleanSubalgebra.compl_mem hU_mem⟩ = 0 :=
      hmeagre ⟨Uᶜ, borelSigmaUnitIoc.toBooleanSubalgebra.compl_mem hU_mem⟩ hUc_meagre
    have hU_eq_top : ν ⟨U, hU_mem⟩ = ν ⊤ := by
      have hsum := ν.map_compl_add ⟨U, hU_mem⟩
      change ν ⟨U, hU_mem⟩ +
        ν ⟨Uᶜ, borelSigmaUnitIoc.toBooleanSubalgebra.compl_mem hU_mem⟩ = ν ⊤ at hsum
      rw [hUc_zero, add_zero] at hsum
      exact hsum
    rw [← hU_eq_top]
    calc ν ⟨U, hU_mem⟩
        ≤ ∑' n : ℕ, ν ⟨Metric.ball (q n) (1 / ((m n : ℝ) + 1)),
            borelSigmaUnitIoc_mem_of_isOpen Metric.isOpen_ball⟩ :=
          isSigmaMeasure_iUnion_le hσ fun n ↦
            ⟨_, borelSigmaUnitIoc_mem_of_isOpen Metric.isOpen_ball⟩
      _ ≤ ∑' n : ℕ, εk / 2 ^ (n + 1) := tsum_le_tsum fun n ↦ (hm n).le
      _ = εk := by
        simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_left]
        have hgeom : (∑' n : ℕ, ((2 : ℝ≥0∞) ^ (n + 1))⁻¹) = 1 := by
          have h := ENNReal.tsum_geometric_add_one (2⁻¹ : ℝ≥0∞)
          simp only [ENNReal.inv_pow] at h ⊢
          rw [h]
          norm_num
          exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
        rw [hgeom, mul_one]
  apply le_antisymm _ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [ENNReal.bot_eq_zero, zero_add]
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (δ : ℝ) from hδ)
  refine (hbound_k k).trans ?_
  have hcoe : (((k : ℝ≥0∞) + 1)⁻¹) = ENNReal.ofReal ((1 : ℝ) / (k + 1)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hcoe]
  exact (ENNReal.ofReal_le_ofReal hk.le).trans (ENNReal.ofReal_coe_nnreal).le

/-- **§8 Theorem 5** (`main.tex:393-408`): There exists a `σ`-field of sets `A` (here
`Set (SymCarrier unitIoc)`), a `σ`-field `M ⊂ A`, a `σ`-measure `μ` in `M`, and a set `Z ∈ A`
such that `μ_i(Z) = 0`, `μ_e(Z) = +∞`, and there is no `σ`-extension `ν` of `μ` to `[M, Z]`
with `0 < ν(Z) < +∞`. -/
theorem theorem5 :
    ∃ (X : Type) (M : SigmaSubalgebra (Set X)) (μ : BooleanMeasure M.toBooleanSubalgebra)
      (Z : Set X),
      IsSigmaMeasure μ ∧
      innerMeasure μ Z = 0 ∧
      outerMeasure μ Z = ⊤ ∧
      ¬ ∃ ν : BooleanMeasure (sigmaAdjoin M Z).toBooleanSubalgebra,
        IsExtension (M.toBooleanSubalgebra.le_adjoin Z) μ ν ∧
        IsSigmaMeasure (M := sigmaAdjoin M Z) ν ∧
        0 < ν ⟨Z, M.toBooleanSubalgebra.mem_adjoin_self Z⟩ ∧
        ν ⟨Z, M.toBooleanSubalgebra.mem_adjoin_self Z⟩ < ⊤ := by
  classical
  let M : SigmaSubalgebra (Set (SymCarrier unitIoc)) :=
    { toBooleanSubalgebra := symSubalgebra unitIoc borelSigmaUnitIoc.toBooleanSubalgebra
      csup_mem' := fun s hs ↦ by
        choose B hB hrep using fun n ↦ hs n
        refine ⟨⋃ n, B n, borelSigmaUnitIoc.csup_mem hB, ?_⟩
        rw [symImage_iUnion]
        exact Set.iUnion_congr fun n ↦ hrep n }
  let f : M.toBooleanSubalgebra → ℝ≥0∞ :=
    fun E ↦ if IsMeagre (absProj unitIoc '' (E : Set (SymCarrier unitIoc))) then 0 else ⊤
  have hmeagre_empty : IsMeagre (∅ : Set unitIoc) :=
    IsNowhereDense.isMeagre (by change interior (closure (∅ : Set unitIoc)) = ∅; simp)
  let μ : BooleanMeasure M.toBooleanSubalgebra :=
    { toFun := f
      map_bot' := by
        dsimp only [f]
        change (if IsMeagre (absProj unitIoc '' (∅ : Set (SymCarrier unitIoc))) then 0 else ⊤) = 0
        simp [hmeagre_empty]
      map_sup_disjoint' := fun a b _ ↦ by
        dsimp only [f]
        change (if IsMeagre (absProj unitIoc '' ((a : Set (SymCarrier unitIoc)) ∪ b))
            then 0 else ⊤) =
          (if IsMeagre (absProj unitIoc '' (a : Set (SymCarrier unitIoc))) then 0 else ⊤) +
          (if IsMeagre (absProj unitIoc '' (b : Set (SymCarrier unitIoc))) then 0 else ⊤)
        rw [Set.image_union]
        by_cases ha : IsMeagre (absProj unitIoc '' (a : Set (SymCarrier unitIoc))) <;>
          by_cases hb : IsMeagre (absProj unitIoc '' (b : Set (SymCarrier unitIoc)))
        · simp [ha, hb, ha.union hb]
        · have hun : ¬ IsMeagre ((absProj unitIoc '' (a : Set (SymCarrier unitIoc))) ∪
              (absProj unitIoc '' (b : Set (SymCarrier unitIoc)))) :=
            fun h ↦ hb (h.mono Set.subset_union_right)
          simp [ha, hb, hun]
        · have hun : ¬ IsMeagre ((absProj unitIoc '' (a : Set (SymCarrier unitIoc))) ∪
              (absProj unitIoc '' (b : Set (SymCarrier unitIoc)))) :=
            fun h ↦ ha (h.mono Set.subset_union_left)
          simp [ha, hb, hun]
        · have hun : ¬ IsMeagre ((absProj unitIoc '' (a : Set (SymCarrier unitIoc))) ∪
              (absProj unitIoc '' (b : Set (SymCarrier unitIoc)))) :=
            fun h ↦ ha (h.mono Set.subset_union_left)
          simp [ha, hb, hun] }
  have hμ_app : ∀ E : M.toBooleanSubalgebra, μ E = f E := fun _ ↦ rfl
  have hσ : IsSigmaMeasure μ := by
    intro s _
    change f ⟨⋃ n, (s n : Set (SymCarrier unitIoc)), _⟩ = ∑' n, f (s n)
    have himg : absProj unitIoc '' (⋃ n, (s n : Set (SymCarrier unitIoc))) =
        ⋃ n, absProj unitIoc '' (s n : Set (SymCarrier unitIoc)) := Set.image_iUnion
    by_cases hall : ∀ n, IsMeagre (absProj unitIoc '' (s n : Set (SymCarrier unitIoc)))
    · have hun : IsMeagre (absProj unitIoc '' (⋃ n, (s n : Set (SymCarrier unitIoc)))) := by
        rw [himg]
        exact isMeagre_iUnion hall
      simp [f, hun, hall]
    · push Not at hall
      rcases hall with ⟨n₀, hn₀⟩
      have hun : ¬ IsMeagre (absProj unitIoc '' (⋃ n, (s n : Set (SymCarrier unitIoc)))) := by
        rw [himg]
        exact fun h ↦ hn₀ (h.mono
          (Set.subset_iUnion (fun k ↦ absProj unitIoc '' (s k : Set (SymCarrier unitIoc))) n₀))
      have htsum : ∑' n, f (s n) = ⊤ := by
        rw [eq_top_iff]
        calc ⊤ = f (s n₀) := by simp [f, hn₀]
          _ ≤ ∑' n, f (s n) := le_tsum (fun k ↦ f (s k)) n₀
      simp [f, hun, htsum]
  let Z : Set (SymCarrier unitIoc) := posSubset unitIoc
  have hinner : innerMeasure μ Z = 0 := by
    apply le_antisymm _ bot_le
    refine iSup_le fun k ↦ ?_
    have hk_empty : (k.1 : Set (SymCarrier unitIoc)) = ∅ :=
      (symSubalgebra_sandwich unitIoc unitIoc_pos borelSigmaUnitIoc.toBooleanSubalgebra
        k.1.2 M.toBooleanSubalgebra.top_mem k.2 (Set.subset_univ _)).1
    simp [hμ_app, f, hk_empty, hmeagre_empty]
  have hnot_meagre_univ : ¬ IsMeagre (Set.univ : Set unitIoc) := by
    intro huniv
    rw [isMeagre_iff_countable_union_isNowhereDense] at huniv
    rcases huniv with ⟨S, hS_nd, hS_count, hS_cov⟩
    let S' : Set (Set ℝ) := (fun t : Set unitIoc ↦ (Subtype.val '' t : Set ℝ)) '' S
    have hmeagre_Ioo : IsMeagre (Set.Ioo (0 : ℝ) 1) := by
      rw [isMeagre_iff_countable_union_isNowhereDense]
      refine ⟨S', ?_, hS_count.image _, ?_⟩
      · rintro _ ⟨t, htS, rfl⟩
        change interior (closure (Subtype.val '' t : Set ℝ)) = ∅
        by_contra hne
        rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
        let U : Set ℝ := interior (closure (Subtype.val '' t : Set ℝ))
        have hU_open : IsOpen U := isOpen_interior
        have hx_clo : x ∈ closure (Subtype.val '' t : Set ℝ) := interior_subset hx
        have hclo_Icc : closure (Subtype.val '' t : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 :=
          isClosed_Icc.closure_subset_iff.mpr (by
            rintro y ⟨z, _, rfl⟩
            exact ⟨z.2.1.le, z.2.2⟩)
        have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := hclo_Icc hx_clo
        have hx_clo_Ioo : x ∈ closure (Set.Ioo (0 : ℝ) 1) := by
          rw [closure_Ioo zero_ne_one]
          exact hx_Icc
        obtain ⟨y, hyU, hyIoo⟩ := mem_closure_iff.mp hx_clo_Ioo U hU_open hx
        let W : Set unitIoc := Subtype.val ⁻¹' (U ∩ Set.Ioo (0 : ℝ) 1)
        have hW_open : IsOpen W := isOpen_induced (hU_open.inter isOpen_Ioo)
        have hW_ne : W.Nonempty := ⟨⟨y, hyIoo.1, hyIoo.2.le⟩, hyU, hyIoo⟩
        have hW_sub : W ⊆ closure t := by
          intro z hzW
          rw [mem_closure_iff]
          intro V' hV'_open hzV'
          rw [isOpen_induced_iff] at hV'_open
          rcases hV'_open with ⟨V, hV_open, rfl⟩
          have hz_clo : (z : ℝ) ∈ closure (Subtype.val '' t : Set ℝ) :=
            interior_subset hzW.1
          have hVU_open : IsOpen (V ∩ (U ∩ Set.Ioo (0 : ℝ) 1)) :=
            hV_open.inter (hU_open.inter isOpen_Ioo)
          have hz_in : (z : ℝ) ∈ V ∩ (U ∩ Set.Ioo (0 : ℝ) 1) := ⟨hzV', hzW⟩
          obtain ⟨w, hw_in, hw_img⟩ := mem_closure_iff.mp hz_clo _ hVU_open hz_in
          rcases hw_img with ⟨z', hz't, rfl⟩
          exact ⟨z', hw_in.1, hz't⟩
        have hW_int : W ⊆ interior (closure t) := interior_maximal hW_sub hW_open
        have h_empty : interior (closure t) = ∅ := hS_nd t htS
        rw [h_empty, Set.subset_empty_iff] at hW_int
        exact hW_ne.ne_empty hW_int
      · intro x hxIoo
        have hmem : (⟨x, hxIoo.1, hxIoo.2.le⟩ : unitIoc) ∈ ⋃₀ S := hS_cov (Set.mem_univ _)
        rcases Set.mem_sUnion.mp hmem with ⟨t, htS, hxt⟩
        exact Set.mem_sUnion.mpr ⟨Subtype.val '' t, ⟨t, htS, rfl⟩, ⟨_, hxt, rfl⟩⟩
    exact not_isMeagre_Ioo_zero_one_real hmeagre_Ioo
  have houter : outerMeasure μ Z = ⊤ := by
    rw [eq_top_iff]
    refine le_iInf fun k ↦ ?_
    have hk_univ : (k.1 : Set (SymCarrier unitIoc)) = Set.univ :=
      (symSubalgebra_sandwich unitIoc unitIoc_pos borelSigmaUnitIoc.toBooleanSubalgebra
        M.toBooleanSubalgebra.bot_mem k.1.2 (Set.empty_subset _) k.2).2
    have himg : absProj unitIoc '' (Set.univ : Set (SymCarrier unitIoc)) = Set.univ :=
      Set.image_univ.trans (Set.range_eq_univ.mpr (absProj_surjective unitIoc unitIoc_pos))
    simp [hμ_app, f, hk_univ, himg, hnot_meagre_univ]
  refine ⟨SymCarrier unitIoc, M, μ, Z, hσ, hinner, houter, ?_⟩
  rintro ⟨ν, hext, hνσ, hν_pos, hν_lt⟩
  let νB : BooleanMeasure borelSigmaUnitIoc.toBooleanSubalgebra :=
    { toFun := fun s ↦ ν ⟨liftPosSubset unitIoc s.1,
        liftPosSubset_mem_adjoin unitIoc unitIoc_pos borelSigmaUnitIoc.toBooleanSubalgebra s.2⟩
      map_bot' := by
        have hbot : (⟨liftPosSubset unitIoc ((⊥ : borelSigmaUnitIoc.toBooleanSubalgebra).1),
            liftPosSubset_mem_adjoin unitIoc unitIoc_pos borelSigmaUnitIoc.toBooleanSubalgebra
              (⊥ : borelSigmaUnitIoc.toBooleanSubalgebra).2⟩ :
            (sigmaAdjoin M Z).toBooleanSubalgebra) = ⊥ :=
          Subtype.ext (liftPosSubset_empty unitIoc)
        rw [hbot]
        exact ν.map_bot
      map_sup_disjoint' := fun a b hab ↦ by
        have hab' : Disjoint (a : Set unitIoc) (b : Set unitIoc) :=
          disjoint_iff.mpr (congrArg Subtype.val hab.eq_bot)
        have hdisj_lift : Disjoint
            (⟨liftPosSubset unitIoc a.1, liftPosSubset_mem_adjoin unitIoc unitIoc_pos
              borelSigmaUnitIoc.toBooleanSubalgebra a.2⟩ :
              (sigmaAdjoin M Z).toBooleanSubalgebra)
            ⟨liftPosSubset unitIoc b.1, liftPosSubset_mem_adjoin unitIoc unitIoc_pos
              borelSigmaUnitIoc.toBooleanSubalgebra b.2⟩ :=
          disjoint_iff.mpr (Subtype.ext (liftPosSubset_disjoint hab').eq_bot)
        have hsup_lift :
            (⟨liftPosSubset unitIoc ((a ⊔ b : borelSigmaUnitIoc.toBooleanSubalgebra).1),
              liftPosSubset_mem_adjoin unitIoc unitIoc_pos
                borelSigmaUnitIoc.toBooleanSubalgebra (a ⊔ b).2⟩ :
              (sigmaAdjoin M Z).toBooleanSubalgebra) =
            ⟨liftPosSubset unitIoc a.1, liftPosSubset_mem_adjoin unitIoc unitIoc_pos
              borelSigmaUnitIoc.toBooleanSubalgebra a.2⟩ ⊔
            ⟨liftPosSubset unitIoc b.1, liftPosSubset_mem_adjoin unitIoc unitIoc_pos
              borelSigmaUnitIoc.toBooleanSubalgebra b.2⟩ :=
          Subtype.ext (liftPosSubset_union unitIoc a.1 b.1)
        rw [hsup_lift, ν.map_sup_disjoint hdisj_lift] }
  have hνB_σ : IsSigmaMeasure νB := by
    intro s hs
    have hs_lift : Pairwise (Function.onFun Disjoint fun n ↦
        (⟨liftPosSubset unitIoc (s n).1, liftPosSubset_mem_adjoin unitIoc unitIoc_pos
          borelSigmaUnitIoc.toBooleanSubalgebra (s n).2⟩ :
          (sigmaAdjoin M Z).toBooleanSubalgebra)) := fun i j hij ↦ by
      have hij' : Disjoint (s i : Set unitIoc) (s j : Set unitIoc) :=
        disjoint_iff.mpr (congrArg Subtype.val (hs hij).eq_bot)
      exact disjoint_iff.mpr (Subtype.ext (liftPosSubset_disjoint hij').eq_bot)
    have hunion : liftPosSubset unitIoc (⋃ n, (s n : Set unitIoc)) =
        ⋃ n, liftPosSubset unitIoc (s n : Set unitIoc) :=
      liftPosSubset_iUnion unitIoc (fun n ↦ (s n : Set unitIoc))
    have hEq : (⟨liftPosSubset unitIoc (SigmaBooleanAlgebra.csup (fun n ↦ ((s n : Set unitIoc)))),
        liftPosSubset_mem_adjoin unitIoc unitIoc_pos borelSigmaUnitIoc.toBooleanSubalgebra
          (borelSigmaUnitIoc.csup_mem (fun n ↦ (s n).2))⟩ :
        (sigmaAdjoin M Z).toBooleanSubalgebra) =
        ⟨SigmaBooleanAlgebra.csup (fun n ↦ liftPosSubset unitIoc (s n : Set unitIoc)),
          (sigmaAdjoin M Z).csup_mem (fun n ↦ liftPosSubset_mem_adjoin unitIoc unitIoc_pos
            borelSigmaUnitIoc.toBooleanSubalgebra (s n).2)⟩ :=
      Subtype.ext hunion
    change ν ⟨liftPosSubset unitIoc (SigmaBooleanAlgebra.csup (fun n ↦ (s n : Set unitIoc))), _⟩ =
      ∑' n, ν ⟨liftPosSubset unitIoc (s n : Set unitIoc), _⟩
    rw [hEq, hνσ _ hs_lift]
  have hνB_top : νB ⊤ = ν ⟨Z, M.toBooleanSubalgebra.mem_adjoin_self Z⟩ := by
    change ν ⟨liftPosSubset unitIoc Set.univ, _⟩ = _
    have hEq : (⟨liftPosSubset unitIoc Set.univ,
        liftPosSubset_mem_adjoin unitIoc unitIoc_pos borelSigmaUnitIoc.toBooleanSubalgebra
          borelSigmaUnitIoc.toBooleanSubalgebra.top_mem⟩ :
        (sigmaAdjoin M Z).toBooleanSubalgebra) =
        ⟨Z, M.toBooleanSubalgebra.mem_adjoin_self Z⟩ :=
      Subtype.ext (liftPosSubset_univ unitIoc)
    rw [hEq]
  have hνB_meagre : ∀ s : borelSigmaUnitIoc.toBooleanSubalgebra,
      IsMeagre (s : Set unitIoc) → νB s = 0 := by
    intro s hs
    have hs_mem : symImage unitIoc s.1 ∈ M.toBooleanSubalgebra := ⟨s.1, s.2, rfl⟩
    have hle : (⟨liftPosSubset unitIoc s.1, liftPosSubset_mem_adjoin unitIoc unitIoc_pos
        borelSigmaUnitIoc.toBooleanSubalgebra s.2⟩ :
        (sigmaAdjoin M Z).toBooleanSubalgebra) ≤
        BooleanSubalgebra.inclusion (M.toBooleanSubalgebra.le_adjoin Z)
          ⟨symImage unitIoc s.1, hs_mem⟩ := by
      change liftPosSubset unitIoc s.1 ⊆ symImage unitIoc s.1
      rw [liftPosSubset_eq_symImage_inter unitIoc unitIoc_pos]
      exact Set.inter_subset_left
    have himg : absProj unitIoc '' symImage unitIoc s.1 = s.1 :=
      absProj_image_symImage unitIoc unitIoc_pos s.1
    have h0 : ν (BooleanSubalgebra.inclusion (M.toBooleanSubalgebra.le_adjoin Z)
        ⟨symImage unitIoc s.1, hs_mem⟩) = 0 := by
      have hext_s : ν (BooleanSubalgebra.inclusion (M.toBooleanSubalgebra.le_adjoin Z)
          ⟨symImage unitIoc s.1, hs_mem⟩) = μ ⟨symImage unitIoc s.1, hs_mem⟩ :=
        hext ⟨symImage unitIoc s.1, hs_mem⟩
      rw [hext_s, hμ_app]
      simp [f, himg, hs]
    exact le_antisymm ((ν.mono hle).trans h0.le) bot_le
  have hzero : νB ⊤ = 0 :=
    szpilrajn_marczewski_borel_Ioc νB hνB_σ (by rw [hνB_top]; exact hν_lt.ne) hνB_meagre
  rw [hνB_top] at hzero
  exact hν_pos.ne' hzero

end Theorem5Counterexample

/-! ### §3 & §9. Unified Extension Theorem and Summary Results -/

section MainSummary

/-- **General Extension Theorem (§§3–5, Theorems 1–3)** (`main.tex:98,132-233`):
For any measure `μ` in a field `M` in a Boolean algebra `α`, any `Z ∈ α`, and any
`ξ ∈ [0, +∞]` with `μ_i(Z) ≤ ξ ≤ μ_e(Z)`, there exists an extension `ν` of `μ` to `[M, Z]`
satisfying `ν(Z) = ξ`. -/
theorem general_extension_theorem {α : Type*} [BooleanAlgebra α] {M : BooleanSubalgebra α}
    (μ : BooleanMeasure M) (Z : α) {ξ : ℝ≥0∞}
    (hξ : innerMeasure μ Z ≤ ξ ∧ ξ ≤ outerMeasure μ Z) :
    ∃ ν : BooleanMeasure (M.adjoin Z),
      IsExtension (M.le_adjoin Z) μ ν ∧ ν ⟨Z, M.mem_adjoin_self Z⟩ = ξ := by
  by_cases htop : outerMeasure μ Z = ⊤
  · exact theorem3 μ Z htop hξ.1
  · rcases theorem2 μ Z (lt_top_iff_ne_top.mpr htop) hξ with ⟨ϑ, _, hext, hval⟩
    exact ⟨canonicalMixture μ Z ϑ, hext, hval⟩

/-- **§9 Table 1 summary (Finitely additive extensions)** (`main.tex:410-430`):
packages existence (Theorems 1–3), unicity under finite bounds (§7 (ii)–(iii)), and sharpness /
non-unicity counterexamples (§7 (i), (iv), (v)). -/
theorem section9_extensions_summary :
    (∀ {α : Type} [BooleanAlgebra α] {M : BooleanSubalgebra α}
        (μ : BooleanMeasure M) (Z : α) {ξ : ℝ≥0∞},
        innerMeasure μ Z ≤ ξ → ξ ≤ outerMeasure μ Z →
        ∃ ν : BooleanMeasure (M.adjoin Z),
          IsExtension (M.le_adjoin Z) μ ν ∧ ν ⟨Z, M.mem_adjoin_self Z⟩ = ξ) ∧
    (∀ {α : Type} [BooleanAlgebra α] {M : BooleanSubalgebra α}
        (μ : BooleanMeasure M) (Z : α), innerMeasure μ Z < ⊤ →
        ∀ {ν : BooleanMeasure (M.adjoin Z)},
          IsExtension (M.le_adjoin Z) μ ν → ν ⟨Z, M.mem_adjoin_self Z⟩ = innerMeasure μ Z →
          ν = lowerCanonicalExtension μ Z) ∧
    (∀ {α : Type} [BooleanAlgebra α] {M : BooleanSubalgebra α}
        (μ : BooleanMeasure M) (Z : α), outerMeasure μ Z < ⊤ →
        ∀ {ν : BooleanMeasure (M.adjoin Z)},
          IsExtension (M.le_adjoin Z) μ ν → ν ⟨Z, M.mem_adjoin_self Z⟩ = outerMeasure μ Z →
          ν = upperCanonicalExtension μ Z) ∧
    (∃ (M : BooleanSubalgebra (Set (Fin 4))) (Z : Set (Fin 4)) (μ : BooleanMeasure M),
      M.adjoin Z = ⊤ ∧ innerMeasure μ Z = 0 ∧ outerMeasure μ Z = 4 ∧
      ∃ μfam : ∀ ε : ℝ≥0∞, ε ≤ 1 → BooleanMeasure (M.adjoin Z),
        (∀ ε hε, IsExtension (M.le_adjoin Z) μ (μfam ε hε)) ∧
        (∀ ε hε, μfam ε hε ⟨Z, M.mem_adjoin_self Z⟩ = 2) ∧
        (∀ ε₁ h₁ ε₂ h₂, ε₁ ≠ ε₂ → μfam ε₁ h₁ ≠ μfam ε₂ h₂)) ∧
    (∃ (M : BooleanSubalgebra (Set (Fin 3))) (Z : Set (Fin 3)) (μ : BooleanMeasure M)
      (ν₁ ν₂ : BooleanMeasure (M.adjoin Z)),
      M.adjoin Z = ⊤ ∧ innerMeasure μ Z = ⊤ ∧
      IsExtension (M.le_adjoin Z) μ ν₁ ∧ IsExtension (M.le_adjoin Z) μ ν₂ ∧
      ν₁ ⟨Z, M.mem_adjoin_self Z⟩ = innerMeasure μ Z ∧
      ν₂ ⟨Z, M.mem_adjoin_self Z⟩ = innerMeasure μ Z ∧ ν₁ ≠ ν₂) ∧
    (∃ (Mstar : BooleanSubalgebra (Set (SymCarrier posIntSet)))
      (Z : Set (SymCarrier posIntSet)) (μ : BooleanMeasure Mstar)
      (ν' ν'' : BooleanMeasure (Mstar.adjoin Z)),
      innerMeasure μ Z = 0 ∧ outerMeasure μ Z = ⊤ ∧
      IsExtension (Mstar.le_adjoin Z) μ ν' ∧ IsExtension (Mstar.le_adjoin Z) μ ν'' ∧
      ν' ⟨Z, Mstar.mem_adjoin_self Z⟩ = outerMeasure μ Z ∧
      ν'' ⟨Z, Mstar.mem_adjoin_self Z⟩ = outerMeasure μ Z ∧ ν' ≠ ν'') :=
  ⟨fun μ Z _ h₁ h₂ ↦ general_extension_theorem μ Z ⟨h₁, h₂⟩,
   fun μ Z hfin _ hext hZ ↦ unique_lowerCanonicalExtension μ Z hfin hext hZ,
   fun μ Z hfin _ hext hZ ↦ unique_upperCanonicalExtension μ Z hfin hext hZ,
   nonunique_canonical_example_A,
   nonunique_lower_when_inner_top,
   nonunique_upper_when_outer_top⟩

/-- **§9 Table 2 summary (`σ`-extensions)** (`main.tex:440-458`):
every canonical extension (including convex combinations `canonicalMixture`) of a `σ`-measure
is a `σ`-extension (Theorem 4), whereas Theorem 3 fails in case `(B)(b)` for `σ`-measures
(Theorem 5). -/
theorem section9_sigma_extensions_summary :
    (∀ {α : Type} [SigmaBooleanAlgebra α] {M : SigmaSubalgebra α}
        {μ : BooleanMeasure M.toBooleanSubalgebra},
        IsSigmaMeasure μ → ∀ Z : α,
          IsSigmaMeasure (M := sigmaAdjoin M Z) (lowerCanonicalExtension μ Z) ∧
          IsSigmaMeasure (M := sigmaAdjoin M Z) (upperCanonicalExtension μ Z) ∧
          (∀ ϑ : ℝ≥0∞, IsSigmaMeasure (M := sigmaAdjoin M Z) (canonicalMixture μ Z ϑ))) ∧
    (∃ (X : Type) (M : SigmaSubalgebra (Set X)) (μ : BooleanMeasure M.toBooleanSubalgebra)
      (Z : Set X),
      IsSigmaMeasure μ ∧ innerMeasure μ Z = 0 ∧ outerMeasure μ Z = ⊤ ∧
      ¬ ∃ ν : BooleanMeasure (sigmaAdjoin M Z).toBooleanSubalgebra,
        IsExtension (M.toBooleanSubalgebra.le_adjoin Z) μ ν ∧
        IsSigmaMeasure (M := sigmaAdjoin M Z) ν ∧
        0 < ν ⟨Z, M.toBooleanSubalgebra.mem_adjoin_self Z⟩ ∧
        ν ⟨Z, M.toBooleanSubalgebra.mem_adjoin_self Z⟩ < ⊤) :=
  ⟨fun hσ Z ↦ theorem4 hσ Z, theorem5⟩

/-- **Headline summary theorem (`Łoś–Marczewski 1949`)**:
combines the general finitely additive one-step extension theorem (`Theorems 1–3`), global
extensions preserving value-set closures (`§4 (i)`–`(iii)`), effectivity (`§6 (*)` and `(**)`),
unicity/non-unicity (`§7`), and the `σ`-measure dichotomy (`Theorems 4–5`). -/
theorem main_theorem :
    (∀ {α : Type} [BooleanAlgebra α] {M : BooleanSubalgebra α}
        (μ : BooleanMeasure M) (Z : α) {ξ : ℝ≥0∞},
        innerMeasure μ Z ≤ ξ → ξ ≤ outerMeasure μ Z →
        ∃ ν : BooleanMeasure (M.adjoin Z),
          IsExtension (M.le_adjoin Z) μ ν ∧ ν ⟨Z, M.mem_adjoin_self Z⟩ = ξ) ∧
    (∀ {α : Type} [BooleanAlgebra α] {M : BooleanSubalgebra α} (μ : BooleanMeasure M),
        IsTwoValued μ → IsFinite μ →
        ∃ ν : BooleanMeasure (⊤ : BooleanSubalgebra α),
          IsExtension (le_top : M ≤ ⊤) μ ν ∧ IsTwoValued ν ∧ IsFinite ν) ∧
    (Theorem3Statement →
      ∃ ν : BooleanMeasure (⊤ : BooleanSubalgebra (Set posIntSet)),
        IsFinite ν ∧ ν ⊤ = 1 ∧ ∀ s : Set posIntSet, s.Finite → ν ⟨s, trivial⟩ = 0) ∧
    (∃ ν : BooleanMeasure (⊤ : BooleanSubalgebra (Set posIntSet)),
      IsTwoValued ν ∧ IsFinite ν ∧ ν ⊤ = 1 ∧
      ∀ s : Set posIntSet, s.Finite → ν ⟨s, trivial⟩ = 0) ∧
    (∀ {α : Type} [SigmaBooleanAlgebra α] {M : SigmaSubalgebra α}
        {μ : BooleanMeasure M.toBooleanSubalgebra},
        IsSigmaMeasure μ → ∀ Z : α,
          IsSigmaMeasure (M := sigmaAdjoin M Z) (lowerCanonicalExtension μ Z) ∧
          IsSigmaMeasure (M := sigmaAdjoin M Z) (upperCanonicalExtension μ Z) ∧
          (∀ ϑ : ℝ≥0∞, IsSigmaMeasure (M := sigmaAdjoin M Z) (canonicalMixture μ Z ϑ))) ∧
    (∃ (X : Type) (M : SigmaSubalgebra (Set X)) (μ : BooleanMeasure M.toBooleanSubalgebra)
      (Z : Set X),
      IsSigmaMeasure μ ∧ innerMeasure μ Z = 0 ∧ outerMeasure μ Z = ⊤ ∧
      ¬ ∃ ν : BooleanMeasure (sigmaAdjoin M Z).toBooleanSubalgebra,
        IsExtension (M.toBooleanSubalgebra.le_adjoin Z) μ ν ∧
        IsSigmaMeasure (M := sigmaAdjoin M Z) ν ∧
        0 < ν ⟨Z, M.toBooleanSubalgebra.mem_adjoin_self Z⟩ ∧
        ν ⟨Z, M.toBooleanSubalgebra.mem_adjoin_self Z⟩ < ⊤) :=
  ⟨fun μ Z _ h₁ h₂ ↦ general_extension_theorem μ Z ⟨h₁, h₂⟩,
   fun μ htwo hfin ↦ exists_twoValued_finite_extension μ htwo hfin,
   proposition_star_of_theorem3,
   ulam_tarski_theorem,
   fun hσ Z ↦ theorem4 hσ Z,
   theorem5⟩

end MainSummary

/-! ### Unconditional Non-Vacuity & Non-Collapse Witnesses -/

section NonVacuityWitnesses

/-- A concrete two-valued finite `BooleanMeasure` on `⊥ : BooleanSubalgebra (Set (Fin 2))`
assigning `0` to `∅` and `c` to `Set.univ`. -/
private noncomputable def twoPointTrivialMeasure (c : ℝ≥0∞) :
    BooleanMeasure (⊥ : BooleanSubalgebra (Set (Fin 2))) where
  toFun m := if (m : Set (Fin 2)) = ∅ then 0 else c
  map_bot' := by simp
  map_sup_disjoint' a b hab := by
    have ha : (a : Set (Fin 2)) = ⊥ ∨ (a : Set (Fin 2)) = ⊤ :=
      BooleanSubalgebra.mem_bot.mp a.2
    have hb : (b : Set (Fin 2)) = ⊥ ∨ (b : Set (Fin 2)) = ⊤ :=
      BooleanSubalgebra.mem_bot.mp b.2
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · change (if (a : Set (Fin 2)) ∪ b = ∅ then (0 : ℝ≥0∞) else c) =
        (if (a : Set (Fin 2)) = ∅ then 0 else c) + (if (b : Set (Fin 2)) = ∅ then 0 else c)
      rw [ha, hb]; simp
    · change (if (a : Set (Fin 2)) ∪ b = ∅ then (0 : ℝ≥0∞) else c) =
        (if (a : Set (Fin 2)) = ∅ then 0 else c) + (if (b : Set (Fin 2)) = ∅ then 0 else c)
      rw [ha, hb]; simp
    · change (if (a : Set (Fin 2)) ∪ b = ∅ then (0 : ℝ≥0∞) else c) =
        (if (a : Set (Fin 2)) = ∅ then 0 else c) + (if (b : Set (Fin 2)) = ∅ then 0 else c)
      rw [ha, hb]; simp
    · exfalso
      have hbot : (a : Set (Fin 2)) ⊓ b = ⊥ := congrArg Subtype.val hab.eq_bot
      rw [ha, hb, inf_top_eq] at hbot
      have huniv : (Set.univ : Set (Fin 2)) = ∅ := hbot
      exact Set.univ_nonempty.ne_empty huniv

private theorem twoPointTrivialMeasure_top (c : ℝ≥0∞) :
    twoPointTrivialMeasure c ⊤ = c := by
  change (if (Set.univ : Set (Fin 2)) = ∅ then (0 : ℝ≥0∞) else c) = c
  simp

private theorem twoPointTrivialMeasure_inner_outer (c : ℝ≥0∞) :
    innerMeasure (twoPointTrivialMeasure c) ({0} : Set (Fin 2)) = 0 ∧
    outerMeasure (twoPointTrivialMeasure c) ({0} : Set (Fin 2)) = c := by
  let Z : Set (Fin 2) := {0}
  have hZ_ne_empty : Z ≠ ∅ := Set.singleton_ne_empty 0
  have hZ_ne_univ : Z ≠ Set.univ := by
    intro h
    have : (1 : Fin 2) ∈ Z := h ▸ Set.mem_univ 1
    simp [Z] at this
  have hinner : innerMeasure (twoPointTrivialMeasure c) Z = 0 := by
    apply le_antisymm _ bot_le
    refine iSup_le fun m ↦ ?_
    rcases BooleanSubalgebra.mem_bot.mp m.1.2 with hm | hm
    · have : m.1 = ⊥ := Subtype.ext hm
      rw [this, (twoPointTrivialMeasure c).map_bot]
      exact le_rfl
    · exfalso
      have hsub : Set.univ ⊆ Z := by change (⊤ : Set (Fin 2)) ⊆ Z; rw [← hm]; exact m.2
      exact hZ_ne_univ (Set.eq_univ_of_univ_subset hsub)
  have houter : outerMeasure (twoPointTrivialMeasure c) Z = c := by
    apply le_antisymm
    · exact (outerMeasure_le_apply (twoPointTrivialMeasure c)
        (m := (⊤ : (⊥ : BooleanSubalgebra (Set (Fin 2)))))
        (Set.subset_univ Z)).trans_eq (twoPointTrivialMeasure_top c)
    · refine le_iInf fun m ↦ ?_
      rcases BooleanSubalgebra.mem_bot.mp m.1.2 with hm | hm
      · exfalso
        have hsub : Z ⊆ ∅ := by change Z ⊆ (⊥ : Set (Fin 2)); rw [← hm]; exact m.2
        exact hZ_ne_empty (Set.subset_empty_iff.mp hsub)
      · have : m.1 = ⊤ := Subtype.ext hm
        rw [this, twoPointTrivialMeasure_top c]
  exact ⟨hinner, houter⟩

/-- Non-vacuity and separation witness for `BooleanMeasure`, `IsTwoValued`, `IsFinite`,
`IsExtension`, `theorem1`, `theorem2`, and `exists_twoValued_finite_extension` on `Set (Fin 2)`. -/
theorem nonvacuous_canonical_finite_witness :
    ∃ (M : BooleanSubalgebra (Set (Fin 2))) (μ : BooleanMeasure M) (Z : Set (Fin 2)),
      IsTwoValued μ ∧ IsFinite μ ∧ μ ⊤ = 1 ∧
      innerMeasure μ Z = 0 ∧ outerMeasure μ Z = 1 ∧
      lowerCanonicalExtension μ Z ⟨Z, M.mem_adjoin_self Z⟩ = 0 ∧
      upperCanonicalExtension μ Z ⟨Z, M.mem_adjoin_self Z⟩ = 1 ∧
      lowerCanonicalExtension μ Z ≠ upperCanonicalExtension μ Z ∧
      canonicalMixture μ Z (2⁻¹ : ℝ≥0∞) ⟨Z, M.mem_adjoin_self Z⟩ = 2⁻¹ := by
  classical
  let M : BooleanSubalgebra (Set (Fin 2)) := ⊥
  let μ := twoPointTrivialMeasure 1
  let Z : Set (Fin 2) := {0}
  have htop_val : μ ⊤ = 1 := twoPointTrivialMeasure_top 1
  have hbot_val : μ ⊥ = 0 := μ.map_bot
  have htwo : IsTwoValued μ := by
    refine ⟨0, 1, zero_ne_one, ?_⟩
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, rfl⟩
      rcases BooleanSubalgebra.mem_bot.mp m.2 with hm | hm
      · have hmb : m = ⊥ := Subtype.ext hm
        rw [hmb, hbot_val]; left; rfl
      · have hmt : m = ⊤ := Subtype.ext hm
        rw [hmt, htop_val]; right; rfl
    · rintro (rfl | rfl)
      · exact ⟨⊥, hbot_val⟩
      · exact ⟨⊤, htop_val⟩
  have hfin : IsFinite μ :=
    (isFinite_iff_top_ne_top μ).mpr (by rw [htop_val]; exact ENNReal.one_ne_top)
  obtain ⟨hinner, houter⟩ := twoPointTrivialMeasure_inner_outer 1
  have hlow : lowerCanonicalExtension μ Z ⟨Z, M.mem_adjoin_self Z⟩ = 0 := by
    rw [(theorem1 μ Z).2.2.1, hinner]
  have hup : upperCanonicalExtension μ Z ⟨Z, M.mem_adjoin_self Z⟩ = 1 := by
    rw [(theorem1 μ Z).2.2.2, houter]
  have hne : lowerCanonicalExtension μ Z ≠ upperCanonicalExtension μ Z := by
    intro heq
    have hval := congrArg (fun ν : BooleanMeasure (M.adjoin Z) ↦ ν ⟨Z, M.mem_adjoin_self Z⟩) heq
    rw [hlow, hup] at hval
    exact zero_ne_one hval
  have hmix : canonicalMixture μ Z (2⁻¹ : ℝ≥0∞) ⟨Z, M.mem_adjoin_self Z⟩ = 2⁻¹ := by
    rw [canonicalMixture_apply, hlow, hup, mul_zero, zero_add, mul_one]
  exact ⟨M, μ, Z, htwo, hfin, htop_val, hinner, houter, hlow, hup, hne, hmix⟩

/-- Non-vacuity witness for `theorem3` (infinite exterior measure `μ_e(Z) = +∞`, `μ_i(Z) = 0`)
producing a finite nonzero extension `ν` with `ν(Z) = 1`. -/
theorem nonvacuous_infinite_outer_witness :
    ∃ (M : BooleanSubalgebra (Set (Fin 2))) (μ : BooleanMeasure M) (Z : Set (Fin 2)),
      innerMeasure μ Z = 0 ∧ outerMeasure μ Z = ⊤ ∧
      ∃ ν : BooleanMeasure (M.adjoin Z),
        IsExtension (M.le_adjoin Z) μ ν ∧ ν ⟨Z, M.mem_adjoin_self Z⟩ = 1 := by
  classical
  let M : BooleanSubalgebra (Set (Fin 2)) := ⊥
  let μ := twoPointTrivialMeasure ⊤
  let Z : Set (Fin 2) := {0}
  obtain ⟨hinner, houter⟩ := twoPointTrivialMeasure_inner_outer ⊤
  obtain ⟨ν, hext, hval⟩ := theorem3 μ Z houter (ξ := 1) (by rw [hinner]; exact bot_le)
  exact ⟨M, μ, Z, hinner, houter, ν, hext, hval⟩

/-- Non-vacuity witness for `SigmaSubalgebra`, `IsSigmaMeasure`, and `theorem4` on `Set (Fin 2)`:
a nontrivial finite `σ`-measure `μ` whose lower and upper canonical extensions to `[M, Z]` are
distinct `σ`-extensions. -/
theorem nonvacuous_sigmaMeasure_witness :
    ∃ (M : SigmaSubalgebra (Set (Fin 2))) (μ : BooleanMeasure M.toBooleanSubalgebra)
      (Z : Set (Fin 2)),
      IsSigmaMeasure μ ∧ μ ⊤ = 1 ∧
      IsSigmaMeasure (M := sigmaAdjoin M Z) (lowerCanonicalExtension μ Z) ∧
      IsSigmaMeasure (M := sigmaAdjoin M Z) (upperCanonicalExtension μ Z) ∧
      lowerCanonicalExtension μ Z ⟨Z, M.toBooleanSubalgebra.mem_adjoin_self Z⟩ = 0 ∧
      upperCanonicalExtension μ Z ⟨Z, M.toBooleanSubalgebra.mem_adjoin_self Z⟩ = 1 := by
  classical
  let M : SigmaSubalgebra (Set (Fin 2)) :=
    { toBooleanSubalgebra := ⊥
      csup_mem' := fun s hs ↦ by
        change SigmaBooleanAlgebra.csup s ∈ (⊥ : BooleanSubalgebra (Set (Fin 2)))
        rw [BooleanSubalgebra.mem_bot, SigmaBooleanAlgebra.csup_eq_iSup]
        by_cases h : ∀ n, (s n : Set (Fin 2)) = ∅
        · left
          simp only [Set.iSup_eq_iUnion, h, Set.iUnion_empty]
          rfl
        · push Not at h
          rcases h with ⟨n, hn⟩
          have huniv : s n = Set.univ :=
            (BooleanSubalgebra.mem_bot.mp (hs n)).resolve_left hn.ne_empty
          right
          exact top_unique (le_iSup_of_le n huniv.ge) }
  let μ : BooleanMeasure M.toBooleanSubalgebra := twoPointTrivialMeasure 1
  have hσ : IsSigmaMeasure μ := by
    intro s hs
    by_cases h : ∀ n, (s n : Set (Fin 2)) = ∅
    · have hcsup : (⟨SigmaBooleanAlgebra.csup (fun n ↦ (s n : Set (Fin 2))),
          M.csup_mem (fun n ↦ (s n).2)⟩ : M.toBooleanSubalgebra) = ⊥ := by
        apply Subtype.ext
        simp only [SigmaBooleanAlgebra.csup_eq_iSup, Set.iSup_eq_iUnion, h, Set.iUnion_empty]
        rfl
      have hzero : ∀ n, μ (s n) = 0 := fun n ↦ by
        have hbot : s n = ⊥ := Subtype.ext (h n)
        rw [hbot, μ.map_bot]
      rw [hcsup, μ.map_bot]
      simp [hzero]
    · push Not at h
      rcases h with ⟨n₀, hn₀⟩
      have hn₀_univ : (s n₀ : Set (Fin 2)) = Set.univ :=
        (BooleanSubalgebra.mem_bot.mp (s n₀).2).resolve_left hn₀.ne_empty
      have hother : ∀ n, n ≠ n₀ → μ (s n) = 0 := fun n hne ↦ by
        have hdisj := hs hne
        have hbot : (s n : Set (Fin 2)) ⊓ (s n₀ : Set (Fin 2)) = ⊥ :=
          congrArg Subtype.val hdisj.eq_bot
        change (s n : Set (Fin 2)) ∩ (s n₀ : Set (Fin 2)) = ∅ at hbot
        rw [hn₀_univ, Set.inter_univ] at hbot
        have hsn_bot : s n = ⊥ := Subtype.ext hbot
        rw [hsn_bot, μ.map_bot]
      have hcsup : (⟨SigmaBooleanAlgebra.csup (fun n ↦ (s n : Set (Fin 2))),
          M.csup_mem (fun n ↦ (s n).2)⟩ : M.toBooleanSubalgebra) = ⊤ := by
        apply Subtype.ext
        exact top_unique (le_iSup_of_le n₀ hn₀_univ.ge)
      have hn₀_top : s n₀ = ⊤ := Subtype.ext hn₀_univ
      rw [hcsup, tsum_eq_single n₀ hother, hn₀_top]
  let Z : Set (Fin 2) := {0}
  have htop_val : μ ⊤ = 1 := twoPointTrivialMeasure_top 1
  obtain ⟨hinner, houter⟩ := twoPointTrivialMeasure_inner_outer 1
  refine ⟨M, μ, Z, hσ, htop_val, (theorem4 hσ Z).1, (theorem4 hσ Z).2.1, ?_, ?_⟩
  · rw [(theorem1 μ Z).2.2.1, hinner]
  · rw [(theorem1 μ Z).2.2.2, houter]

end NonVacuityWitnesses

end Papers.los_marczewski_extensions_measure_1949
