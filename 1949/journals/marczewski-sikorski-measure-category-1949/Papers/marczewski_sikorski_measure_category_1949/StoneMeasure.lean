module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Marczewski, Roman Sikorski, "Remarks
   on measure and category", https://doi.org/10.4064/cm-2-1-13-19. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.marczewski_sikorski_measure_category_1949.Defs

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Rat

/-!
# Non-Separable Metric Theorem (vi), Mappings (Section 2), Stone Measures (Section 3), and Witnesses

Formalizes Theorem `(vi)` (`main.tex:94-111`), Sections 2–3 (`main.tex:113-168`), and
unconditional non-vacuity witnesses:

- Section 1 (`marczewski_sikorski_1947_decomposition`, `theorem_vi`,
  `theorem_vi_below_weakly_inaccessible`, `counterexample_vi_not_sigmaFinite`,
  `sigmaFinite_countable_support_pos`, `theorem_vi_of_no_isolated_*`).
- Section 2 (`theorem_vii_mappings`, continuity outside meagre / Baire property, `theorem_viii`,
  and `counterexample_viii_pushforward_not_sigmaFinite`).
- Section 3 (`closure_isOpen_eq_clopen`, `exists_unique_clopen_residualEq`,
  `stone_borel_measure_exists` and specializations, `stone_borel_measure_finite_witness`,
  and `counterexample_section3_non_localizable`).
- Joint-hypothesis non-vacuity witnesses (`witness_*`).
-/

public section

open Filter Function MeasureTheory Metric Ordinal Set TopologicalSpace
open scoped Cardinal ENNReal NNReal Topology symmDiff

namespace Papers.marczewski_sikorski_measure_category_1949

universe u

private noncomputable def subtypeMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) : Measure S :=
  Measure.ofMeasurable (fun A _ ↦ μ (Subtype.val '' A)) (by simp)
    (fun f hf hdisj ↦ by
      have hmem : MeasurableEmbedding (Subtype.val : S → X) := MeasurableEmbedding.subtype_coe hS
      rw [Set.image_iUnion]
      exact measure_iUnion
        (fun m n hmn ↦ (Set.disjoint_image_iff Subtype.val_injective).mpr (hdisj hmn))
        (fun n ↦ hmem.measurableSet_image.mpr (hf n)))

private lemma subtypeMeasure_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) {A : Set S} (hA : MeasurableSet A) :
    subtypeMeasure μ hS A = μ (Subtype.val '' A) := by
  unfold subtypeMeasure
  exact Measure.ofMeasurable_apply A hA

private lemma subtypeMeasure_sigmaFinite {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {S : Set X} (hS : MeasurableSet S) :
    SigmaFinite (subtypeMeasure μ hS) := by
  refine ⟨⟨{
    set := fun n ↦ Subtype.val ⁻¹' spanningSets μ n
    set_mem := fun n ↦ trivial
    finite := fun n ↦ by
      have hm : MeasurableSet (Subtype.val ⁻¹' spanningSets μ n : Set S) :=
        (measurableSet_spanningSets μ n).preimage measurable_subtype_coe
      rw [subtypeMeasure_apply μ hS hm]
      exact (measure_mono (Set.image_preimage_subset _ _)).trans_lt
        (measure_spanningSets_lt_top μ n)
    spanning := by rw [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ]
  }⟩⟩

/-! ### Marczewski–Sikorski (1947) Decomposition and Theorem (vi) -/

/-- **Marczewski–Sikorski (1947) decomposition** (`main.tex:96`, [4]): if a metric space `X`
contains a dense subset `D` whose cardinality has measure zero, then every $\sigma$-finite Borel
measure `μ` on `X` admits a decomposition `X = N ∪ S` into disjoint Borel sets with `N` open, `S`
closed and separable, and `μ N = 0`. -/
theorem marczewski_sikorski_1947_decomposition {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (D : Set X) (hD_dense : Dense D) (hD_zero : CardinalHasMeasureZero (#D))
    (μ : Measure X) [SigmaFinite μ] :
    ∃ N S : Set X, Disjoint N S ∧ N ∪ S = Set.univ ∧ IsOpen N ∧ IsClosed S ∧ μ N = 0 ∧
      SeparableSpace S := by
  obtain ⟨ν, hν_fin, hν_eq⟩ := exists_finiteMeasure_equiv_null μ
  let I : Type u := (#D).ord.ToType
  have hIcard : #I = #D := by simp [I]
  obtain ⟨e⟩ := Cardinal.eq.mp hIcard
  let d : I → X := fun i ↦ (e i).1
  have hd_range : Set.range d = D := by
    ext x; simp only [Set.mem_range, d]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hd_dense : DenseRange d := by simpa [DenseRange, hd_range] using hD_dense
  let a : ℕ → ℕ → ℝ := fun n k ↦ ((n + 1 : ℝ)⁻¹) * (1 - (2 : ℝ)⁻¹ ^ (k + 1))
  have ha_pos : ∀ n k : ℕ, 0 < a n k := by
    intro n k
    refine mul_pos (by positivity) ?_
    have hpow : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos k)
    linarith
  have ha_lt : ∀ n k : ℕ, a n k < (n + 1 : ℝ)⁻¹ := by
    intro n k
    have hpow : 0 < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    have h1 : 1 - (2 : ℝ)⁻¹ ^ (k + 1) < 1 := by linarith
    simpa [a] using mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹)
  have ha_step_lt : ∀ n k : ℕ, a n k < a n (k + 1) := by
    intro n k
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have hpow : (2 : ℝ)⁻¹ ^ (k + 2) < (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) by positivity]
    linarith
  let U : ℕ → ℕ → I → Set X := fun n k i ↦
    Metric.ball (d i) (a n k) \ closure (⋃ j < i, Metric.ball (d j) (a n (k + 1)))
  have hU_open : ∀ n k i, IsOpen (U n k i) := fun n k i ↦
    Metric.isOpen_ball.sdiff isClosed_closure
  have hU_disj : ∀ n k, Pairwise (Disjoint on U n k) := by
    intro n k i j hij; change Disjoint (U n k i) (U n k j); rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hx_in : x ∈ Metric.ball (d i) (a n (k + 1)) :=
        Metric.ball_subset_ball (ha_step_lt n k).le hxi.1
      have hx_cl : x ∈ closure (⋃ l < j, Metric.ball (d l) (a n (k + 1))) :=
        subset_closure (Set.mem_iUnion₂.mpr ⟨i, hlt, hx_in⟩)
      exact hxj.2 hx_cl
    · have hx_in : x ∈ Metric.ball (d j) (a n (k + 1)) :=
        Metric.ball_subset_ball (ha_step_lt n k).le hxj.1
      have hx_cl : x ∈ closure (⋃ l < i, Metric.ball (d l) (a n (k + 1))) :=
        subset_closure (Set.mem_iUnion₂.mpr ⟨j, hlt, hx_in⟩)
      exact hxi.2 hx_cl
  let ρ_fn : ℕ → ℕ → @Measure I ⊤ := fun n k ↦
    @Measure.ofMeasurable I ⊤ (fun T _ ↦ ν (⋃ i ∈ T, U n k i)) (by simp)
      (fun f _ hfdisj ↦ by
        have hopen : ∀ m : ℕ, MeasurableSet (⋃ i ∈ f m, U n k i) := fun m ↦
          (isOpen_biUnion fun i _ ↦ hU_open n k i).measurableSet
        have hf' : Pairwise (Disjoint on fun m ↦ ⋃ i ∈ f m, U n k i) := by
          intro m m' hmm'; change Disjoint (⋃ i ∈ f m, U n k i) (⋃ i ∈ f m', U n k i)
          rw [Set.disjoint_left]
          rintro x hx hy; rw [Set.mem_iUnion₂] at hx hy
          obtain ⟨i, hi, hxi⟩ := hx
          obtain ⟨j, hj, hyj⟩ := hy
          have hij : i ≠ j := by rintro rfl; exact Set.disjoint_left.mp (hfdisj hmm') hi hj
          exact Set.disjoint_left.mp (hU_disj n k hij) hxi hyj
        have heq : (⋃ i ∈ ⋃ m, f m, U n k i) = ⋃ m, ⋃ i ∈ f m, U n k i := by
          ext x; simp only [Set.mem_iUnion, exists_prop]
          exact ⟨fun ⟨i, ⟨m, hm⟩, hx⟩ ↦ ⟨m, i, hm, hx⟩, fun ⟨m, i, hm, hx⟩ ↦ ⟨i, ⟨m, hm⟩, hx⟩⟩
        rw [heq]
        exact measure_iUnion hf' hopen)
  have hρ_apply : ∀ n k (T : Set I), ρ_fn n k T = ν (⋃ i ∈ T, U n k i) := fun n k T ↦ by
    dsimp only [ρ_fn]; exact @Measure.ofMeasurable_apply I ⊤ _ _ _ T trivial
  have hρ_fin : ∀ n k, @IsFiniteMeasure I ⊤ (ρ_fn n k) := fun n k ↦
    ⟨by rw [hρ_apply]; exact lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top ν univ)⟩
  let I₀ : ℕ → ℕ → Set I := fun n k ↦ {i : I | 0 < ν (U n k i)}
  have hI₀_cnt : ∀ n k, (I₀ n k).Countable := by
    intro n k
    let _ : @IsFiniteMeasure I ⊤ (ρ_fn n k) := hρ_fin n k
    have hcnt : {i : I | 0 < (ρ_fn n k) {i}}.Countable := by
      let _ : MeasurableSpace I := ⊤
      let _ : MeasurableSingletonClass I := ⟨fun _ ↦ trivial⟩
      let _ : IsFiniteMeasure (ρ_fn n k) := hρ_fin n k
      exact sigmaFinite_countable_support_pos (ρ_fn n k)
    have h_eq : {i : I | 0 < (ρ_fn n k) {i}} = I₀ n k := by ext i; simp [I₀, hρ_apply]
    rwa [h_eq] at hcnt
  have hN₀_null : ∀ n k, ν (⋃ i ∈ (I₀ n k)ᶜ, U n k i) = 0 := by
    intro n k
    let ρ₀ : @Measure I ⊤ := @Measure.restrict I ⊤ (ρ_fn n k) (I₀ n k)ᶜ
    have hρ₀_fin : @IsFiniteMeasure I ⊤ ρ₀ := by
      refine ⟨?_⟩
      let _ : MeasurableSpace I := ⊤
      rw [@Measure.restrict_apply I ⊤ (ρ_fn n k) (I₀ n k)ᶜ Set.univ trivial]
      exact lt_of_le_of_lt (measure_mono (Set.inter_subset_left))
        (@measure_lt_top I ⊤ (ρ_fn n k) (hρ_fin n k) Set.univ)
    have hρ₀_single : ∀ i : I, ρ₀ {i} = 0 := by
      intro i
      let _ : MeasurableSpace I := ⊤
      rw [@Measure.restrict_apply I ⊤ (ρ_fn n k) (I₀ n k)ᶜ {i} trivial]
      by_cases hi : i ∈ I₀ n k
      · have h_emp : ({i} ∩ (I₀ n k)ᶜ : Set I) = ∅ := by ext j; simp [hi]
        simp [h_emp]
      · have h0 : ν (U n k i) = 0 := le_antisymm (not_lt.mp hi) zero_le
        have hsub : ({i} ∩ (I₀ n k)ᶜ : Set I) ⊆ {i} := Set.inter_subset_left
        have hle : (ρ_fn n k) ({i} ∩ (I₀ n k)ᶜ) ≤ (ρ_fn n k) {i} := measure_mono hsub
        have hri0 : (ρ_fn n k) {i} = 0 := by simpa [hρ_apply] using h0
        exact le_antisymm (hle.trans hri0.le) zero_le
    have hρ₀_eq0 : ρ₀ = 0 := hD_zero I hIcard ρ₀ hρ₀_fin hρ₀_single
    have huniv0 : ρ₀ Set.univ = 0 := by simp [hρ₀_eq0]
    let _ : MeasurableSpace I := ⊤
    rw [@Measure.restrict_apply I ⊤ (ρ_fn n k) (I₀ n k)ᶜ Set.univ trivial,
      Set.univ_inter, hρ_apply] at huniv0
    exact huniv0
  let N : Set X := ⋃ n : ℕ, ⋃ k : ℕ, ⋃ i ∈ (I₀ n k)ᶜ, U n k i
  let S : Set X := Nᶜ
  have hN_open : IsOpen N :=
    isOpen_iUnion fun n ↦ isOpen_iUnion fun k ↦ isOpen_biUnion fun i _ ↦ hU_open n k i
  have hS_closed : IsClosed S := hN_open.isClosed_compl
  have hN_null : μ N = 0 := by
    rw [← hν_eq N]; exact measure_iUnion_null fun n ↦ measure_iUnion_null fun k ↦ hN₀_null n k
  let J : Set I := ⋃ n : ℕ, ⋃ k : ℕ, I₀ n k
  have hJ_cnt : J.Countable :=
    Set.countable_iUnion fun n ↦ Set.countable_iUnion fun k ↦ hI₀_cnt n k
  have hd_approx : ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ∃ i ∈ J, dist x (d i) < ε := by
    intro x hxS ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hn' : (n + 1 : ℝ)⁻¹ < ε := by simpa using hn
    let T : Set I := {i : I | dist x (d i) < (n + 1 : ℝ)⁻¹}
    have hT_ne : T.Nonempty := by
      obtain ⟨i, hi_dist⟩ := hd_dense.exists_dist_lt x (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹)
      exact ⟨i, hi_dist⟩
    let i₀ : I := WellFounded.min wellFounded_lt T hT_ne
    have hi₀_mem : i₀ ∈ T := WellFounded.min_mem wellFounded_lt T hT_ne
    have hi₀_dist : dist x (d i₀) < (n + 1 : ℝ)⁻¹ := hi₀_mem
    have hk_ex : ∃ k : ℕ, dist x (d i₀) < a n k := by
      let δ : ℝ := (n + 1 : ℝ)⁻¹ - dist x (d i₀)
      have hδ : 0 < δ := sub_pos.mpr hi₀_dist
      have hratio_pos : 0 < δ * (n + 1 : ℝ) := by positivity
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hratio_pos (by norm_num : (2 : ℝ)⁻¹ < 1)
      refine ⟨k, ?_⟩
      have h2k : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ k :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)
      have hk1 : (2 : ℝ)⁻¹ ^ (k + 1) < δ * (n + 1 : ℝ) := h2k.trans_lt hk
      have hk2 : (n + 1 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (k + 1) < δ := by
        calc
          (n + 1 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (k + 1) < (n + 1 : ℝ)⁻¹ * (δ * (n + 1 : ℝ)) :=
            mul_lt_mul_of_pos_left hk1 (by positivity)
          _ = δ := by field_simp
      change dist x (d i₀) < (n + 1 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹ ^ (k + 1))
      linarith [show (n + 1 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹ ^ (k + 1)) =
        (n + 1 : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (k + 1) by ring]
    obtain ⟨k, hk_ball⟩ := hk_ex
    have hx_not_cl : x ∉ closure (⋃ j < i₀, Metric.ball (d j) (a n (k + 1))) := by
      intro hcl
      let δ : ℝ := (n + 1 : ℝ)⁻¹ - a n (k + 1)
      have hδ : 0 < δ := sub_pos.mpr (ha_lt n (k + 1))
      rw [Metric.mem_closure_iff] at hcl
      obtain ⟨z, hz_mem, hz_dist⟩ := hcl δ hδ
      rw [Set.mem_iUnion₂] at hz_mem
      obtain ⟨j, hj_lt, hz_ball⟩ := hz_mem
      have hj_T : j ∈ T := by
        change dist x (d j) < (n + 1 : ℝ)⁻¹
        calc
          dist x (d j) ≤ dist x z + dist z (d j) := dist_triangle x z (d j)
          _ < δ + a n (k + 1) := add_lt_add hz_dist hz_ball
          _ = (n + 1 : ℝ)⁻¹ := by ring
      exact WellFounded.not_lt_min wellFounded_lt T hj_T hj_lt
    have hxU : x ∈ U n k i₀ := ⟨hk_ball, hx_not_cl⟩
    have hi₀_in : i₀ ∈ I₀ n k := by
      by_contra hi₀_not
      apply hxS
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨i₀, hi₀_not, hxU⟩⟩⟩
    refine ⟨i₀, Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, hi₀_in⟩⟩, ?_⟩
    exact (hk_ball.trans (ha_lt n k)).trans hn'
  have hS_sep : SeparableSpace S := by
    let P := {p : J × ℕ // (Metric.ball (d p.1.1) (p.2 + 1 : ℝ)⁻¹ ∩ S).Nonempty}
    have hJ_sub : Countable J := hJ_cnt.to_subtype
    let _ : Countable J := hJ_sub
    have hP_cnt : Countable P := inferInstance
    let f : P → S := fun p ↦ ⟨p.2.some, p.2.some_mem.2⟩
    let D_S : Set S := Set.range f
    refine TopologicalSpace.SeparableSpace.mk ⟨D_S, Set.countable_range f, ?_⟩
    rw [Metric.dense_iff]
    intro y ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    have hm' : (m + 1 : ℝ)⁻¹ < ε / 2 := by simpa using hm
    obtain ⟨i, hiJ, hdi⟩ := hd_approx y.1 y.2 (m + 1 : ℝ)⁻¹ (by positivity)
    have hne : (Metric.ball (d i) (m + 1 : ℝ)⁻¹ ∩ S).Nonempty := ⟨y.1, by simpa using hdi, y.2⟩
    let p : P := ⟨(⟨i, hiJ⟩, m), hne⟩
    refine ⟨f p, ?_, ⟨p, rfl⟩⟩
    have hp_mem : (f p).1 ∈ Metric.ball (d i) (m + 1 : ℝ)⁻¹ := hne.some_mem.1
    rw [Metric.mem_ball]; change dist (f p).1 y.1 < ε
    calc
      dist (f p).1 y.1 ≤ dist (f p).1 (d i) + dist (d i) y.1 := dist_triangle _ _ _
      _ < (m + 1 : ℝ)⁻¹ + (m + 1 : ℝ)⁻¹ := by
        rw [Metric.mem_ball] at hp_mem; rw [dist_comm (d i) y.1]; exact add_lt_add hp_mem hdi
      _ < ε / 2 + ε / 2 := add_lt_add hm' hm'
      _ = ε := add_halves ε
  exact ⟨N, S, disjoint_compl_right, Set.union_compl_self N, hN_open, hS_closed, hN_null, hS_sep⟩

/-- **Theorem (vi)** (`main.tex:94-107`): if a metric space `X` contains a dense subset `D` whose
cardinality has measure zero, then decomposition `(*)` exists for every $\sigma$-finite Borel
measure `μ` vanishing on all singletons. -/
theorem theorem_vi {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (D : Set X) (hD_dense : Dense D) (hD_zero : CardinalHasMeasureZero (#D))
    (μ : Measure X) [SigmaFinite μ] (hsingle : ∀ x : X, μ {x} = 0) :
    HasMeasureCategoryDecomposition μ := by
  obtain ⟨N, S, _, hNS_cov, _, hS_closed, hN_null, hS_sep⟩ :=
    marczewski_sikorski_1947_decomposition D hD_dense hD_zero μ
  let ν : Measure S := subtypeMeasure μ hS_closed.measurableSet
  have : SigmaFinite ν := subtypeMeasure_sigmaFinite μ hS_closed.measurableSet
  have hν_single : ∀ s : S, ν {s} = 0 := by
    intro s
    rw [subtypeMeasure_apply μ hS_closed.measurableSet (MeasurableSet.singleton s),
      Set.image_singleton]
    exact hsingle s.1
  have hS_decomp : HasMeasureCategoryDecomposition ν := @theorem_v S _ hS_sep _ _ ν _ hν_single
  obtain ⟨H₀, K₀, _, hH₀K₀_cov, hH₀_gδ, _, hH₀_null, hK₀_meagre⟩ :=
    hasMeasureCategoryDecomposition_iff_exists_disjoint_isGδ_isFSigma.mp hS_decomp
  let H : Set X := N ∪ Subtype.val '' H₀
  let K : Set X := Subtype.val '' K₀
  refine ⟨H, K, ?_, ?_, isMeagre_subtype_image hK₀_meagre⟩
  · ext x
    simp only [H, K, Set.mem_union, Set.mem_univ, iff_true]
    by_cases hxN : x ∈ N
    · exact Or.inl (Or.inl hxN)
    · have hxS : x ∈ S := by
        have hx_univ : x ∈ N ∪ S := hNS_cov ▸ Set.mem_univ x
        exact hx_univ.resolve_left hxN
      have hx_cov : (⟨x, hxS⟩ : S) ∈ H₀ ∪ K₀ := hH₀K₀_cov ▸ Set.mem_univ _
      rcases hx_cov with hxH₀ | hxK₀
      · exact Or.inl (Or.inr ⟨⟨x, hxS⟩, hxH₀, rfl⟩)
      · exact Or.inr ⟨⟨x, hxS⟩, hxK₀, rfl⟩
  · have hH₀_img_null : μ (Subtype.val '' H₀) = 0 := by
      rwa [← subtypeMeasure_apply μ hS_closed.measurableSet hH₀_gδ.measurableSet]
    exact le_antisymm ((measure_union_le N (Subtype.val '' H₀)).trans
      (by simp [hN_null, hH₀_img_null])) zero_le

/-- **Theorem (vi) below the first weakly inaccessible cardinal** (`main.tex:35, 90, 94`):
if a metric space `X` has a dense subset `D` such that no cardinal `κ ≤ #D` is weakly
inaccessible, then every $\sigma$-finite Borel measure vanishing on singletons admits
decomposition `(*)`. -/
theorem theorem_vi_below_weakly_inaccessible {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (D : Set X) (hD_dense : Dense D)
    (hD_inacc : ∀ κ ≤ #D, ¬ IsWeaklyInaccessible κ)
    (μ : Measure X) [SigmaFinite μ] (hsingle : ∀ x : X, μ {x} = 0) :
    HasMeasureCategoryDecomposition μ :=
  theorem_vi D hD_dense (ulam_cardinalHasMeasureZero_of_forall_le_not_isWeaklyInaccessible hD_inacc)
    μ hsingle

/-! ### Sharpness Counterexample and Atomic-Support Extension (`main.tex:109, 111`) -/

/-- Counterexample (`main.tex:109`): in Theorem `(vi)`, $\sigma$-finiteness cannot be weakened to
property `($\delta$)`. On a discrete metric space of cardinality `ℵ₁` (whose cardinality has
measure zero), the Borel measure assigning `0` to countable sets and `∞` to uncountable sets
vanishes on singletons and has property `($\delta$)`, yet is neither $\sigma$-finite nor admits
decomposition `(*)`. -/
theorem counterexample_vi_not_sigmaFinite :
    ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : Measure X),
      CardinalHasMeasureZero (#X) ∧ (∀ x : X, μ {x} = 0) ∧ HasPropertyDelta μ ∧
        ¬ SigmaFinite μ ∧ ¬ HasMeasureCategoryDecomposition μ := by
  classical
  let X := (Cardinal.aleph 1).ord.ToType
  have hXcard : #X = ℵ₁ := by simp [X]
  let mX : MetricSpace X := {
    dist := fun x y ↦ if x = y then 0 else 1
    dist_self := fun x ↦ by simp
    dist_comm := fun x y ↦ by
      by_cases h : x = y
      · subst h; simp
      · have h' : y ≠ x := fun hy ↦ h hy.symm
        simp [h, h']
    dist_triangle := fun x y z ↦ by
      by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
    eq_of_dist_eq_zero := fun {x y} h ↦ by
      by_contra hne
      simp [hne] at h
    edist_dist := fun x y ↦ by
      by_cases h : x = y <;> simp [h]
  }
  let msX : MeasurableSpace X := borel X
  let _ : MetricSpace X := mX
  let _ : MeasurableSpace X := msX
  have hdisc : DiscreteTopology X := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x; rw [Metric.isOpen_iff]
    intro y hy
    rcases hy with rfl
    refine ⟨1 / 2, by norm_num, fun z hz ↦ ?_⟩
    by_contra hzx
    have hzx' : z ≠ y := hzx
    have hd : dist z y = 1 := by
      change (if z = y then (0 : ℝ) else 1) = 1; exact ite_eq_right_iff.mpr fun h ↦ absurd h hzx'
    rw [Metric.mem_ball, hd] at hz; linarith
  let _ : DiscreteTopology X := hdisc
  have hborel : BorelSpace X := ⟨rfl⟩
  let _ : BorelSpace X := hborel
  have hmeas_all : ∀ s : Set X, MeasurableSet s := fun s ↦ (isOpen_discrete s).measurableSet
  let μ : Measure X := Measure.ofMeasurable (fun s _ ↦ if s.Countable then 0 else ⊤) (by simp)
    (fun f _ hdisj ↦ by
      by_cases hcnt : ∀ n : ℕ, (f n).Countable
      · have hun : (⋃ n : ℕ, f n).Countable := Set.countable_iUnion hcnt
        simp [hun, hcnt]
      · push Not at hcnt
        obtain ⟨n, hn⟩ := hcnt
        have hun : ¬ (⋃ n : ℕ, f n).Countable := fun h ↦
          hn (h.mono (Set.subset_iUnion f n))
        let g : ℕ → ℝ≥0∞ := fun k ↦ if (f k).Countable then 0 else ⊤
        have htop_le : ⊤ ≤ ∑' k : ℕ, g k := by
          calc
            ⊤ = g n := by simp [g, hn]
            _ ≤ ∑' k : ℕ, g k := le_tsum g n
        simp [hun, le_antisymm le_top htop_le, g])
  have hμ_apply : ∀ s : Set X, μ s = if s.Countable then 0 else ⊤ := fun s ↦
    Measure.ofMeasurable_apply s (hmeas_all s)
  have hX_zero : CardinalHasMeasureZero (#X) := by
    apply ulam_cardinalHasMeasureZero_of_forall_le_not_isWeaklyInaccessible
    intro κ hκ ⟨h0κ, _, hlim⟩
    have hκ_le : κ ≤ ℵ₁ := hXcard ▸ hκ
    rcases lt_or_eq_of_le hκ_le with hlt | rfl
    · have hle0 : κ ≤ ℵ₀ := Cardinal.lt_aleph_one_iff.mp hlt
      exact (h0κ.not_ge hle0)
    · have hcov : ℵ₀ ⋖ ℵ₁ := ⟨Cardinal.aleph0_lt_aleph_one, fun c hc1 hc2 ↦
        (Cardinal.lt_aleph_one_iff.mp hc2).not_gt hc1⟩
      exact (Order.not_isSuccPrelimit_iff.mpr ⟨ℵ₀, hcov⟩) hlim.isSuccPrelimit
  have hsingle : ∀ x : X, μ {x} = 0 := fun x ↦ by simp [hμ_apply]
  have hdelta : HasPropertyDelta μ := fun s _ ↦
    ⟨s, Subset.rfl, (isOpen_discrete s).isGδ, rfl⟩
  have hX_uncountable : ¬ (Set.univ : Set X).Countable := by
    intro hcnt
    have hle0 : #X ≤ ℵ₀ := by simpa using Cardinal.le_aleph0_iff_set_countable.mpr hcnt
    exact (Cardinal.aleph0_lt_aleph_one.not_ge (hXcard ▸ hle0))
  have hnot_sf : ¬ SigmaFinite μ := by
    intro hsf
    let B := spanningSets μ
    have hB_cnt : ∀ n : ℕ, (B n).Countable := by
      intro n
      by_contra hunc
      have htop : μ (B n) = ⊤ := by simp [hμ_apply, hunc]
      exact (measure_spanningSets_lt_top μ n).ne htop
    have huniv_cnt : (Set.univ : Set X).Countable := by
      rw [← iUnion_spanningSets μ]; exact Set.countable_iUnion hB_cnt
    exact hX_uncountable huniv_cnt
  have hnot_dec : ¬ HasMeasureCategoryDecomposition μ := by
    rintro ⟨H, K, hcov, hH0, hK_meagre⟩
    have hK_empty : K = ∅ := by
      rw [isMeagre_iff_countable_union_isNowhereDense] at hK_meagre
      obtain ⟨F, hF_nd, _, hKF⟩ := hK_meagre
      have hF_empty : ∀ s ∈ F, s = (∅ : Set X) := fun s hs ↦ by
        have h1 : interior (closure s) = ∅ := hF_nd s hs
        have hcl : closure s = s := (isClosed_discrete s).closure_eq
        have hint : interior s = s := (isOpen_discrete s).interior_eq
        simpa [hcl, hint] using h1
      rw [← Set.subset_empty_iff]
      intro x hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp (hKF hx)
      rw [hF_empty s hs] at hxs; exact hxs
    have hH_univ : H = Set.univ := by simpa [hK_empty] using hcov
    have hH_top : μ H = ⊤ := by simp [hH_univ, hμ_apply, hX_uncountable]
    rw [hH0] at hH_top; exact ENNReal.zero_ne_top hH_top
  exact ⟨X, mX, msX, hborel, μ, hX_zero, hsingle, hdelta, hnot_sf, hnot_dec⟩


/-- Extension of Theorem `(vi)` (`main.tex:111`): the null-singleton hypothesis `μ {x} = 0` may
be omitted provided no point of positive measure `{x | 0 < μ {x}}` is isolated in `X`. -/
theorem theorem_vi_of_no_isolated_atomic_support {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (D : Set X) (hD_dense : Dense D) (hD_zero : CardinalHasMeasureZero (#D))
    (μ : Measure X) [SigmaFinite μ] (hnoiso : ∀ x : X, 0 < μ {x} → ¬ IsOpen ({x} : Set X)) :
    HasMeasureCategoryDecomposition μ := by
  let X₀ : Set X := {x : X | 0 < μ {x}}
  have hX₀_cnt : X₀.Countable := sigmaFinite_countable_support_pos μ
  have hX₀_meagre : IsMeagre X₀ := by
    have hcov : X₀ = ⋃ x : X₀, ({x.1} : Set X) := by
      ext y; simp only [Set.mem_iUnion, Set.mem_singleton_iff]; exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩,
        fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
    rw [hcov]
    let _ : Countable X₀ := hX₀_cnt.to_subtype
    refine isMeagre_iUnion fun x ↦ IsNowhereDense.isMeagre ?_
    change interior (closure ({x.1} : Set X)) = ∅; rw [isClosed_singleton.closure_eq]
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hy_sing : y = x.1 := interior_subset hy
    have hopen : IsOpen ({x.1} : Set X) := by
      have h_eq : ({x.1} : Set X) = interior ({x.1} : Set X) :=
        Set.Subset.antisymm (by rintro z rfl; exact hy_sing ▸ hy) interior_subset
      rw [h_eq]; exact isOpen_interior
    exact hnoiso x.1 x.2 hopen
  let Y : Set X := X₀ᶜ
  have hY_meas : MeasurableSet Y := hX₀_cnt.measurableSet.compl
  let ν : Measure Y := subtypeMeasure μ hY_meas
  let _ : SigmaFinite ν := subtypeMeasure_sigmaFinite μ hY_meas
  have hν_single : ∀ y : Y, ν {y} = 0 := fun y ↦ by
    rw [subtypeMeasure_apply μ hY_meas (MeasurableSet.singleton y), Set.image_singleton]
    exact le_antisymm (not_lt.mp y.2) zero_le
  let P := {p : D × ℕ // (Metric.ball p.1.1 (p.2 + 1 : ℝ)⁻¹ ∩ Y).Nonempty}
  let g : P → Y := fun p ↦ ⟨p.2.some, p.2.some_mem.2⟩
  let D' : Set Y := Set.range g
  have hD'_dense : Dense D' := by
    rw [Metric.dense_iff]
    intro y ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    have hm' : (m + 1 : ℝ)⁻¹ < ε / 2 := by simpa using hm
    obtain ⟨d, hd_mem, hd_dist⟩ :=
      hD_dense.exists_dist_lt y.1 (by positivity : (0 : ℝ) < (m + 1 : ℝ)⁻¹)
    have hne : (Metric.ball d (m + 1 : ℝ)⁻¹ ∩ Y).Nonempty := ⟨y.1, by simpa using hd_dist, y.2⟩
    let p : P := ⟨(⟨d, hd_mem⟩, m), hne⟩
    refine ⟨g p, ?_, ⟨p, rfl⟩⟩
    have hp_mem : (g p).1 ∈ Metric.ball d (m + 1 : ℝ)⁻¹ := hne.some_mem.1
    rw [Metric.mem_ball]; change dist (g p).1 y.1 < ε
    calc
      dist (g p).1 y.1 ≤ dist (g p).1 d + dist d y.1 := dist_triangle _ _ _
      _ < (m + 1 : ℝ)⁻¹ + (m + 1 : ℝ)⁻¹ := by
        rw [Metric.mem_ball] at hp_mem; rw [dist_comm d y.1]; exact add_lt_add hp_mem hd_dist
      _ < ε / 2 + ε / 2 := add_lt_add hm' hm'
      _ = ε := add_halves ε
  have hD'_zero : CardinalHasMeasureZero (#D') := by
    apply cardinalHasMeasureZero_mono _ (cardinalHasMeasureZero_mul_aleph0 hD_zero)
    have hle1 : #D' ≤ #P := Cardinal.mk_range_le
    have hle2 : #P ≤ #(D × ℕ) := Cardinal.mk_subtype_le _
    have hle3 : #(D × ℕ) = #D * ℵ₀ := by simp [Cardinal.mk_prod]
    exact hle1.trans (hle2.trans_eq hle3)
  have hY_decomp : HasMeasureCategoryDecomposition ν :=
    theorem_vi D' hD'_dense hD'_zero ν hν_single
  obtain ⟨H₀, K₀, _, hH₀K₀_cov, hH₀_gδ, _, hH₀_null, hK₀_meagre⟩ :=
    hasMeasureCategoryDecomposition_iff_exists_disjoint_isGδ_isFSigma.mp hY_decomp
  let H : Set X := Subtype.val '' H₀
  let K : Set X := Subtype.val '' K₀ ∪ X₀
  refine ⟨H, K, ?_, ?_, (isMeagre_subtype_image hK₀_meagre).union hX₀_meagre⟩
  · ext x
    simp only [H, K, Set.mem_union, Set.mem_univ, iff_true]
    by_cases hx0 : x ∈ X₀
    · exact Or.inr (Or.inr hx0)
    · have hxY : x ∈ Y := hx0
      have hx_cov : (⟨x, hxY⟩ : Y) ∈ H₀ ∪ K₀ := hH₀K₀_cov ▸ Set.mem_univ _
      rcases hx_cov with hxH₀ | hxK₀
      · exact Or.inl ⟨⟨x, hxY⟩, hxH₀, rfl⟩
      · exact Or.inr (Or.inl ⟨⟨x, hxY⟩, hxK₀, rfl⟩)
  · rwa [← subtypeMeasure_apply μ hY_meas hH₀_gδ.measurableSet]

/-- Corollary of `theorem_vi_of_no_isolated_atomic_support` (`main.tex:111`): if `X` is dense in
itself (`∀ x : X, ¬ IsOpen ({x} : Set X)`), decomposition `(*)` exists without assuming `μ`
vanishes on singletons. -/
theorem theorem_vi_of_no_isolated_points {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (D : Set X) (hD_dense : Dense D) (hD_zero : CardinalHasMeasureZero (#D))
    (μ : Measure X) [SigmaFinite μ] (hnoiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    HasMeasureCategoryDecomposition μ :=
  theorem_vi_of_no_isolated_atomic_support D hD_dense hD_zero μ fun x _ ↦ hnoiso x


private lemma isGδ_dense_compl_isMeagre {X₀ : Type*} [TopologicalSpace X₀] {S : Set X₀}
    (hSG : IsGδ S) (hSd : Dense S) : IsMeagre Sᶜ := by
  rw [isGδ_iff_eq_iInter_nat] at hSG
  obtain ⟨U, hUo, _, rfl⟩ := hSG
  rw [Set.compl_iInter]
  refine isMeagre_iUnion fun n ↦ IsNowhereDense.isMeagre ?_
  have hUn_dense : Dense (U n) := hSd.mono (Set.iInter_subset U n)
  have hUn_int_empty : interior (U n)ᶜ = ∅ := by
    rw [interior_compl, hUn_dense.closure_eq, compl_univ]
  change interior (closure (U n)ᶜ) = ∅; rw [(hUo n).isClosed_compl.closure_eq, hUn_int_empty]

/-! ### Theorem (vii) and Continuity Outside a Meagre Set / Baire Property -/

/-- **Theorem (vii)** (`main.tex:115-125`): if `μ` is a Borel measure in `X` such that every
countable subset is contained in a $G_\delta$ set of `μ`-measure `0`, then for every continuous
mapping `f : X₀ → X` from a separable topological space `X₀`, there exists `S ⊆ X₀` with
`μ (f '' S) = 0` and `Sᶜ` meagre in `X₀` (indeed `S` can be chosen dense and $G_\delta$). -/
theorem theorem_vii_mappings {X X₀ : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X)
    (hcov : ∀ D : Set X, D.Countable → ∃ H : Set X, D ⊆ H ∧ IsGδ H ∧ μ H = 0)
    [TopologicalSpace X₀] [SeparableSpace X₀] {f : X₀ → X} (hf : Continuous f) :
    ∃ S : Set X₀, IsGδ S ∧ μ (f '' S) = 0 ∧ IsMeagre Sᶜ := by
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense X₀
  obtain ⟨H, hfD₀_H, hHG, hH0⟩ := hcov (f '' D₀) (hD₀_cnt.image f)
  let S : Set X₀ := f ⁻¹' H
  have hSG : IsGδ S := hHG.preimage hf
  have hSD : D₀ ⊆ S := Set.image_subset_iff.mp hfD₀_H
  have hSd : Dense S := hD₀_dense.mono hSD
  have hS_null : μ (f '' S) = 0 :=
    le_antisymm ((measure_mono (Set.image_preimage_subset f H)).trans hH0.le) zero_le
  exact ⟨S, hSG, hS_null, isGδ_dense_compl_isMeagre hSG hSd⟩

/-- Generalization of Theorem `(vii)` (`main.tex:127`, first sentence): continuity of `f` on all
of `X₀` can be relaxed to continuity on `Kᶜ` for a meagre set `K`, provided the comeagre
subspace `↥Kᶜ` is separable. -/
theorem theorem_vii_mappings_continuousOn_compl_meagre {X X₀ : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X)
    (hcov : ∀ D : Set X, D.Countable → ∃ H : Set X, D ⊆ H ∧ IsGδ H ∧ μ H = 0)
    [TopologicalSpace X₀] {K : Set X₀} (hK : IsMeagre K) [SeparableSpace (↥Kᶜ)]
    {f : X₀ → X} (hf : ContinuousOn f Kᶜ) :
    ∃ S : Set X₀, μ (f '' S) = 0 ∧ IsMeagre Sᶜ := by
  have hf_sub : Continuous (Kᶜ.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  obtain ⟨S₀, _, hS₀_null, hS₀_meagre⟩ := theorem_vii_mappings μ hcov hf_sub
  let S : Set X₀ := Subtype.val '' S₀
  have h_img : f '' S = (Kᶜ.domRestrict f) '' S₀ := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hxS₀, rfl⟩, rfl⟩
      exact ⟨x, hxS₀, rfl⟩
    · rintro ⟨x, hxS₀, rfl⟩
      exact ⟨x.1, ⟨x, hxS₀, rfl⟩, rfl⟩
  have hS_null : μ (f '' S) = 0 := h_img ▸ hS₀_null
  have hS_compl : Sᶜ = K ∪ Subtype.val '' S₀ᶜ := by
    ext x; simp only [S, Set.mem_compl_iff, Set.mem_image, Subtype.exists, Set.mem_union]
    constructor
    · intro hxS
      by_cases hxK : x ∈ K
      · exact Or.inl hxK
      · exact Or.inr ⟨x, hxK, fun hxS₀ ↦ hxS ⟨x, hxK, hxS₀, rfl⟩, rfl⟩
    · rintro (hxK | ⟨y, hyK, hyS₀, rfl⟩)
      · rintro ⟨y, hyK, _, rfl⟩
        exact hyK hxK
      · rintro ⟨z, hzK, hzS₀, hzx⟩
        subst hzx; exact hyS₀ hzS₀
  have hS_meagre : IsMeagre Sᶜ := by
    rw [hS_compl]; exact hK.union (isMeagre_subtype_image hS₀_meagre)
  exact ⟨S, hS_null, hS_meagre⟩

/-- Specialization of `theorem_vii_mappings_continuousOn_compl_meagre` (`main.tex:127`) to a
second-countable domain `X₀`, where every subspace `↥Kᶜ` is automatically separable. -/
theorem theorem_vii_mappings_secondCountable_continuousOn_compl_meagre {X X₀ : Type*}
    [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    (hcov : ∀ D : Set X, D.Countable → ∃ H : Set X, D ⊆ H ∧ IsGδ H ∧ μ H = 0)
    [TopologicalSpace X₀] [SecondCountableTopology X₀] {K : Set X₀} (hK : IsMeagre K)
    {f : X₀ → X} (hf : ContinuousOn f Kᶜ) :
    ∃ S : Set X₀, μ (f '' S) = 0 ∧ IsMeagre Sᶜ :=
  theorem_vii_mappings_continuousOn_compl_meagre μ hcov hK hf

private lemma isMeagre_symmDiff_of_eventuallyEqSet {X₀ : Type*} [TopologicalSpace X₀]
    {s t : Set X₀} (h : s =ᵇ t) : IsMeagre (symmDiff s t) := by
  change (symmDiff s t)ᶜ ∈ residual X₀
  have h_eq : (symmDiff s t)ᶜ = {x : X₀ | x ∈ s ↔ x ∈ t} := by ext x; simp [symmDiff]; tauto
  rw [h_eq]; exact h

/-- If `X` is second-countable and `f : X₀ → X` has the property of Baire (every open set has
Baire-measurable preimage), then there exists a meagre set `K ⊆ X₀` such that `f` is continuous
on `Kᶜ` (Kuratowski [2], p. 306, cited at `main.tex:127`). -/
theorem exists_isMeagre_continuousOn_of_baireMeasurable {X₀ X : Type*} [TopologicalSpace X₀]
    [TopologicalSpace X] [SecondCountableTopology X] {f : X₀ → X}
    (hf : ∀ U : Set X, IsOpen U → BaireMeasurableSet (f ⁻¹' U)) :
    ∃ K : Set X₀, IsMeagre K ∧ ContinuousOn f Kᶜ := by
  obtain ⟨b, hb_cnt, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis X
  have hstep : ∀ U : b, ∃ V : Set X₀, IsOpen V ∧ (f ⁻¹' U.1) =ᵇ V := fun U ↦
    (BaireMeasurableSet.iff_residualEq_isOpen).mp (hf U.1 (hb_basis.isOpen U.2))
  choose V hVo hVb using hstep
  let K : Set X₀ := ⋃ U : b, symmDiff (f ⁻¹' U.1) (V U)
  have hb_sub_cnt : Countable b := hb_cnt.to_subtype
  let _ : Countable b := hb_sub_cnt
  have hK : IsMeagre K := isMeagre_iUnion fun U ↦ isMeagre_symmDiff_of_eventuallyEqSet (hVb U)
  refine ⟨K, hK, ?_⟩
  rw [continuousOn_iff_continuous_domRestrict, continuous_def]
  intro W hW
  let g : ↥Kᶜ → X := Kᶜ.domRestrict f
  change IsOpen (g ⁻¹' W); rw [isOpen_iff_forall_mem_open]
  intro x hxW
  have hfxW : f x.1 ∈ W := hxW
  obtain ⟨U₀, hU₀b, hfxU₀, hU₀W⟩ := hb_basis.isOpen_iff.mp hW (f x.1) hfxW
  let U : b := ⟨U₀, hU₀b⟩
  have hx_not_symm : x.1 ∉ symmDiff (f ⁻¹' U.1) (V U) := fun hxK ↦
    x.2 (Set.mem_iUnion.mpr ⟨U, hxK⟩)
  have hxV : x.1 ∈ V U := by
    by_contra hxnV
    exact hx_not_symm (Or.inl ⟨hfxU₀, hxnV⟩)
  refine ⟨Subtype.val ⁻¹' V U, ?_, (hVo U).preimage continuous_subtype_val, hxV⟩
  intro y hyV
  have hy_not_symm : y.1 ∉ symmDiff (f ⁻¹' U.1) (V U) := fun hyK ↦
    y.2 (Set.mem_iUnion.mpr ⟨U, hyK⟩)
  have hfyU : f y.1 ∈ U.1 := by
    by_contra hynU
    exact hy_not_symm (Or.inr ⟨hyV, hynU⟩)
  exact hU₀W hfyU

/-- Second part of the remark at `main.tex:127`: Theorem `(vii)` holds when `f : X₀ → X` possesses
the property of Baire and `X` is a separable metric space (for second-countable `X₀`, or more
generally whenever the comeagre set of continuity points `↥Kᶜ` is separable). -/
theorem theorem_vii_mappings_baireMeasurable {X X₀ : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] (μ : Measure X)
    (hcov : ∀ D : Set X, D.Countable → ∃ H : Set X, D ⊆ H ∧ IsGδ H ∧ μ H = 0)
    [TopologicalSpace X₀] [SecondCountableTopology X₀] {f : X₀ → X}
    (hf : ∀ U : Set X, IsOpen U → BaireMeasurableSet (f ⁻¹' U)) :
    ∃ S : Set X₀, μ (f '' S) = 0 ∧ IsMeagre Sᶜ := by
  obtain ⟨K, hK_meagre, hK_cont⟩ := exists_isMeagre_continuousOn_of_baireMeasurable hf
  exact theorem_vii_mappings_secondCountable_continuousOn_compl_meagre μ hcov hK_meagre hK_cont

/-! ### Theorem (viii) and Pushforward Counterexample (`main.tex:133-135`) -/

/-- **Theorem (viii)** (`main.tex:133-135`): if `ν` is a $\sigma$-finite measure on a measurable
space `X₀` and `f : X₀ → X` is measurable into a metric space `X` dense in itself and containing a
dense subset `D` whose cardinality has measure zero, then there exists a measurable set `S ⊆ X₀`
with `ν S = 0` and `f '' Sᶜ` meagre in `X`.

Note: Unlike the proof sketch in `main.tex:135` (which passes directly to `ν.map f`, see
`counterexample_viii_pushforward_not_sigmaFinite`), the proof passes to an equivalent finite
measure `ν₁` via `exists_finiteMeasure_equiv_null` before pushing forward so that `ν₁.map f` is
genuinely finite (hence $\sigma$-finite) and Theorem `(vi)` applies cleanly. -/
theorem theorem_viii {X₀ : Type*} [MeasurableSpace X₀] (ν : Measure X₀) [SigmaFinite ν]
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (hnoiso : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (D : Set X) (hD_dense : Dense D) (hD_zero : CardinalHasMeasureZero (#D))
    {f : X₀ → X} (hf : Measurable f) :
    ∃ S : Set X₀, MeasurableSet S ∧ ν S = 0 ∧ IsMeagre (f '' Sᶜ) := by
  obtain ⟨ν₁, hν₁_fin, hν₁_eq⟩ := exists_finiteMeasure_equiv_null ν
  let _ : IsFiniteMeasure ν₁ := hν₁_fin
  let μ : Measure X := ν₁.map f
  have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν₁ f
  let _ : IsFiniteMeasure μ := hμ_fin
  have hdecomp : HasMeasureCategoryDecomposition μ :=
    theorem_vi_of_no_isolated_points D hD_dense hD_zero μ hnoiso
  obtain ⟨H, K, _, hHK_cov, hHG, _, hH0, hKm⟩ :=
    hasMeasureCategoryDecomposition_iff_exists_disjoint_isGδ_isFSigma.mp hdecomp
  let S : Set X₀ := f ⁻¹' H
  refine ⟨S, hHG.measurableSet.preimage hf, ?_, ?_⟩
  · rw [← hν₁_eq S]
    simpa [μ, S, Measure.map_apply hf hHG.measurableSet] using hH0
  · refine hKm.mono ?_
    rintro _ ⟨x, hxS, rfl⟩
    have hxH : f x ∉ H := hxS
    have hx_univ : f x ∈ H ∪ K := hHK_cov ▸ Set.mem_univ (f x)
    exact hx_univ.resolve_left hxH

/-- Sharpness counterexample to the proof step at `main.tex:135`: under all hypotheses of
Theorem `(viii)`, the pushforward Borel measure `μ(X) = ν(f ⁻¹' X)` need not be $\sigma$-finite.
Concretely, for `ν = Measure.count.prod volume` on `ℕ × ℝ` and `f = Prod.snd : ℕ × ℝ → ℝ`,
`ν.map f` assigns `∞` to every Borel subset of `ℝ` of positive Lebesgue measure. -/
theorem counterexample_viii_pushforward_not_sigmaFinite :
    ∃ (X₀ : Type) (_ : MeasurableSpace X₀) (ν : Measure X₀) (_ : SigmaFinite ν)
      (f : X₀ → ℝ), Measurable f ∧ ¬ SigmaFinite (ν.map f) := by
  let X₀ := ℕ × ℝ
  let ν : Measure X₀ := Measure.count.prod (volume : Measure ℝ)
  refine ⟨X₀, inferInstance, ν, inferInstance, Prod.snd, measurable_snd, ?_⟩
  intro hsf
  let B : ℕ → Set ℝ := spanningSets (ν.map Prod.snd)
  have hB_vol0 : ∀ n : ℕ, volume (B n) = 0 := by
    intro n
    have hBm : MeasurableSet (B n) := measurableSet_spanningSets (ν.map Prod.snd) n
    have hlt : (ν.map Prod.snd) (B n) < ⊤ := measure_spanningSets_lt_top (ν.map Prod.snd) n
    have h_eq : (ν.map Prod.snd) (B n) = (⊤ : ℝ≥0∞) * volume (B n) := by
      rw [Measure.map_apply measurable_snd hBm]
      have hpre : Prod.snd ⁻¹' B n = (Set.univ : Set ℕ) ×ˢ B n := by ext p; simp
      rw [hpre, Measure.prod_prod]; simp [Measure.count_apply_infinite Set.infinite_univ]
    rw [h_eq] at hlt
    by_contra hpos
    have htop : (⊤ : ℝ≥0∞) * volume (B n) = ⊤ := ENNReal.top_mul hpos
    rw [htop] at hlt; exact (lt_irrefl (⊤ : ℝ≥0∞)) hlt
  have hvol_univ : volume (Set.univ : Set ℝ) = 0 := by
    rw [← iUnion_spanningSets (ν.map Prod.snd)]; exact measure_iUnion_null hB_vol0
  have hvol_pos : (0 : ℝ≥0∞) < volume (Set.univ : Set ℝ) := by simp
  rw [hvol_univ] at hvol_pos; exact lt_irrefl 0 hvol_pos


/-! ### Complete Boolean Algebras and Residual Quotient `Baire / Meagre` (`main.tex:162`) -/

section CompleteBA

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- For an open subset `U ⊆ StoneSpace B` (where `B` is complete), `closure U = clopen (sSup ...)`,
and hence `U =ᵇ clopen (sSup ...)`. -/
theorem closure_isOpen_eq_clopen {U : Set (StoneSpace B)} (hU : IsOpen U) :
    closure U = StoneSpace.clopen (sSup {b : B | StoneSpace.clopen b ⊆ U}) := by
  let S : Set B := {b : B | StoneSpace.clopen b ⊆ U}
  let a : B := sSup S
  apply Subset.antisymm
  · refine closure_minimal ?_ (StoneSpace.isClosed_clopen a)
    intro x hxU
    obtain ⟨b, hxb, hbU⟩ := (StoneSpace.isOpen_iff_exists_clopen.mp hU) x hxU
    exact StoneSpace.clopen_mono (le_sSup hbU) hxb
  · intro x hxa
    rw [_root_.mem_closure_iff]
    intro V hV hxV
    obtain ⟨c, hxc, hcV⟩ := (StoneSpace.isOpen_iff_exists_clopen.mp hV) x hxV
    have hne : a ⊓ c ≠ ⊥ := by
      intro hbot
      have hmem : x ∈ StoneSpace.clopen (a ⊓ c) := by rw [StoneSpace.clopen_inf]; exact ⟨hxa, hxc⟩
      rw [hbot, StoneSpace.clopen_bot] at hmem; exact hmem
    have hex : ∃ b ∈ S, b ⊓ c ≠ ⊥ := by
      by_contra hall
      push Not at hall
      have hle : a ≤ cᶜ := sSup_le fun b hbS ↦ (disjoint_iff.mpr (hall b hbS)).le_compl_right
      exact hne (le_bot_iff.mp ((inf_le_inf_right c hle).trans_eq compl_inf_eq_bot))
    obtain ⟨b, hbS, hbc⟩ := hex
    obtain ⟨y, hy⟩ := StoneSpace.nonempty_clopen_of_ne_bot hbc
    rw [StoneSpace.clopen_inf] at hy; exact ⟨y, hcV hy.2, hbS hy.1⟩

lemma isOpen_residualEq_closure {U : Set (StoneSpace B)} (hU : IsOpen U) :
    U =ᵇ StoneSpace.clopen (sSup {b : B | StoneSpace.clopen b ⊆ U}) := by
  rw [← closure_isOpen_eq_clopen hU]; exact (closure_residualEq hU.isLocallyClosed).symm

lemma clopen_residualEq_iff {a b : B} :
    (StoneSpace.clopen a : Set (StoneSpace B)) =ᵇ StoneSpace.clopen b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hm : IsMeagre (StoneSpace.clopen (a ∆ b)) := by
    change (StoneSpace.clopen (a ∆ b))ᶜ ∈ residual (StoneSpace B); rw [StoneSpace.clopen_symmDiff]
    have h_eq : (StoneSpace.clopen a ∆ StoneSpace.clopen b)ᶜ =
        {x : StoneSpace B | x ∈ StoneSpace.clopen a ↔ x ∈ StoneSpace.clopen b} := by
      ext x
      simp only [Set.mem_compl_iff, symmDiff_def, Set.mem_union, Set.mem_sdiff,
        StoneSpace.mem_clopen, Set.mem_ofPred_eq]
      cases x.toFun a <;> cases x.toFun b <;> decide
    rw [h_eq]; exact h
  have hemp : StoneSpace.clopen (a ∆ b) = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hc : (StoneSpace.clopen (a ∆ b))ᶜ ∈ residual (StoneSpace B) := hm
    have ho : IsOpen (StoneSpace.clopen (a ∆ b)) := StoneSpace.isOpen_clopen (a ∆ b)
    have hd : Dense (StoneSpace.clopen (a ∆ b))ᶜ := dense_of_mem_residual hc
    rw [dense_iff_inter_open] at hd
    obtain ⟨y, hy1, hy2⟩ := hd (StoneSpace.clopen (a ∆ b)) ho ⟨x, hx⟩
    exact hy2 hy1
  exact symmDiff_eq_bot.mp (StoneSpace.clopen_injective (hemp.trans StoneSpace.clopen_bot.symm))

/-- Unique representation `S =ᵇ clopen a` for every Baire-measurable subset `S ⊆ StoneSpace B`. -/
theorem exists_unique_clopen_residualEq {S : Set (StoneSpace B)} (hS : BaireMeasurableSet S) :
    ∃! a : B, S =ᵇ StoneSpace.clopen a := by
  obtain ⟨U, hUo, hSU⟩ := hS.residualEq_isOpen
  refine ⟨sSup {b : B | StoneSpace.clopen b ⊆ U}, hSU.trans (isOpen_residualEq_closure hUo),
    fun c hc ↦ ?_⟩
  exact clopen_residualEq_iff.mp (hc.symm.trans (hSU.trans (isOpen_residualEq_closure hUo)))

private noncomputable def stoneToAlg {S : Set (StoneSpace B)} (hS : BaireMeasurableSet S) : B :=
  Classical.choose (exists_unique_clopen_residualEq hS)

private lemma stoneToAlg_spec {S : Set (StoneSpace B)} (hS : BaireMeasurableSet S) :
    S =ᵇ StoneSpace.clopen (stoneToAlg hS) :=
  (Classical.choose_spec (exists_unique_clopen_residualEq hS)).1

private lemma stoneToAlg_unique {S : Set (StoneSpace B)} (hS : BaireMeasurableSet S) {a : B}
    (ha : S =ᵇ StoneSpace.clopen a) : stoneToAlg hS = a :=
  ((Classical.choose_spec (exists_unique_clopen_residualEq hS)).2 a ha).symm

private lemma stoneToAlg_clopen (a : B) :
    stoneToAlg (StoneSpace.isOpen_clopen a).baireMeasurableSet = a :=
  stoneToAlg_unique _ Filter.EventuallyEqSet.rfl

private lemma stoneToAlg_empty :
    stoneToAlg (isOpen_empty.baireMeasurableSet :
      BaireMeasurableSet (∅ : Set (StoneSpace B))) = ⊥ :=
  stoneToAlg_unique _ (by simp)

private lemma stoneToAlg_univ :
    stoneToAlg (isOpen_univ.baireMeasurableSet :
      BaireMeasurableSet (Set.univ : Set (StoneSpace B))) = ⊤ :=
  stoneToAlg_unique _ (by simp)

private lemma stoneToAlg_compl {S : Set (StoneSpace B)} (hS : BaireMeasurableSet S) :
    stoneToAlg hS.compl = (stoneToAlg hS)ᶜ := by
  refine stoneToAlg_unique _ ?_
  rw [StoneSpace.clopen_compl]; exact (stoneToAlg_spec hS).compl

private lemma stoneToAlg_union {S T : Set (StoneSpace B)} (hS : BaireMeasurableSet S)
    (hT : BaireMeasurableSet T) :
    stoneToAlg (hS.union hT) = stoneToAlg hS ⊔ stoneToAlg hT := by
  refine stoneToAlg_unique _ ?_
  rw [StoneSpace.clopen_sup]; exact (stoneToAlg_spec hS).union (stoneToAlg_spec hT)

private lemma stoneToAlg_inter {S T : Set (StoneSpace B)} (hS : BaireMeasurableSet S)
    (hT : BaireMeasurableSet T) :
    stoneToAlg (hS.inter hT) = stoneToAlg hS ⊓ stoneToAlg hT := by
  refine stoneToAlg_unique _ ?_
  rw [StoneSpace.clopen_inf]; exact (stoneToAlg_spec hS).inter (stoneToAlg_spec hT)

private lemma stoneToAlg_sdiff {S T : Set (StoneSpace B)} (hS : BaireMeasurableSet S)
    (hT : BaireMeasurableSet T) :
    stoneToAlg (hS.diff hT) = stoneToAlg hS \ stoneToAlg hT := by
  refine stoneToAlg_unique _ ?_
  rw [StoneSpace.clopen_sdiff]; exact (stoneToAlg_spec hS).diff (stoneToAlg_spec hT)

private lemma stoneToAlg_eq_bot_iff {S : Set (StoneSpace B)} (hS : BaireMeasurableSet S) :
    stoneToAlg hS = ⊥ ↔ IsMeagre S := by
  have hspec := stoneToAlg_spec hS
  constructor
  · intro hbot
    rw [hbot, StoneSpace.clopen_bot] at hspec; change Sᶜ ∈ residual (StoneSpace B)
    have h_eq : Sᶜ = {x : StoneSpace B | x ∈ S ↔ x ∈ (∅ : Set (StoneSpace B))} := by ext x; simp
    rw [h_eq]; exact hspec
  · intro hS_meagre
    refine stoneToAlg_unique hS ?_
    rw [StoneSpace.clopen_bot]
    have hres : Sᶜ ∈ residual (StoneSpace B) := hS_meagre
    have h_eq : {x : StoneSpace B | x ∈ S ↔ x ∈ (∅ : Set (StoneSpace B))} = Sᶜ := by ext x; simp
    change {x : StoneSpace B | x ∈ S ↔ x ∈ (∅ : Set (StoneSpace B))} ∈ residual (StoneSpace B)
    rw [h_eq]; exact hres

private lemma stoneToAlg_iUnion {f : ℕ → Set (StoneSpace B)}
    (hf : ∀ n : ℕ, BaireMeasurableSet (f n)) :
    stoneToAlg (BaireMeasurableSet.iUnion hf) = ⨆ n : ℕ, stoneToAlg (hf n) := by
  let a : ℕ → B := fun n ↦ stoneToAlg (hf n)
  let U : Set (StoneSpace B) := ⋃ n : ℕ, StoneSpace.clopen (a n)
  have hU_open : IsOpen U := isOpen_iUnion fun n ↦ StoneSpace.isOpen_clopen (a n)
  have h1 : (⋃ n : ℕ, f n) =ᵇ U :=
    Filter.EventuallyEqSet.countable_iUnion fun n ↦ stoneToAlg_spec (hf n)
  have h2 : U =ᵇ StoneSpace.clopen (sSup {b : B | StoneSpace.clopen b ⊆ U}) :=
    isOpen_residualEq_closure hU_open
  have h_sup_eq : sSup {b : B | StoneSpace.clopen b ⊆ U} = ⨆ n : ℕ, a n := by
    apply le_antisymm
    · refine sSup_le fun b hbU ↦ ?_
      by_contra hnot
      have hne : b \ ⨆ n : ℕ, a n ≠ ⊥ := mt sdiff_eq_bot_iff.mp hnot
      obtain ⟨x, hx⟩ := StoneSpace.nonempty_clopen_of_ne_bot hne
      rw [StoneSpace.clopen_sdiff] at hx
      have hxU : x ∈ U := hbU hx.1
      rw [Set.mem_iUnion] at hxU
      obtain ⟨n, hxn⟩ := hxU
      exact hx.2 (StoneSpace.clopen_mono (le_iSup a n) hxn)
    · refine iSup_le fun n ↦ le_sSup ?_
      exact Set.subset_iUnion (fun k ↦ StoneSpace.clopen (a k)) n
  rw [← h_sup_eq]; exact stoneToAlg_unique _ (h1.trans h2)

end CompleteBA

/-! ### Section 3 Borel Measure on Stone's Space (`main.tex:155-167`) -/

section StoneMeasureConstruction

private noncomputable def stoneBorelMeasure {X₀ : Type u} [MeasurableSpace X₀]
    (ν : Measure X₀) [IsLocalizable ν]
    [MeasurableSpace (StoneSpace (MeasureAlgebra ν))]
    [BorelSpace (StoneSpace (MeasureAlgebra ν))] :
    Measure (StoneSpace (MeasureAlgebra ν)) :=
  let _ : CompleteBooleanAlgebra (MeasureAlgebra ν) := IsLocalizable.completeBooleanAlgebra
  Measure.ofMeasurable
    (fun S hS ↦ (stoneToAlg (hS.baireMeasurableSet : BaireMeasurableSet S)).measure)
    (by simp [stoneToAlg_empty])
    (fun f hf hdisj ↦ by
      have hpair : Pairwise (Disjoint on fun n ↦ stoneToAlg (hf n).baireMeasurableSet) := by
        intro m n hmn
        dsimp only [Function.onFun]; rw [disjoint_iff, ← stoneToAlg_inter]
        have hinter : f m ∩ f n = ∅ := (hdisj hmn).inter_eq
        refine stoneToAlg_unique _ ?_
        simp [hinter]
      have hsup_eq : stoneToAlg (MeasurableSet.iUnion hf).baireMeasurableSet =
          MeasureAlgebra.cSup (fun n : ℕ ↦ stoneToAlg (hf n).baireMeasurableSet) := by
        rw [stoneToAlg_iUnion fun n ↦ (hf n).baireMeasurableSet]
        exact (isLUB_iSup).unique (MeasureAlgebra.isLUB_range_cSup _)
      rw [hsup_eq, MeasureAlgebra.measure_cSup_of_pairwise_disjoint hpair])

private lemma stoneBorelMeasure_apply {X₀ : Type u} [MeasurableSpace X₀]
    (ν : Measure X₀) [IsLocalizable ν]
    [MeasurableSpace (StoneSpace (MeasureAlgebra ν))]
    [BorelSpace (StoneSpace (MeasureAlgebra ν))]
    {S : Set (StoneSpace (MeasureAlgebra ν))} (hS : MeasurableSet S) :
    stoneBorelMeasure ν S =
      (let _ : CompleteBooleanAlgebra (MeasureAlgebra ν) := IsLocalizable.completeBooleanAlgebra
      stoneToAlg (hS.baireMeasurableSet : BaireMeasurableSet S)).measure := by
  let _ : CompleteBooleanAlgebra (MeasureAlgebra ν) := IsLocalizable.completeBooleanAlgebra
  unfold stoneBorelMeasure
  exact Measure.ofMeasurable_apply S hS

/-- **Section 3 Theorem (vii)** (`main.tex:155-167`, refined with Wecken's localizability
hypothesis): for every localizable measure `ν` on a measurable space `X₀`, there exists a
compact Hausdorff, normal, totally disconnected topological space `X`
(`StoneSpace (MeasureAlgebra ν)`) equipped with a Borel measure `μ` such that:
- `(a)` `μ` is almost isomorphic to `ν`;
- `(b)` `μ S = 0 ↔ IsMeagre S` for every subset `S : Set X`;
- `X` contains a dense subset of cardinality at most `#{A : Set X₀ // MeasurableSet A}`;
- if `MeasureAlgebra ν` is atomless, `μ {x} = 0` for every singleton (`main.tex:167`). -/
theorem stone_borel_measure_exists {X₀ : Type u} [MeasurableSpace X₀]
    (ν : Measure X₀) [IsLocalizable ν] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : NormalSpace X) (_ : TotallyDisconnectedSpace X)
      (μ : Measure X),
      AreAlmostIsomorphic μ ν ∧
      (∀ S : Set X, μ S = 0 ↔ IsMeagre S) ∧
      (∀ x y : X, x ≠ y → ∃ G : Set X, IsClopen G ∧ x ∈ G ∧ y ∉ G) ∧
      (∃ D : Set X, Dense D ∧ #D ≤ #{A : Set X₀ // MeasurableSet A}) ∧
      (BooleanAlgebra.IsAtomless (MeasureAlgebra ν) → ∀ x : X, μ {x} = 0) := by
  let _ : CompleteBooleanAlgebra (MeasureAlgebra ν) := IsLocalizable.completeBooleanAlgebra
  let X := StoneSpace (MeasureAlgebra ν)
  let msX : MeasurableSpace X := borel X
  let _ : MeasurableSpace X := msX
  let _ : BorelSpace X := ⟨rfl⟩
  let μ : Measure X := stoneBorelMeasure ν
  refine ⟨X, inferInstance, msX, ⟨rfl⟩, inferInstance, inferInstance, inferInstance, inferInstance,
    μ, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) `AreAlmostIsomorphic μ ν`
    have h_toAlg_congr : ∀ {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T),
        μ (S ∆ T) = 0 ↔ stoneToAlg hS.baireMeasurableSet = stoneToAlg hT.baireMeasurableSet := by
      intro S T hS hT
      rw [show μ (S ∆ T) = (stoneToAlg (hS.symmDiff hT).baireMeasurableSet).measure from
        stoneBorelMeasure_apply ν (hS.symmDiff hT)]
      have hsym : stoneToAlg (hS.symmDiff hT).baireMeasurableSet =
          stoneToAlg hS.baireMeasurableSet ∆ stoneToAlg hT.baireMeasurableSet := by
        refine stoneToAlg_unique _ ?_
        rw [StoneSpace.clopen_symmDiff]
        exact (stoneToAlg_spec hS.baireMeasurableSet).symmDiff
          (stoneToAlg_spec hT.baireMeasurableSet)
      rw [hsym, MeasureAlgebra.measure_eq_zero_iff, symmDiff_eq_bot]
    have h_toAlg_le : ∀ {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T),
        μ (S \ T) = 0 ↔ stoneToAlg hS.baireMeasurableSet ≤ stoneToAlg hT.baireMeasurableSet := by
      intro S T hS hT
      rw [show μ (S \ T) = (stoneToAlg (hS.diff hT).baireMeasurableSet).measure from
        stoneBorelMeasure_apply ν (hS.diff hT)]
      rw [stoneToAlg_sdiff hS.baireMeasurableSet hT.baireMeasurableSet,
        MeasureAlgebra.measure_eq_zero_iff, sdiff_eq_bot_iff]
    let toFun : MeasureAlgebra μ → MeasureAlgebra ν :=
      Quotient.lift (fun A : {A : Set X // MeasurableSet A} ↦ stoneToAlg A.2.baireMeasurableSet)
        fun A B h ↦ (h_toAlg_congr A.2 B.2).mp h
    let invFun : MeasureAlgebra ν → MeasureAlgebra μ := fun a ↦
      MeasureAlgebra.mk μ (StoneSpace.clopen a) (StoneSpace.isOpen_clopen a).measurableSet
    have hleft : LeftInverse invFun toFun := by
      intro q
      induction q using MeasureAlgebra.ind with
      | _ A hA =>
        change MeasureAlgebra.mk μ (StoneSpace.clopen (stoneToAlg hA.baireMeasurableSet))
            (StoneSpace.isOpen_clopen _).measurableSet = MeasureAlgebra.mk μ A hA
        rw [MeasureAlgebra.mk_eq_mk_iff,
          h_toAlg_congr (StoneSpace.isOpen_clopen _).measurableSet hA, stoneToAlg_clopen]
    have hright : RightInverse invFun toFun := by intro a; exact stoneToAlg_clopen a
    let e : MeasureAlgebra μ ≃o MeasureAlgebra ν := {
      toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {q₁ q₂} ↦ by
        induction q₁ using MeasureAlgebra.ind with
        | _ A hA =>
        induction q₂ using MeasureAlgebra.ind with
        | _ B hB =>
        exact (h_toAlg_le hA hB).symm
    }
    refine ⟨e, fun q ↦ ?_⟩
    induction q using MeasureAlgebra.ind with
    | _ A hA =>
      change (stoneToAlg hA.baireMeasurableSet).measure = (MeasureAlgebra.mk μ A hA).measure
      rw [MeasureAlgebra.measure_mk, stoneBorelMeasure_apply ν hA]
  · -- (b) `∀ S : Set X, μ S = 0 ↔ IsMeagre S`
    intro S
    constructor
    · intro hS0
      let T : Set X := toMeasurable μ S
      have hTm : MeasurableSet T := measurableSet_toMeasurable μ S
      have hT0 : μ T = 0 := by simpa [T] using hS0
      rw [stoneBorelMeasure_apply ν hTm, MeasureAlgebra.measure_eq_zero_iff,
        stoneToAlg_eq_bot_iff] at hT0
      exact hT0.mono (subset_toMeasurable μ S)
    · intro hSm
      obtain ⟨K, hSK, hKF, hKm⟩ := exists_isFSigma_superset_isMeagre hSm
      obtain ⟨F, hFc, rfl⟩ := hKF
      have hKm_meas : MeasurableSet (⋃ n : ℕ, F n) :=
        MeasurableSet.iUnion fun n ↦ (hFc n).measurableSet
      have hK0 : μ (⋃ n : ℕ, F n) = 0 := by
        rw [stoneBorelMeasure_apply ν hKm_meas, MeasureAlgebra.measure_eq_zero_iff,
          stoneToAlg_eq_bot_iff]
        exact hKm
      exact measure_mono_null hSK hK0
  · -- Footnote 18 separation
    intro x y hxy; exact StoneSpace.exists_isClopen_separating hxy
  · -- Dense subset of cardinality `≤ #{A : Set X₀ // MeasurableSet A}` (`main.tex:167`)
    let I := {a : MeasureAlgebra ν // a ≠ ⊥}
    let pt : I → X := fun a ↦ (StoneSpace.nonempty_clopen_of_ne_bot a.2).some
    let D : Set X := Set.range pt
    refine ⟨D, ?_, ?_⟩
    · rw [dense_iff_inter_open]
      intro U hU hUne
      obtain ⟨x, hxU⟩ := hUne
      obtain ⟨a, hxa, haU⟩ := (StoneSpace.isOpen_iff_exists_clopen.mp hU) x hxU
      have ha_ne : a ≠ ⊥ := by intro hbot; rw [hbot, StoneSpace.clopen_bot] at hxa; exact hxa
      let a' : I := ⟨a, ha_ne⟩
      refine ⟨pt a', haU (StoneSpace.nonempty_clopen_of_ne_bot ha_ne).some_mem, ⟨a', rfl⟩⟩
    · have hle1 : #D ≤ #I := Cardinal.mk_range_le
      have hle2 : #I ≤ #(MeasureAlgebra ν) := Cardinal.mk_subtype_le _
      have hle3 : #(MeasureAlgebra ν) ≤ #{A : Set X₀ // MeasurableSet A} :=
        Cardinal.mk_le_of_surjective (MeasureAlgebra.ofMeasurableSubtype_surjective ν)
      exact hle1.trans (hle2.trans hle3)
  · -- Atomless measure algebra implies vanishing on singletons (`main.tex:167`)
    intro hatomless x
    have hx_not_open : ¬ IsOpen ({x} : Set X) := by
      intro hopen
      obtain ⟨a, hxa, ha_sub⟩ := (StoneSpace.isOpen_iff_exists_clopen.mp hopen) x rfl
      have ha_pos : ⊥ < a := by
        rw [bot_lt_iff_ne_bot]
        intro hbot; rw [hbot, StoneSpace.clopen_bot] at hxa; exact hxa
      obtain ⟨b, hb_pos, hba⟩ := hatomless.exists_lt_lt a ha_pos
      have hb_ne : b ≠ ⊥ := hb_pos.ne'
      have hdiff_ne : a \ b ≠ ⊥ := mt sdiff_eq_bot_iff.mp hba.not_ge
      obtain ⟨y₁, hy₁⟩ := StoneSpace.nonempty_clopen_of_ne_bot hb_ne
      obtain ⟨y₂, hy₂⟩ := StoneSpace.nonempty_clopen_of_ne_bot hdiff_ne
      rw [StoneSpace.clopen_sdiff] at hy₂
      have hy₁_x : y₁ = x := ha_sub (StoneSpace.clopen_mono hba.le hy₁)
      have hy₂_x : y₂ = x := ha_sub hy₂.1
      subst hy₁_x; exact hy₂.2 (hy₂_x ▸ hy₁)
    have hx_nd : IsNowhereDense ({x} : Set X) := by
      change interior (closure ({x} : Set X)) = ∅; rw [isClosed_singleton.closure_eq]
      by_contra hne
      obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hyx : y = x := interior_subset hy
      have h_eq : ({x} : Set X) = interior ({x} : Set X) :=
        Subset.antisymm (by rintro z rfl; exact hyx ▸ hy) interior_subset
      exact hx_not_open (h_eq ▸ isOpen_interior)
    have hx_meagre : IsMeagre ({x} : Set X) := hx_nd.isMeagre
    -- Use property (b)
    have hx0 : μ ({x} : Set X) = 0 := by
      let _ : MeasurableSpace X := msX
      have hxm : MeasurableSet ({x} : Set X) := measurableSet_singleton x
      rw [stoneBorelMeasure_apply ν hxm, MeasureAlgebra.measure_eq_zero_iff,
        stoneToAlg_eq_bot_iff]
      exact hx_meagre
    exact hx0

/-- Specialization of `stone_borel_measure_exists` to $\sigma$-finite measures `ν`. -/
theorem stone_borel_measure_exists_of_sigmaFinite {X₀ : Type u} [MeasurableSpace X₀]
    (ν : Measure X₀) [SigmaFinite ν] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : NormalSpace X) (_ : TotallyDisconnectedSpace X)
      (μ : Measure X),
      AreAlmostIsomorphic μ ν ∧
      (∀ S : Set X, μ S = 0 ↔ IsMeagre S) ∧
      (∀ x y : X, x ≠ y → ∃ G : Set X, IsClopen G ∧ x ∈ G ∧ y ∉ G) ∧
      (∃ D : Set X, Dense D ∧ #D ≤ #{A : Set X₀ // MeasurableSet A}) ∧
      (BooleanAlgebra.IsAtomless (MeasureAlgebra ν) → ∀ x : X, μ {x} = 0) :=
  stone_borel_measure_exists ν

/-- Finite-measure specialization of `stone_borel_measure_exists` (`main.tex:44`). -/
theorem stone_borel_measure_exists_of_isFiniteMeasure {X₀ : Type u} [MeasurableSpace X₀]
    (ν : Measure X₀) [IsFiniteMeasure ν] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : NormalSpace X) (_ : TotallyDisconnectedSpace X)
      (μ : Measure X),
      IsFiniteMeasure μ ∧ AreAlmostIsomorphic μ ν ∧
      (∀ S : Set X, μ S = 0 ↔ IsMeagre S) ∧
      (∀ x y : X, x ≠ y → ∃ G : Set X, IsClopen G ∧ x ∈ G ∧ y ∉ G) ∧
      (∃ D : Set X, Dense D ∧ #D ≤ #{A : Set X₀ // MeasurableSet A}) ∧
      (BooleanAlgebra.IsAtomless (MeasureAlgebra ν) → ∀ x : X, μ {x} = 0) := by
  obtain ⟨X, tX, mX, bX, cX, t2X, nX, tdX, μ, ha, hb, hsep, hd, hatom⟩ :=
    stone_borel_measure_exists ν
  refine ⟨X, tX, mX, bX, cX, t2X, nX, tdX, μ, ⟨?_⟩, ha, hb, hsep, hd, hatom⟩
  obtain ⟨e, he⟩ := ha
  have htop : e ⊤ = ⊤ := OrderIso.map_top e
  have huniv : μ Set.univ = ν Set.univ := by
    calc
      μ Set.univ = (MeasureAlgebra.mk μ Set.univ MeasurableSet.univ).measure := by simp
      _ = (e (MeasureAlgebra.mk μ Set.univ MeasurableSet.univ)).measure := (he _).symm
      _ = (⊤ : MeasureAlgebra ν).measure := by simp [htop]
      _ = ν Set.univ := MeasureAlgebra.measure_top
  exact huniv ▸ measure_lt_top ν Set.univ

/-- Concrete non-vacuity witness for Section 3 (`main.tex:44, 155-167`): applying
`stone_borel_measure_exists_of_isFiniteMeasure` to Lebesgue measure restricted to `[0, 1]` yields
a compact Hausdorff, normal, totally disconnected space `X` carrying an atomless finite Borel
measure `μ` of total mass `1` vanishing on singletons and satisfying `μ S = 0 ↔ IsMeagre S`. -/
theorem stone_borel_measure_finite_witness :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : NormalSpace X) (_ : TotallyDisconnectedSpace X)
      (μ : Measure X),
      IsFiniteMeasure μ ∧ μ Set.univ = 1 ∧ (∀ x : X, μ {x} = 0) ∧
        (∀ S : Set X, μ S = 0 ↔ IsMeagre S) ∧
        AreAlmostIsomorphic μ ((volume : Measure ℝ).restrict (Icc 0 1)) := by
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)
  have hfin_ν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp)
  have hatomless_ν : MeasureTheory.IsAtomless ν :=
    MeasureTheory.IsAtomless.restrict measurableSet_Icc
  let _ : IsFiniteMeasure ν := hfin_ν
  have hatomless : BooleanAlgebra.IsAtomless (MeasureAlgebra ν) := inferInstance
  obtain ⟨X, tX, mX, bX, cX, t2X, nX, tdX, μ, hfin, ha, hb, _, _, hat⟩ :=
    stone_borel_measure_exists_of_isFiniteMeasure ν
  refine ⟨X, tX, mX, bX, cX, t2X, nX, tdX, μ, hfin, ?_, hat hatomless, hb, ha⟩
  obtain ⟨e, he⟩ := ha
  calc
    μ Set.univ = (MeasureAlgebra.mk μ Set.univ MeasurableSet.univ).measure := by simp
    _ = (e (MeasureAlgebra.mk μ Set.univ MeasurableSet.univ)).measure := (he _).symm
    _ = (⊤ : MeasureAlgebra ν).measure := by simp
    _ = ν Set.univ := MeasureAlgebra.measure_top
    _ = 1 := by simp [ν]

/-! ### Sharpness Counterexample: Necessity of Localizability (`main.tex:155, 162`) -/

/-- Counterexample showing that the completeness claim (`main.tex:162`, citing Wecken [12]) and
conclusion of Section 3 `(vii)` fail for non-localizable measures: for counting measure
`ν = Measure.count` on `(ℝ, MeasurableSpace.countableCocountable ℝ)` (which is semifinite, see
`MeasureTheory.isSemifinite_and_not_isLocalizable_count_countableCocountable_real`), there is NO
compact Hausdorff space `X` carrying a Borel measure `μ` satisfying both `(a)` `AreAlmostIsomorphic
μ ν` and `(b)` `∀ S : Set X, μ S = 0 ↔ IsMeagre S`. -/
theorem counterexample_section3_non_localizable :
    let m := MeasurableSpace.countableCocountable ℝ
    let ν : @Measure ℝ m := @Measure.count ℝ m
    @IsSemifinite ℝ m ν ∧ ¬ @IsLocalizable ℝ m ν ∧
      ¬ ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
          (_ : CompactSpace X) (_ : T2Space X) (μ : Measure X),
        @AreAlmostIsomorphic X ℝ _ m μ ν ∧ (∀ S : Set X, μ S = 0 ↔ IsMeagre S) := by
  dsimp only
  have hreal := MeasureTheory.isSemifinite_and_not_isLocalizable_count_countableCocountable_real
  refine ⟨hreal.1, hreal.2.2, ?_⟩
  rintro ⟨X, tX, msX, bX, cX, t2X, μ, ⟨e, _⟩, hb⟩
  have hbaire : BaireSpace X := inferInstance
  let _ : BaireSpace X := hbaire
  have heq_of_res : ∀ {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B),
      A =ᵇ B → MeasureAlgebra.mk μ A hA = MeasureAlgebra.mk μ B hB := by
    intro A B hA hB hres; rw [MeasureAlgebra.mk_eq_mk_iff, hb (A ∆ B)]
    change (A ∆ B)ᶜ ∈ residual X
    have h_eq : (A ∆ B)ᶜ = {x : X | x ∈ A ↔ x ∈ B} := by ext x; simp [symmDiff]; tauto
    rw [h_eq]; exact hres
  have hrep_open : ∀ a : MeasureAlgebra μ, ∃ (U : Set X) (hU : IsOpen U),
      MeasureAlgebra.mk μ U hU.measurableSet = a := by
    intro a
    induction a using MeasureAlgebra.ind with
    | _ A hA =>
      obtain ⟨U, hUo, hAU⟩ := hA.baireMeasurableSet.residualEq_isOpen
      exact ⟨U, hUo, heq_of_res hUo.measurableSet hA hAU.symm⟩
  have hcomplete : ∀ S : Set (MeasureAlgebra μ), ∃ u : MeasureAlgebra μ, IsLUB S u := by
    intro S
    have hstep : ∀ a : S, ∃ (U : Set X) (hU : IsOpen U),
        MeasureAlgebra.mk μ U hU.measurableSet = a.1 := fun a ↦ hrep_open a.1
    choose U hUo hUeq using hstep
    let W : Set X := ⋃ a : S, U a
    have hWo : IsOpen W := isOpen_iUnion hUo
    refine ⟨MeasureAlgebra.mk μ W hWo.measurableSet, ?_, ?_⟩
    · intro a haS
      have ha_eq : MeasureAlgebra.mk μ (U ⟨a, haS⟩) (hUo ⟨a, haS⟩).measurableSet = a :=
        hUeq ⟨a, haS⟩
      rw [← ha_eq, MeasureAlgebra.mk_le_mk_iff,
        sdiff_eq_empty.mpr (Set.subset_iUnion U ⟨a, haS⟩), measure_empty]
    · intro b hb_ub
      obtain ⟨V, hVo, hVb⟩ := hrep_open b
      let C : Set X := closure V
      have hCc : IsClosed C := isClosed_closure
      have hCV : C =ᵇ V := closure_residualEq hVo.isLocallyClosed
      have hb_eq : MeasureAlgebra.mk μ C hCc.measurableSet = b :=
        (heq_of_res hCc.measurableSet hVo.measurableSet hCV).trans hVb
      rw [← hb_eq, MeasureAlgebra.mk_le_mk_iff]
      have hsub : W ⊆ C := by
        rw [Set.iUnion_subset_iff]
        intro a
        have ha_le : MeasureAlgebra.mk μ (U a) (hUo a).measurableSet ≤
            MeasureAlgebra.mk μ C hCc.measurableSet := by
          rw [hUeq a, hb_eq]; exact hb_ub a.2
        rw [MeasureAlgebra.mk_le_mk_iff] at ha_le; rw [hb (U a \ C)] at ha_le
        have ho_diff : IsOpen (U a \ C) := (hUo a).sdiff hCc
        have hd : Dense (U a \ C)ᶜ := dense_of_mem_residual ha_le
        have hemp : U a \ C = ∅ := by
          by_contra hne
          obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
          rw [dense_iff_inter_open] at hd
          obtain ⟨y, hy1, hy2⟩ := hd (U a \ C) ho_diff ⟨x, hx⟩
          exact hy2 hy1
        exact Set.sdiff_eq_empty.mp hemp
      rw [sdiff_eq_empty.mpr hsub, measure_empty]
  let S₀ : Set (@MeasureAlgebra ℝ (MeasurableSpace.countableCocountable ℝ)
      (@Measure.count ℝ (MeasurableSpace.countableCocountable ℝ))) :=
    Set.range fun x : Set.Ici (0 : ℝ) ↦
      @MeasureAlgebra.mk ℝ (MeasurableSpace.countableCocountable ℝ)
        (@Measure.count ℝ (MeasurableSpace.countableCocountable ℝ)) {x.1}
        (MeasurableSpace.measurableSet_countableCocountable_of_countable
          (countable_singleton x.1))
  obtain ⟨u, hu⟩ := hcomplete (e.symm '' S₀)
  refine hreal.2.1 ⟨e u, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (e.symm_apply_le).mp (hu.1 ⟨_, ⟨x, rfl⟩, rfl⟩)
  · intro b hb_ub
    refine e.le_symm_apply.mp (hu.2 ?_)
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine e.le_symm_apply.mpr ?_
    rw [e.apply_symm_apply]; exact hb_ub ⟨x, rfl⟩

end StoneMeasureConstruction

/-! ### Non-Vacuity Witnesses -/

/-- Unconditional non-trivial witness for `CardinalHasMeasureZero` (`main.tex:88-90`): `ℵ₁`
(which strictly exceeds `ℵ₀`) has measure zero. -/
theorem witness_aleph1_hasMeasureZero :
    ℵ₀ < (ℵ₁ : Cardinal.{0}) ∧ CardinalHasMeasureZero (ℵ₁ : Cardinal.{0}) := by
  refine ⟨Cardinal.aleph0_lt_aleph_one, ?_⟩
  apply ulam_cardinalHasMeasureZero_of_forall_le_not_isWeaklyInaccessible
  intro κ hκ ⟨h0κ, _, hlim⟩
  rcases lt_or_eq_of_le hκ with hlt | rfl
  · exact h0κ.not_ge (Cardinal.lt_aleph_one_iff.mp hlt)
  · have hcov : (ℵ₀ : Cardinal.{0}) ⋖ ℵ₁ := ⟨Cardinal.aleph0_lt_aleph_one, fun c hc1 hc2 ↦
      (Cardinal.lt_aleph_one_iff.mp hc2).not_gt hc1⟩
    exact (Order.not_isSuccPrelimit_iff.mpr ⟨ℵ₀, hcov⟩) hlim.isSuccPrelimit

/-- Joint non-degenerate witness on `ℝ` (`volume`) and `EuclideanSpace ℝ (Fin 2)` (`μH[1]`)
simultaneously satisfying `HasMeasureCategoryDecomposition`, `HasPropertyDelta`, `theorem_i`,
`theorem_ii`, `theorem_iii`, `theorem_iv`, and `theorem_v`, with nontrivial measures (`≠ 0`) and
explicit nonempty disjoint $G_\delta$ / $F_\sigma$ sets. -/
theorem witness_metric_separable_decomp :
    HasMeasureCategoryDecomposition (volume : Measure ℝ) ∧
      HasPropertyDelta (volume : Measure ℝ) ∧
      (∃ H K : Set ℝ, Disjoint H K ∧ H ∪ K = Set.univ ∧ IsGδ H ∧ IsFSigma K ∧
        H.Nonempty ∧ K.Nonempty ∧ volume H = 0 ∧ IsMeagre K ∧ volume K ≠ 0) ∧
      (volume : Measure ℝ) ≠ 0 ∧
      HasMeasureCategoryDecomposition (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
  have hdecomp : HasMeasureCategoryDecomposition (volume : Measure ℝ) := theorem_v volume fun _ ↦
    Real.volume_singleton
  have hdelta : HasPropertyDelta (volume : Measure ℝ) := theorem_iv volume
  obtain ⟨H, K, hdisj, huniv, hHG, hKF, hH0, hKm⟩ :=
    hasMeasureCategoryDecomposition_iff_exists_disjoint_isGδ_isFSigma.mp hdecomp
  have hKne : K.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.union_empty] at huniv
    have h0 : (volume : Measure ℝ) Set.univ = 0 := huniv ▸ hH0
    simp at h0
  have hKpos : volume K ≠ 0 := by
    intro hK0
    have h0 : (volume : Measure ℝ) Set.univ = 0 := by
      rw [← huniv]; exact measure_union_null hH0 hK0
    simp at h0
  have hHne : H.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.empty_union] at huniv
    have hmeag_univ : IsMeagre (Set.univ : Set ℝ) := huniv ▸ hKm
    obtain ⟨x, hx⟩ := (dense_of_mem_residual hmeag_univ).nonempty
    exact hx trivial
  have hvol0 : (volume : Measure ℝ) ≠ 0 := fun h ↦ by
    have h1 : (volume : Measure ℝ) (Icc 0 1) = 1 := by simp
    simp [h] at h1
  have hH1_ne : (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
    intro h
    let p : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun v ↦ WithLp.toLp 2 ![v 0, 0]
    have hisom : Isometry p := Isometry.of_dist_eq fun x y ↦ by
      rw [EuclideanSpace.dist_eq, dist_eq_norm, Pi.norm_def]
      simp [p, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]
    have himg : (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) (p '' Set.univ) =
        (μH[1] : Measure (Fin 1 → ℝ)) Set.univ := by
      simpa using hisom.hausdorffMeasure_image (Or.inl zero_le_one) (Set.univ : Set (Fin 1 → ℝ))
    have hpi : (μH[1] : Measure (Fin 1 → ℝ)) Set.univ =
        (volume : Measure (Fin 1 → ℝ)) Set.univ := by
      have hcard : ((Fintype.card (Fin 1) : ℕ) : ℝ) = 1 := by simp
      rw [← hcard, MeasureTheory.hausdorffMeasure_pi_real]
    rw [h] at himg; simp only [FunLike.coe_zero, Pi.zero_apply] at himg; rw [← himg] at hpi
    have htop : (volume : Measure (Fin 1 → ℝ)) Set.univ = ⊤ := by
      change Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ)) Set.univ = ⊤; rw [Measure.pi_univ]
      simp
    exact ENNReal.zero_ne_top (hpi.trans htop)
  exact ⟨hdecomp, hdelta, ⟨H, K, hdisj, huniv, hHG, hKF, hHne, hKne, hH0, hKm, hKpos⟩,
    hvol0, theorem_iii_plane_linear, hH1_ne⟩

/-- Joint non-separable, non-degenerate witness for `marczewski_sikorski_1947_decomposition`,
`theorem_vi`, `theorem_vi_below_weakly_inaccessible`, `theorem_vi_of_no_isolated_atomic_support`,
and `theorem_vi_of_no_isolated_points`: constructs a genuinely non-separable metric space `X` of
density `ℵ₁` (using discrete `ℵ₁` times `ℝ`), having no isolated points, equipped with a nonzero
finite Borel measure `μ` vanishing on singletons. -/
theorem witness_nonseparable_theorem_vi :
    ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (μ : Measure X) (D : Set X),
      ¬ SeparableSpace X ∧
      (∀ x : X, ¬ IsOpen ({x} : Set X)) ∧
      Dense D ∧ CardinalHasMeasureZero (#D) ∧
      IsFiniteMeasure μ ∧ μ ≠ 0 ∧ (∀ x : X, μ {x} = 0) ∧
      HasMeasureCategoryDecomposition μ := by
  classical
  let A := (Cardinal.aleph 1).ord.ToType
  have hAcard : #A = ℵ₁ := by simp [A]
  let mA : MetricSpace A := {
    dist := fun x y ↦ if x = y then 0 else 1
    dist_self := fun x ↦ by simp
    dist_comm := fun x y ↦ by
      by_cases h : x = y
      · subst h; simp
      · have h' : y ≠ x := fun hy ↦ h hy.symm
        simp [h, h']
    dist_triangle := fun x y z ↦ by
      by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
    eq_of_dist_eq_zero := fun {x y} h ↦ by
      by_contra hne
      simp [hne] at h
    edist_dist := fun x y ↦ by
      by_cases h : x = y <;> simp [h]
  }
  let _ : MetricSpace A := mA
  let X := A × ℝ
  let msX : MeasurableSpace X := borel X
  let _ : MeasurableSpace X := msX
  have hborel : BorelSpace X := ⟨rfl⟩
  let _ : BorelSpace X := hborel
  have hA_nonempty : Nonempty A := Cardinal.mk_ne_zero_iff.mp
    (by rw [hAcard]; exact (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one).ne')
  obtain ⟨a₀⟩ := hA_nonempty
  let ι : ℝ → X := fun r ↦ (a₀, r)
  have hι_cont : Continuous ι := continuous_const.prodMk continuous_id
  have hι_meas : Measurable ι := hι_cont.measurable
  let ν₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)
  have hfin_ν₀ : IsFiniteMeasure ν₀ := isFiniteMeasure_restrict.mpr (by simp)
  let _ : IsFiniteMeasure ν₀ := hfin_ν₀
  let μ : Measure X := Measure.map ι ν₀
  have hfin_μ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν₀ ι
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  let D : Set X := Set.univ ×ˢ Q
  have hQ_dense : Dense Q := Rat.denseRange_cast
  have hD_dense : Dense D := dense_univ.prod hQ_dense
  have hD_card : #D ≤ ℵ₁ * ℵ₀ := by
    have h_eq : #D = #(↥(Set.univ : Set A) × ↥Q) := Cardinal.mk_congr (Equiv.Set.prod Set.univ Q)
    rw [h_eq, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    have h2 : #(Set.univ : Set A) = ℵ₁ := by simp [hAcard]
    have h3 : #Q ≤ ℵ₀ := Cardinal.mk_range_le.trans (by simp)
    rw [h2]; exact mul_le_mul' le_rfl h3
  have hD_zero : CardinalHasMeasureZero (#D) :=
    cardinalHasMeasureZero_mono hD_card (cardinalHasMeasureZero_mul_aleph0
      witness_aleph1_hasMeasureZero.2)
  have hnot_sep : ¬ SeparableSpace X := by
    intro hsep
    obtain ⟨C, hCc, hCd⟩ := TopologicalSpace.exists_countable_dense X
    have hdiscA : ∀ a : A, IsOpen ({a} : Set A) := fun a ↦ by
      rw [Metric.isOpen_iff]
      intro y hy
      rcases hy with rfl
      refine ⟨1 / 2, by norm_num, fun z hz ↦ ?_⟩
      by_contra hzx
      have hzx' : z ≠ y := hzx
      have hd : dist z y = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hzx'
      rw [Metric.mem_ball, hd] at hz; linarith
    have hhit : ∀ a : A, ∃ p ∈ C, p.1 = a := fun a ↦ by
      have ho : IsOpen (({a} : Set A) ×ˢ (Set.univ : Set ℝ)) := (hdiscA a).prod isOpen_univ
      have hne : (({a} : Set A) ×ˢ (Set.univ : Set ℝ)).Nonempty := ⟨(a, 0), rfl, trivial⟩
      obtain ⟨p, ⟨hpa, _⟩, hpC⟩ := hCd.inter_open_nonempty _ ho hne
      exact ⟨p, hpC, hpa⟩
    choose f hfC hfa using hhit
    let g : A → C := fun a ↦ ⟨f a, hfC a⟩
    have hinj_g : Function.Injective g := fun a₁ a₂ h ↦ by
      have h1 : f a₁ = f a₂ := congrArg Subtype.val h
      rw [← hfa a₁, ← hfa a₂, h1]
    have : Countable C := hCc.to_subtype
    have hA_cnt : Countable A := hinj_g.countable
    exact absurd (Cardinal.mk_le_aleph0_iff.mpr hA_cnt) (by
      rw [hAcard]; exact not_le_of_gt Cardinal.aleph0_lt_aleph_one)
  have hnoiso : ∀ p : X, ¬ IsOpen ({p} : Set X) := by
    rintro ⟨a, r⟩ hopen
    have ho : IsOpen ((fun t : ℝ ↦ (a, t)) ⁻¹' {(a, r)}) :=
      hopen.preimage (continuous_const.prodMk continuous_id)
    have h_eq : (fun t : ℝ ↦ (a, t)) ⁻¹' {(a, r)} = ({r} : Set ℝ) := by ext t; simp
    rw [h_eq] at ho; exact not_isOpen_singleton r ho
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have h1 : μ Set.univ = 1 := by
      rw [Measure.map_apply hι_meas MeasurableSet.univ, Set.preimage_univ]; simp [ν₀]
    simp [h0] at h1
  have hsingle : ∀ p : X, μ {p} = 0 := by
    rintro ⟨a, b⟩
    have hm : MeasurableSet ({(a, b)} : Set X) := measurableSet_singleton (a, b)
    rw [Measure.map_apply hι_meas hm]
    have hsub : ι ⁻¹' {(a, b)} ⊆ {b} := fun t ht ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ι] at ht; exact (Prod.ext_iff.mp ht).2
    exact measure_mono_null hsub (measure_mono_null (Set.Subset.refl _) (by
      rw [Measure.restrict_apply (measurableSet_singleton b)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton))
  exact ⟨X, inferInstance, msX, hborel, μ, D, hnot_sep, hnoiso, hD_dense, hD_zero,
    hfin_μ, hμ_ne, hsingle, theorem_vi_of_no_isolated_points D hD_dense hD_zero μ hnoiso⟩

/-- Joint non-degenerate witnesses for Section 2 (`theorem_vii_mappings`,
`theorem_vii_mappings_baireMeasurable`, and `theorem_viii`, including the concrete
`(ℕ × ℝ, Measure.count.prod volume, Prod.snd)` map whose naive pushforward fails to be
$\sigma$-finite). -/
theorem witness_mappings_vii_and_viii :
    (∃ S : Set ℝ, IsGδ S ∧ (volume : Measure ℝ) (id '' S) = 0 ∧ IsMeagre Sᶜ) ∧
      (∃ S : Set ℝ, (volume : Measure ℝ)
        ((Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ))) '' S) = 0 ∧
        IsMeagre Sᶜ) ∧
      (∃ S : Set (ℕ × ℝ), MeasurableSet S ∧ (Measure.count.prod (volume : Measure ℝ)) S = 0 ∧
        IsMeagre (Prod.snd '' Sᶜ)) := by
  have hcov : ∀ D : Set ℝ, D.Countable → ∃ H : Set ℝ, D ⊆ H ∧ IsGδ H ∧ volume H = 0 :=
    fun D hD ↦ theorem_iv volume D hD.measurableSet |> fun ⟨G, hDG, hGG, hG0⟩ ↦
      ⟨G, hDG, hGG, hG0.trans (hD.measure_zero volume)⟩
  have h7 := theorem_vii_mappings (volume : Measure ℝ) hcov
    (continuous_id : Continuous (id : ℝ → ℝ))
  let f : ℝ → ℝ := Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f :=
    Measurable.indicator measurable_const (Set.countable_range _).measurableSet
  have hf_baire : ∀ U : Set ℝ, IsOpen U → BaireMeasurableSet (f ⁻¹' U) :=
    fun U hU ↦ (hf_meas hU.measurableSet).baireMeasurableSet
  have h7b := theorem_vii_mappings_baireMeasurable (volume : Measure ℝ) hcov hf_baire
  let D : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hD_dense : Dense D := Rat.denseRange_cast
  have hD_zero : CardinalHasMeasureZero (#D) :=
    cardinalHasMeasureZero_of_le_aleph0 (Cardinal.mk_range_le.trans (by simp))
  have hnoiso : ∀ x : ℝ, ¬ IsOpen ({x} : Set ℝ) := fun x ↦ not_isOpen_singleton x
  have h8 := theorem_viii (Measure.count.prod (volume : Measure ℝ)) hnoiso D hD_dense hD_zero
    (continuous_snd : Continuous (Prod.snd : ℕ × ℝ → ℝ)).measurable
  exact ⟨h7, h7b, h8⟩

/-- Joint non-degenerate witness for Section 3 (`stone_borel_measure_finite_witness`):
compact Hausdorff normal totally disconnected Stone space with a unit-mass Borel measure `μ`
almost isomorphic to `volume.restrict (Icc 0 1)` and vanishing iff meagre. -/
theorem witness_section3_stone_measure :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : NormalSpace X) (_ : TotallyDisconnectedSpace X)
      (μ : Measure X),
      IsFiniteMeasure μ ∧ μ Set.univ = 1 ∧ (∀ x : X, μ {x} = 0) ∧
        (∀ S : Set X, μ S = 0 ↔ IsMeagre S) ∧
        AreAlmostIsomorphic μ ((volume : Measure ℝ).restrict (Icc 0 1)) :=
  stone_borel_measure_finite_witness


end Papers.marczewski_sikorski_measure_category_1949
