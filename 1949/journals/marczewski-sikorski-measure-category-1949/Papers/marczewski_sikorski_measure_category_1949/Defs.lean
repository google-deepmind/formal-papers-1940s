module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Marczewski, Roman Sikorski, "Remarks
   on measure and category", https://doi.org/10.4064/cm-2-1-13-19. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.Separation.Regular
public import PaperLib.MeasureTheory.Measure.MeasureAlgebra

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Order.Cofinal
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Core Definitions, Stone Space, Metric Theorems (i)–(v), and Ulam's Theorem

This module defines the core paper-local predicates, Stone representation space, Section 1
metric/separable theorems (`main.tex:26-90, 137-156`), and Ulam's theorem from Marczewski and
Sikorski (1949):

- `HasMeasureCategoryDecomposition`, `IsFSigma`, and Footnote 2 / Footnote 3 reductions.
- `HasPropertyDelta`, `CardinalHasMeasureZero`, and `AreAlmostIsomorphic`.
- `StoneSpace B`: Stone representation space of Boolean algebra homomorphisms `B → Bool`.
- Section 1 Theorems `(i)`–`(v)`: `theorem_i`, `theorem_ii`, `hasPropertyDelta_hausdorffMeasure`,
  `theorem_iii` (with specializations and `α = 0` sharpness `not_theorem_iii_zero`),
  `theorem_iv`, and `theorem_v`.
- `IsWeaklyInaccessible` and Ulam's theorem (`ulam_cardinalHasMeasureZero_*`).
-/

public section

open Filter Function MeasureTheory Metric Ordinal Set TopologicalSpace
open scoped Cardinal ENNReal NNReal Topology symmDiff

namespace Papers.marczewski_sikorski_measure_category_1949

/-! ### Decomposition (*) and Footnote 2 / Footnote 3 Reductions -/

/-- A subset `K : Set X` is an $F_\sigma$ set if it is a countable union of closed sets. -/
@[expose, nolint defsWithUnderscore] def IsFSigma {X : Type*} [TopologicalSpace X]
    (K : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n : ℕ, IsClosed (F n)) ∧ K = ⋃ n : ℕ, F n

lemma isFSigma_def {X : Type*} [TopologicalSpace X] (K : Set X) :
    IsFSigma K = ∃ F : ℕ → Set X, (∀ n : ℕ, IsClosed (F n)) ∧ K = ⋃ n : ℕ, F n := rfl

@[simp, grind =]
lemma isFSigma_iff {X : Type*} [TopologicalSpace X] {K : Set X} :
    IsFSigma K ↔ ∃ F : ℕ → Set X, (∀ n : ℕ, IsClosed (F n)) ∧ K = ⋃ n : ℕ, F n := Iff.rfl

/-- Complement of a $G_\delta$ set is $F_\sigma$, and vice versa. -/
theorem isGδ_compl_iff_isFSigma {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsGδ sᶜ ↔ IsFSigma s := by
  constructor
  · rintro ⟨T, hTo, hTc, hsT⟩
    rcases T.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, ?_⟩
      simp only [sInter_empty, compl_univ_iff] at hsT; simp [hsT]
    · have : Countable T := hTc.to_subtype
      have : Nonempty T := hne.to_subtype
      obtain ⟨f, hf⟩ := exists_surjective_nat T
      refine ⟨fun n ↦ (f n).1ᶜ, fun n ↦ (hTo _ (f n).2).isClosed_compl, ?_⟩
      ext x
      have hx : x ∈ s ↔ x ∉ sᶜ := (not_not.symm)
      rw [hx, hsT]; simp only [mem_sInter, not_forall, mem_iUnion, mem_compl_iff]
      constructor
      · rintro ⟨U, hU, hxU⟩
        obtain ⟨n, hn⟩ := hf ⟨U, hU⟩
        exact ⟨n, by simpa [hn] using hxU⟩
      · rintro ⟨n, hnx⟩
        exact ⟨(f n).1, (f n).2, hnx⟩
  · rintro ⟨F, hFc, rfl⟩
    rw [compl_iUnion]; exact IsGδ.iInter fun n ↦ (hFc n).isOpen_compl.isGδ

/-- Decomposition `(*)` (`main.tex:26-30`): `X = H ∪ K` with `μ H = 0` and `K` of the first
category (`IsMeagre K`). -/
@[expose, nolint defsWithUnderscore] def HasMeasureCategoryDecomposition {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∃ H K : Set X, H ∪ K = Set.univ ∧ μ H = 0 ∧ IsMeagre K

lemma hasMeasureCategoryDecomposition_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) :
    HasMeasureCategoryDecomposition μ =
      (∃ H K : Set X, H ∪ K = Set.univ ∧ μ H = 0 ∧ IsMeagre K) := rfl

@[simp, grind =]
lemma hasMeasureCategoryDecomposition_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} :
    HasMeasureCategoryDecomposition μ ↔
      ∃ H K : Set X, H ∪ K = Set.univ ∧ μ H = 0 ∧ IsMeagre K := Iff.rfl

/-- Every meagre set is contained in an $F_\sigma$ meagre set (`main.tex:31`, Footnote 2). -/
theorem exists_isFSigma_superset_isMeagre {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsMeagre K) : ∃ K' : Set X, K ⊆ K' ∧ IsFSigma K' ∧ IsMeagre K' := by
  rw [isMeagre_iff_countable_union_isNowhereDense] at hK
  obtain ⟨S, hSnd, hSc, hKS⟩ := hK
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, by simpa using hKS, ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, by simp⟩, IsMeagre.empty⟩
  · have : Countable S := hSc.to_subtype
    have : Nonempty S := hne.to_subtype
    obtain ⟨f, hf⟩ := exists_surjective_nat S
    refine ⟨⋃ n : ℕ, closure (f n).1, ?_, ⟨fun n ↦ closure (f n).1, fun _ ↦ isClosed_closure, rfl⟩,
      ?_⟩
    · refine hKS.trans ?_
      intro x hx; rw [mem_sUnion] at hx
      obtain ⟨t, ht, hxt⟩ := hx
      obtain ⟨n, hn⟩ := hf ⟨t, ht⟩
      exact mem_iUnion.mpr ⟨n, subset_closure (by simpa [hn] using hxt)⟩
    · rw [isMeagre_iff_countable_union_isNowhereDense]
      refine ⟨Set.range fun n ↦ closure (f n).1, ?_, countable_range _, ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact (hSnd _ (f n).2).closure
      · exact (Set.sUnion_range _).superset

/-- Footnote 2 (`main.tex:31`): decomposition `(*)` holds if and only if there is a disjoint
decomposition `X = H ⊔ K` with `H` a $G_\delta$ set of measure zero and `K` an $F_\sigma$ set
of the first category. -/
theorem hasMeasureCategoryDecomposition_iff_exists_disjoint_isGδ_isFSigma
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} :
    HasMeasureCategoryDecomposition μ ↔
      ∃ H K : Set X, Disjoint H K ∧ H ∪ K = Set.univ ∧ IsGδ H ∧ IsFSigma K ∧
        μ H = 0 ∧ IsMeagre K := by
  constructor
  · rintro ⟨H, K, hHK, hμH, hKm⟩
    obtain ⟨K', hKK', hK'F, hK'm⟩ := exists_isFSigma_superset_isMeagre hKm
    refine ⟨K'ᶜ, K', disjoint_compl_left, compl_union_self K',
      isGδ_compl_iff_isFSigma.mpr hK'F, hK'F, ?_, hK'm⟩
    refine measure_mono_null (fun x hx ↦ ?_) hμH
    have h1 : x ∈ H ∪ K := hHK ▸ mem_univ x
    exact h1.resolve_right (fun hxK ↦ hx (hKK' hxK))
  · rintro ⟨H, K, _, hHK, _, _, hμH, hKm⟩
    exact ⟨H, K, hHK, hμH, hKm⟩

/-- A nonempty open singleton `{x}` is never meagre in any topological space. -/
theorem not_isMeagre_singleton_of_isOpen {X : Type*} [TopologicalSpace X] {x : X}
    (hx : IsOpen ({x} : Set X)) : ¬ IsMeagre ({x} : Set X) := by
  intro hm; rw [isMeagre_iff_countable_union_isNowhereDense] at hm
  obtain ⟨S, hSnd, _, hsub⟩ := hm
  obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp (hsub (mem_singleton x))
  have hsub_t : ({x} : Set X) ⊆ interior (closure t) :=
    interior_maximal (singleton_subset_iff.mpr (subset_closure hxt)) hx
  have hnd : interior (closure t) = ∅ := hSnd t ht
  rw [hnd] at hsub_t; exact (singleton_ne_empty x) (subset_empty_iff.mp hsub_t)

/-- Footnote 3, first part (`main.tex:36`): if there is an isolated point `x` with `0 < μ {x}`,
then the decomposition `(*)` is impossible. -/
theorem not_hasMeasureCategoryDecomposition_of_exists_isolated_pos
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    (hx : ∃ x : X, IsOpen ({x} : Set X) ∧ 0 < μ {x}) :
    ¬ HasMeasureCategoryDecomposition μ := by
  rintro ⟨H, K, hHK, hμH, hKm⟩
  obtain ⟨x, hxopen, hxpos⟩ := hx
  have hxH : x ∉ H := fun h ↦ hxpos.ne' (measure_mono_null (singleton_subset_iff.mpr h) hμH)
  have hxK : x ∈ K := ((hHK ▸ mem_univ x).resolve_left hxH)
  exact not_isMeagre_singleton_of_isOpen hxopen (hKm.mono (singleton_subset_iff.mpr hxK))

/-! ### Property (δ), Cardinals of Measure Zero, and Almost Isomorphism -/

/-- Property `($\delta$)` (`main.tex:66`): every Borel (measurable) set `s` is contained in a
$G_\delta$ set `G` with `μ G = μ s`. -/
@[expose, nolint defsWithUnderscore] def HasPropertyDelta {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ s : Set X, MeasurableSet s → ∃ G : Set X, s ⊆ G ∧ IsGδ G ∧ μ G = μ s

lemma hasPropertyDelta_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) :
    HasPropertyDelta μ =
      (∀ s : Set X, MeasurableSet s → ∃ G : Set X, s ⊆ G ∧ IsGδ G ∧ μ G = μ s) := rfl

@[simp, grind =]
lemma hasPropertyDelta_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} :
    HasPropertyDelta μ ↔
      ∀ s : Set X, MeasurableSet s → ∃ G : Set X, s ⊆ G ∧ IsGδ G ∧ μ G = μ s := Iff.rfl

/-- A cardinal `m` has measure zero (`main.tex:88`) if every finite measure defined on all subsets
of a set `Y` of cardinality `m` and vanishing on all singletons vanishes identically. -/
@[expose, nolint defsWithUnderscore] def CardinalHasMeasureZero.{u} (m : Cardinal.{u}) : Prop :=
  ∀ (Y : Type u), #Y = m →
    ∀ (μ : @Measure Y ⊤), @IsFiniteMeasure Y ⊤ μ → (∀ y : Y, μ {y} = 0) → μ = 0

lemma cardinalHasMeasureZero_def.{u} (m : Cardinal.{u}) :
    CardinalHasMeasureZero m =
      (∀ (Y : Type u), #Y = m →
        ∀ (μ : @Measure Y ⊤), @IsFiniteMeasure Y ⊤ μ → (∀ y : Y, μ {y} = 0) → μ = 0) := rfl

@[simp, grind =]
lemma cardinalHasMeasureZero_iff.{u} {m : Cardinal.{u}} :
    CardinalHasMeasureZero m ↔
      ∀ (Y : Type u), #Y = m →
        ∀ (μ : @Measure Y ⊤), @IsFiniteMeasure Y ⊤ μ → (∀ y : Y, μ {y} = 0) → μ = 0 := Iff.rfl

/-- Two measures `ν` and `ν₁` are almost isomorphic (`main.tex:137-148`) if there is a Boolean
order isomorphism `e : MeasureAlgebra ν ≃o MeasureAlgebra ν₁` preserving the induced measure
valuation `(e a).measure = a.measure`. -/
@[expose, nolint defsWithUnderscore] def AreAlmostIsomorphic {X₀ X₁ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace X₁] (ν : Measure X₀) (ν₁ : Measure X₁) : Prop :=
  ∃ e : MeasureAlgebra ν ≃o MeasureAlgebra ν₁,
    ∀ a : MeasureAlgebra ν, (e a).measure = a.measure

lemma areAlmostIsomorphic_def {X₀ X₁ : Type*} [MeasurableSpace X₀] [MeasurableSpace X₁]
    (ν : Measure X₀) (ν₁ : Measure X₁) :
    AreAlmostIsomorphic ν ν₁ =
      (∃ e : MeasureAlgebra ν ≃o MeasureAlgebra ν₁,
        ∀ a : MeasureAlgebra ν, (e a).measure = a.measure) := rfl

@[simp, grind =]
lemma areAlmostIsomorphic_iff {X₀ X₁ : Type*} [MeasurableSpace X₀] [MeasurableSpace X₁]
    {ν : Measure X₀} {ν₁ : Measure X₁} :
    AreAlmostIsomorphic ν ν₁ ↔
      ∃ e : MeasureAlgebra ν ≃o MeasureAlgebra ν₁,
        ∀ a : MeasureAlgebra ν, (e a).measure = a.measure := Iff.rfl

theorem AreAlmostIsomorphic.refl {X₀ : Type*} [MeasurableSpace X₀] (ν : Measure X₀) :
    AreAlmostIsomorphic ν ν :=
  ⟨OrderIso.refl _, fun _ ↦ rfl⟩

theorem AreAlmostIsomorphic.symm {X₀ X₁ : Type*} [MeasurableSpace X₀] [MeasurableSpace X₁]
    {ν : Measure X₀} {ν₁ : Measure X₁} (h : AreAlmostIsomorphic ν ν₁) :
    AreAlmostIsomorphic ν₁ ν := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun b ↦ ?_⟩
  simpa using (he (e.symm b)).symm

theorem AreAlmostIsomorphic.trans {X₀ X₁ X₂ : Type*}
    [MeasurableSpace X₀] [MeasurableSpace X₁] [MeasurableSpace X₂]
    {ν₀ : Measure X₀} {ν₁ : Measure X₁} {ν₂ : Measure X₂}
    (h₀₁ : AreAlmostIsomorphic ν₀ ν₁) (h₁₂ : AreAlmostIsomorphic ν₁ ν₂) :
    AreAlmostIsomorphic ν₀ ν₂ := by
  obtain ⟨e₀₁, h₁⟩ := h₀₁
  obtain ⟨e₁₂, h₂⟩ := h₁₂
  exact ⟨e₀₁.trans e₁₂, fun a ↦ (h₂ (e₀₁ a)).trans (h₁ a)⟩

/-! ### Stone Representation Space of a Boolean Algebra -/

section StoneSpaceSection

universe u

/-- Stone space of a Boolean algebra `B`: points are Boolean homomorphisms `B → Bool`. -/
@[ext]
structure StoneSpace (B : Type u) [BooleanAlgebra B] where
  /-- Underlying `Bool`-valued Boolean homomorphism. -/
  toFun : B → Bool
  map_top' : toFun ⊤ = true
  map_bot' : toFun ⊥ = false
  map_inf' : ∀ a b : B, toFun (a ⊓ b) = (toFun a && toFun b)
  map_sup' : ∀ a b : B, toFun (a ⊔ b) = (toFun a || toFun b)

attribute [nolint defsWithUnderscore] StoneSpace.toFun

namespace StoneSpace

variable {B : Type u} [BooleanAlgebra B]

@[nolint defsWithUnderscore]
instance : TopologicalSpace (StoneSpace B) :=
  TopologicalSpace.induced StoneSpace.toFun inferInstance

@[simp] lemma toFun_top (x : StoneSpace B) : x.toFun ⊤ = true := x.map_top'
@[simp] lemma toFun_bot (x : StoneSpace B) : x.toFun ⊥ = false := x.map_bot'
@[simp] lemma toFun_inf (x : StoneSpace B) (a b : B) :
    x.toFun (a ⊓ b) = (x.toFun a && x.toFun b) := x.map_inf' a b
@[simp] lemma toFun_sup (x : StoneSpace B) (a b : B) :
    x.toFun (a ⊔ b) = (x.toFun a || x.toFun b) := x.map_sup' a b

@[simp] lemma toFun_compl (x : StoneSpace B) (a : B) :
    x.toFun aᶜ = !(x.toFun a) := by
  have h1 : (x.toFun a && x.toFun aᶜ) = false := by rw [← x.toFun_inf, inf_compl_eq_bot, toFun_bot]
  have h2 : (x.toFun a || x.toFun aᶜ) = true := by rw [← x.toFun_sup, sup_compl_eq_top, toFun_top]
  cases ha : x.toFun a <;> cases hc : x.toFun aᶜ <;> simp_all

lemma toFun_sdiff (x : StoneSpace B) (a b : B) :
    x.toFun (a \ b) = (x.toFun a && !(x.toFun b)) := by
  rw [show a \ b = a ⊓ bᶜ from _root_.sdiff_eq, toFun_inf, toFun_compl]

lemma toFun_injective : Function.Injective (StoneSpace.toFun (B := B)) :=
  fun _ _ h ↦ StoneSpace.ext h

lemma isClosedEmbedding_toFun : Topology.IsClosedEmbedding (StoneSpace.toFun (B := B)) := by
  refine ⟨⟨⟨rfl⟩, toFun_injective⟩, ?_⟩
  have hrange : Set.range (StoneSpace.toFun (B := B)) =
      {f : B → Bool | f ⊤ = true} ∩ {f : B → Bool | f ⊥ = false} ∩
        (⋂ (a : B) (b : B), {f : B → Bool | f (a ⊓ b) = (f a && f b)}) ∩
        (⋂ (a : B) (b : B), {f : B → Bool | f (a ⊔ b) = (f a || f b)}) := by
    ext f; simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨⟨x.toFun_top, x.toFun_bot⟩, fun a b ↦ x.toFun_inf a b⟩, fun a b ↦ x.toFun_sup a b⟩
    · rintro ⟨⟨⟨ht, hb⟩, hinf⟩, hsup⟩
      exact ⟨⟨f, ht, hb, hinf, hsup⟩, rfl⟩
  rw [hrange]
  refine (((isClosed_eq (continuous_apply ⊤) continuous_const).inter
    (isClosed_eq (continuous_apply ⊥) continuous_const)).inter ?_).inter ?_
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hc : Continuous (fun p : Bool × Bool ↦ p.1 && p.2) := continuous_of_discreteTopology
    have hpair : Continuous (fun f : B → Bool ↦ (f a, f b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊓ b)) (hc.comp hpair)
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hc : Continuous (fun p : Bool × Bool ↦ p.1 || p.2) := continuous_of_discreteTopology
    have hpair : Continuous (fun f : B → Bool ↦ (f a, f b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact isClosed_eq (continuous_apply (a ⊔ b)) (hc.comp hpair)

instance : CompactSpace (StoneSpace B) := isClosedEmbedding_toFun.compactSpace

instance : T2Space (StoneSpace B) := isClosedEmbedding_toFun.isEmbedding.t2Space

instance : NormalSpace (StoneSpace B) := inferInstance

/-- Canonical clopen set associated to `a : B` in `StoneSpace B`. -/
@[expose, nolint defsWithUnderscore] def clopen (a : B) : Set (StoneSpace B) :=
  {x : StoneSpace B | x.toFun a = true}

@[simp] lemma mem_clopen {a : B} {x : StoneSpace B} : x ∈ clopen a ↔ x.toFun a = true := Iff.rfl

lemma isClopen_clopen (a : B) : IsClopen (clopen a) := by
  have hcont : Continuous (fun x : StoneSpace B ↦ x.toFun a) :=
    (continuous_apply a).comp continuous_induced_dom
  exact (isClopen_discrete ({true} : Set Bool)).preimage hcont

lemma isOpen_clopen (a : B) : IsOpen (clopen a) := (isClopen_clopen a).isOpen
lemma isClosed_clopen (a : B) : IsClosed (clopen a) := (isClopen_clopen a).isClosed

instance : TotallyDisconnectedSpace (StoneSpace B) := by
  refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
  by_contra hxy
  have hfun : x.toFun ≠ y.toFun := fun h ↦ hxy (StoneSpace.ext h)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hfun
  rcases hxa : x.toFun a with _ | _ <;> rcases hya : y.toFun a with _ | _
  · exact ha (hxa.trans hya.symm)
  · have hsub : s ⊆ clopen aᶜ ∪ clopen a := by
      intro z _; rw [Set.mem_union, mem_clopen, mem_clopen, toFun_compl]
      cases z.toFun a <;> simp
    have hdisj : Disjoint (clopen aᶜ) (clopen a) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2; simp only [mem_clopen, toFun_compl] at hz1 hz2; simp [hz2] at hz1
    rcases hs.subset_or_subset (isOpen_clopen aᶜ) (isOpen_clopen a) hdisj hsub with hs1 | hs2
    · exact absurd (hs1 hy) (by simp [hya])
    · exact absurd (hs2 hx) (by simp [hxa])
  · have hsub : s ⊆ clopen a ∪ clopen aᶜ := by
      intro z _; rw [Set.mem_union, mem_clopen, mem_clopen, toFun_compl]
      cases z.toFun a <;> simp
    have hdisj : Disjoint (clopen a) (clopen aᶜ) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2; simp only [mem_clopen, toFun_compl] at hz1 hz2; simp [hz1] at hz2
    rcases hs.subset_or_subset (isOpen_clopen a) (isOpen_clopen aᶜ) hdisj hsub with hs1 | hs2
    · exact absurd (hs1 hy) (by simp [hya])
    · exact absurd (hs2 hx) (by simp [hxa])
  · exact ha (hxa.trans hya.symm)

/-- Footnote 18 (`main.tex:156`): any two distinct points of `StoneSpace B` are separated by a
clopen set `G`. -/
theorem exists_isClopen_separating {x y : StoneSpace B} (hxy : x ≠ y) :
    ∃ G : Set (StoneSpace B), IsClopen G ∧ x ∈ G ∧ y ∉ G := by
  have hfun : x.toFun ≠ y.toFun := fun h ↦ hxy (StoneSpace.ext h)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hfun
  cases hxa : x.toFun a <;> cases hya : y.toFun a
  · exact absurd (hxa.trans hya.symm) ha
  · refine ⟨clopen aᶜ, isClopen_clopen aᶜ, ?_, ?_⟩ <;> simp [hxa, hya]
  · refine ⟨clopen a, isClopen_clopen a, ?_, ?_⟩ <;> simp [hxa, hya]
  · exact absurd (hxa.trans hya.symm) ha

@[simp] lemma clopen_bot : clopen (⊥ : B) = ∅ := by ext x; simp

@[simp] lemma clopen_top : clopen (⊤ : B) = Set.univ := by ext x; simp

@[simp] lemma clopen_inf (a b : B) : clopen (a ⊓ b) = clopen a ∩ clopen b := by ext x; simp

@[simp] lemma clopen_sup (a b : B) : clopen (a ⊔ b) = clopen a ∪ clopen b := by ext x; simp

@[simp] lemma clopen_compl (a : B) : clopen aᶜ = (clopen a)ᶜ := by ext x; simp

@[simp] lemma clopen_sdiff (a b : B) : clopen (a \ b) = clopen a \ clopen b := by
  rw [show a \ b = a ⊓ bᶜ from _root_.sdiff_eq, clopen_inf, clopen_compl, Set.sdiff_eq]

@[simp] lemma clopen_symmDiff (a b : B) : clopen (a ∆ b) = clopen a ∆ clopen b := by
  rw [symmDiff_def, symmDiff_def, clopen_sup, clopen_sdiff, clopen_sdiff]

lemma clopen_mono {a b : B} (h : a ≤ b) : clopen a ⊆ clopen b := by
  intro x hxa
  have heq : a ⊓ b = a := inf_eq_left.mpr h
  have h1 : x ∈ clopen (a ⊓ b) := by rwa [heq]
  rw [clopen_inf] at h1; exact h1.2

/-- Ultrafilter / Boolean prime ideal theorem for `StoneSpace B`: every nonzero element of `B`
defines a nonempty clopen set `clopen a`. -/
theorem nonempty_clopen_of_ne_bot {a : B} (ha : a ≠ ⊥) : (clopen a).Nonempty := by
  classical
  let P : Set (Set B) :=
    {F : Set B | a ∈ F ∧ ⊥ ∉ F ∧ (∀ x y : B, x ∈ F → x ≤ y → y ∈ F) ∧
      (∀ x y : B, x ∈ F → y ∈ F → x ⊓ y ∈ F)}
  let F₀ : Set B := {x : B | a ≤ x}
  have hF₀_mem : F₀ ∈ P := ⟨le_rfl, fun hbot ↦ ha (le_bot_iff.mp hbot),
    fun _ _ hx hxy ↦ hx.trans hxy, fun _ _ hx hy ↦ le_inf hx hy⟩
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hcP hc_chain hc_ne
    refine ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    obtain ⟨s₀, hs₀⟩ := hc_ne
    refine ⟨Set.mem_sUnion.mpr ⟨s₀, hs₀, (hcP hs₀).1⟩, ?_, ?_, ?_⟩
    · rintro ⟨s, hs, hbot⟩
      exact (hcP hs).2.1 hbot
    · rintro x y ⟨s, hs, hx⟩ hxy
      exact ⟨s, hs, (hcP hs).2.2.1 x y hx hxy⟩
    · rintro x y ⟨s₁, hs₁, hx⟩ ⟨s₂, hs₂, hy⟩
      rcases hc_chain.total hs₁ hs₂ with h12 | h21
      · exact ⟨s₂, hs₂, (hcP hs₂).2.2.2 x y (h12 hx) hy⟩
      · exact ⟨s₁, hs₁, (hcP hs₁).2.2.2 x y hx (h21 hy)⟩
  obtain ⟨F, _, hFP, hmax⟩ := zorn_subset_nonempty P hchain F₀ hF₀_mem
  have haF : a ∈ F := hFP.1
  have hbotF : ⊥ ∉ F := hFP.2.1
  have hup : ∀ x y : B, x ∈ F → x ≤ y → y ∈ F := hFP.2.2.1
  have hinf : ∀ x y : B, x ∈ F → y ∈ F → x ⊓ y ∈ F := hFP.2.2.2
  have htopF : ⊤ ∈ F := hup a ⊤ haF le_top
  have hprime : ∀ c : B, c ∈ F ∨ cᶜ ∈ F := by
    intro c
    by_cases hc : c ∈ F
    · exact Or.inl hc
    · right
      let G : Set B := {y : B | ∃ x ∈ F, x ⊓ cᶜ ≤ y}
      have hFG : F ⊆ G := fun x hx ↦ ⟨x, hx, inf_le_left⟩
      by_cases hGbot : ⊥ ∈ G
      · obtain ⟨x, hxF, hxle⟩ := hGbot
        have hinf0 : x ⊓ cᶜ = ⊥ := le_bot_iff.mp hxle
        have hx_le_c : x ≤ c := by
          calc
            x = x ⊓ (c ⊔ cᶜ) := by simp
            _ = (x ⊓ c) ⊔ (x ⊓ cᶜ) := inf_sup_left x c cᶜ
            _ = x ⊓ c := by simp [hinf0]
            _ ≤ c := inf_le_right
        exact absurd (hup x c hxF hx_le_c) hc
      · have hGP : G ∈ P := by
          refine ⟨hFG haF, hGbot, ?_, ?_⟩
          · rintro x y ⟨u, huF, hux⟩ hxy
            exact ⟨u, huF, hux.trans hxy⟩
          · rintro x y ⟨u, huF, hux⟩ ⟨v, hvF, hvy⟩
            refine ⟨u ⊓ v, hinf u v huF hvF, ?_⟩
            calc
              (u ⊓ v) ⊓ cᶜ = (u ⊓ cᶜ) ⊓ (v ⊓ cᶜ) := by ac_rfl
              _ ≤ x ⊓ y := inf_le_inf hux hvy
        have hGF := hmax hGP hFG
        exact hGF ⟨⊤, htopF, by simp⟩
  let x : StoneSpace B := {
    toFun := fun b ↦ decide (b ∈ F)
    map_top' := by simp [htopF]
    map_bot' := by simp [hbotF]
    map_inf' := fun b₁ b₂ ↦ by
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h ↦ ⟨hup _ _ h inf_le_left, hup _ _ h inf_le_right⟩,
        fun ⟨h1, h2⟩ ↦ hinf _ _ h1 h2⟩
    map_sup' := fun b₁ b₂ ↦ by
      rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨fun h ↦ ?_, ?_⟩
      · by_cases h1 : b₁ ∈ F
        · exact Or.inl h1
        · by_cases h2 : b₂ ∈ F
          · exact Or.inr h2
          · have hc1 : b₁ᶜ ∈ F := (hprime b₁).resolve_left h1
            have hc2 : b₂ᶜ ∈ F := (hprime b₂).resolve_left h2
            have hbot : (b₁ ⊔ b₂) ⊓ (b₁ᶜ ⊓ b₂ᶜ) = ⊥ := by
              rw [inf_sup_right, show b₁ ⊓ (b₁ᶜ ⊓ b₂ᶜ) = (b₁ ⊓ b₁ᶜ) ⊓ b₂ᶜ by ac_rfl,
                inf_compl_eq_bot, bot_inf_eq, bot_sup_eq,
                show b₂ ⊓ (b₁ᶜ ⊓ b₂ᶜ) = b₁ᶜ ⊓ (b₂ ⊓ b₂ᶜ) by ac_rfl,
                inf_compl_eq_bot, inf_bot_eq]
            exact absurd (hbot ▸ hinf _ _ h (hinf _ _ hc1 hc2)) hbotF
      · rintro (h1 | h2)
        · exact hup b₁ _ h1 le_sup_left
        · exact hup b₂ _ h2 le_sup_right
  }
  refine ⟨x, ?_⟩
  simp [x, haF]

lemma clopen_subset_clopen_iff {a b : B} : clopen a ⊆ clopen b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, clopen_mono⟩
  by_contra hnot
  have hne : a \ b ≠ ⊥ := mt sdiff_eq_bot_iff.mp hnot
  obtain ⟨x, hx⟩ := nonempty_clopen_of_ne_bot hne
  rw [clopen_sdiff] at hx; exact hx.2 (h hx.1)

lemma clopen_injective : Function.Injective (clopen (B := B)) := fun _ _ h ↦
  le_antisymm (clopen_subset_clopen_iff.mp h.subset) (clopen_subset_clopen_iff.mp h.superset)

/-- Clopen sets `{clopen a | a : B}` form a basis for the topology of `StoneSpace B`. -/
theorem isOpen_iff_exists_clopen {U : Set (StoneSpace B)} :
    IsOpen U ↔ ∀ x ∈ U, ∃ a : B, x ∈ clopen a ∧ clopen a ⊆ U := by
  refine ⟨fun hU x hxU ↦ ?_, fun h ↦ ?_⟩
  · have hmem : U ∈ nhds x := hU.mem_nhds hxU
    rw [show nhds x = Filter.comap (StoneSpace.toFun (B := B)) (nhds x.toFun) from
      nhds_induced _ x, nhds_pi, Filter.mem_comap] at hmem
    obtain ⟨t, ht_pi, htU⟩ := hmem
    rw [Filter.mem_pi'] at ht_pi
    obtain ⟨I, p, hp_mem, hp_sub⟩ := ht_pi
    let a : B := I.inf fun b ↦ if x.toFun b then b else bᶜ
    refine ⟨a, ?_, ?_⟩
    · rw [mem_clopen]
      classical
      suffices ∀ s : Finset B, (∀ b ∈ s, x.toFun (if x.toFun b then b else bᶜ) = true) →
          x.toFun (s.inf fun b ↦ if x.toFun b then b else bᶜ) = true by
        exact this I fun b _ ↦ by cases hxb : x.toFun b <;> simp [hxb]
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b s' _ ih =>
        rw [Finset.inf_insert, toFun_inf, hs b (Finset.mem_insert_self b s'),
          ih fun c hc ↦ hs c (Finset.mem_insert_of_mem hc)]
        rfl
    · intro y hy_a
      refine htU (hp_sub ?_)
      intro b hbI
      have hyb : y.toFun (if x.toFun b then b else bᶜ) = true := by
        have hle : a ≤ if x.toFun b then b else bᶜ := Finset.inf_le hbI
        exact clopen_mono hle hy_a
      have heqb : y.toFun b = x.toFun b := by
        cases hxb : x.toFun b
        · simp only [hxb, Bool.false_eq_true, ↓reduceIte, toFun_compl, Bool.not_eq_true'] at hyb
          exact hyb
        · simp only [hxb, ↓reduceIte] at hyb
          exact hyb
      have hxb_mem : x.toFun b ∈ p b := mem_of_mem_nhds (hp_mem b)
      rwa [heqb]
  · rw [isOpen_iff_forall_mem_open]
    intro x hxU
    obtain ⟨a, hxa, haU⟩ := h x hxU
    exact ⟨clopen a, haU, isOpen_clopen a, hxa⟩

end StoneSpace

end StoneSpaceSection


/-! ### Theorems (i) and (ii): Dense Gδ and Separable Spaces -/

/-- **Theorem (i)** (`main.tex:48-50`): if a topological space `X` contains a dense $G_\delta$
subset `H` of measure `0`, then decomposition `(*)` exists (with `H` $G_\delta$ and `K = Hᶜ`
$F_\sigma$ and meagre). -/
theorem theorem_i {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (hH : ∃ H : Set X, IsGδ H ∧ Dense H ∧ μ H = 0) :
    HasMeasureCategoryDecomposition μ := by
  obtain ⟨H, hHG, hHd, hHμ⟩ := hH
  have hres : H ∈ residual X := residual_of_dense_Gδ hHG hHd
  have hKc : IsMeagre Hᶜ := by change Hᶜᶜ ∈ residual X; rwa [compl_compl]
  exact ⟨H, Hᶜ, union_compl_self H, hHμ, hKc⟩

/-- **Theorem (ii)** (`main.tex:52-55`): if a topological space `X` is separable and every
countable subset of `X` is contained in a $G_\delta$ set of measure `0`, then decomposition `(*)`
exists. -/
theorem theorem_ii {X : Type*} [TopologicalSpace X] [SeparableSpace X] [MeasurableSpace X]
    (μ : Measure X)
    (hcov : ∀ D : Set X, D.Countable → ∃ H : Set X, D ⊆ H ∧ IsGδ H ∧ μ H = 0) :
    HasMeasureCategoryDecomposition μ := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  obtain ⟨H, hDH, hHG, hHμ⟩ := hcov D hDc
  exact theorem_i μ ⟨H, hHG, hDd.mono hDH, hHμ⟩

/-! ### Property (δ) and Theorem (iii) for Hausdorff Measures -/

/-- For `0 < d`, `d`-dimensional Hausdorff measure vanishes on every singleton. -/
theorem hausdorffMeasure_singleton_of_pos {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {d : ℝ} (hd : 0 < d) (x : X) :
    (μH[d] : Measure X) {x} = 0 := by
  refine le_antisymm ?_ zero_le
  rw [Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun r hr ↦ ?_
  refine (iInf_le _ (fun _ : ℕ ↦ ({x} : Set X))).trans ?_
  simp [ENNReal.zero_rpow_of_pos hd]

private lemma ediam_openThickening_le {X : Type*} [MetricSpace X] {t : Set X} {δ : ℝ} :
    Metric.ediam (⋃ x ∈ t, Metric.ball x δ) ≤ Metric.ediam t + 2 * ENNReal.ofReal δ := by
  refine Metric.ediam_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
  simp only [mem_iUnion, Metric.mem_ball, exists_prop] at hy₁ hy₂
  obtain ⟨x₁, hx₁, hy₁x₁⟩ := hy₁
  obtain ⟨x₂, hx₂, hy₂x₂⟩ := hy₂
  have h1 : edist y₁ x₁ ≤ ENNReal.ofReal δ := edist_dist y₁ x₁ ▸ ENNReal.ofReal_le_ofReal hy₁x₁.le
  have h2 : edist x₁ x₂ ≤ Metric.ediam t := Metric.edist_le_ediam_of_mem hx₁ hx₂
  have h3 : edist x₂ y₂ ≤ ENNReal.ofReal δ := by
    rw [edist_comm]; exact edist_dist y₂ x₂ ▸ ENNReal.ofReal_le_ofReal hy₂x₂.le
  calc
    edist y₁ y₂ ≤ edist y₁ x₁ + edist x₁ y₂ := edist_triangle y₁ x₁ y₂
    _ ≤ edist y₁ x₁ + (edist x₁ x₂ + edist x₂ y₂) := add_le_add le_rfl (edist_triangle x₁ x₂ y₂)
    _ ≤ ENNReal.ofReal δ + (Metric.ediam t + ENNReal.ofReal δ) := add_le_add h1 (add_le_add h2 h3)
    _ = Metric.ediam t + 2 * ENNReal.ofReal δ := by ring

private lemma exists_pos_ennreal_le {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * ENNReal.ofReal δ ≤ r := by
  let r' : ℝ≥0∞ := min r 1
  have hr'_pos : 0 < r' := lt_min hr one_pos
  have hr'_top : r' < ⊤ := (min_le_right r 1).trans_lt ENNReal.one_lt_top
  have hr'_real : 0 < r'.toReal := ENNReal.toReal_pos hr'_pos.ne' hr'_top.ne
  refine ⟨r'.toReal / 2, by positivity, ?_⟩
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  have h2 : (2 : ℝ) * (r'.toReal / 2) = r'.toReal := by ring
  rw [h2, ENNReal.ofReal_toReal hr'_top.ne]; exact min_le_left r 1

private lemma exists_pos_rpow_add_le {a : ℝ≥0∞} {d : ℝ} (hd : 0 ≤ d) (ha : a < ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * ENNReal.ofReal δ ≤ r ∧
      (a + 2 * ENNReal.ofReal δ) ^ d ≤ a ^ d + ε := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_ennreal_le hr
    exact ⟨δ, hδ_pos, hδ_le, by simp⟩
  · let ε' : ℝ≥0∞ := min ε 1
    have hε'_pos : 0 < ε' := lt_min hε one_pos
    have hε'_top : ε' < ⊤ := (min_le_right ε 1).trans_lt ENNReal.one_lt_top
    have hε'_real : 0 < ε'.toReal := ENNReal.toReal_pos hε'_pos.ne' hε'_top.ne
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ d) a.toReal :=
      Real.continuousAt_rpow_const a.toReal d (Or.inr hd_pos.le)
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont (ε'.toReal / 2) (by positivity)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := exists_pos_ennreal_le hr
    let δ : ℝ := min δ₀ (η / 3)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
    refine ⟨δ, hδ_pos, ?_, ?_⟩
    · calc
        2 * ENNReal.ofReal δ ≤ 2 * ENNReal.ofReal δ₀ := by gcongr; exact min_le_left _ _
        _ ≤ r := hδ₀_le
    · have hdist : dist (a.toReal + 2 * δ) a.toReal < η := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
        linarith [min_le_right δ₀ (η / 3)]
      have hdiff := hη hdist
      rw [Real.dist_eq] at hdiff
      have hle_real : (a.toReal + 2 * δ) ^ d ≤ a.toReal ^ d + ε'.toReal := by
        linarith [(abs_lt.mp hdiff).2]
      have ha_coe : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal ha.ne
      have hsum_eq : a + 2 * ENNReal.ofReal δ = ENNReal.ofReal (a.toReal + 2 * δ) := by
        nth_rw 1 [← ha_coe]
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
      rw [hsum_eq]
      conv_rhs => rw [← ha_coe]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd]
      rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hd]
      calc
        ENNReal.ofReal ((a.toReal + 2 * δ) ^ d)
            ≤ ENNReal.ofReal (a.toReal ^ d + ε'.toReal) :=
          ENNReal.ofReal_le_ofReal hle_real
        _ = ENNReal.ofReal (a.toReal ^ d) + ENNReal.ofReal ε'.toReal :=
          ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg d) hε'_real.le
        _ ≤ ENNReal.ofReal (a.toReal ^ d) + ε := by
          gcongr
          rw [ENNReal.ofReal_toReal hε'_top.ne]; exact min_le_left ε 1

/-- Every $\alpha$-dimensional Hausdorff measure (`0 ≤ α`) in a metric space possesses property
`($\delta$)` (`main.tex:63-66`). -/
theorem hasPropertyDelta_hausdorffMeasure {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {d : ℝ} (hd : 0 ≤ d) :
    HasPropertyDelta (μH[d] : Measure X) := by
  intro s _
  rcases eq_or_lt_of_le (le_top : (μH[d] : Measure X) s ≤ ⊤) with htop | hfin
  · have h_eq : (μH[d] : Measure X) Set.univ = ⊤ :=
      top_le_iff.mp (htop ▸ measure_mono (subset_univ s))
    exact ⟨Set.univ, subset_univ s, isOpen_univ.isGδ, h_eq.trans htop.symm⟩
  · have hstep : ∀ k : ℕ, ∃ G : Set X, s ⊆ G ∧ IsOpen G ∧
        (⨅ t : ℕ → Set X, ⨅ (_ : G ⊆ ⋃ n, t n),
          ⨅ (_ : ∀ n, Metric.ediam (t n) ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹),
          ∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ d) ≤
        (μH[d] : Measure X) s + 2 * (((k + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
      intro k
      let rk : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
      have hrk_ne0 : rk ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (k + 1))
      have hrk_pos : 0 < rk := pos_iff_ne_zero.mpr hrk_ne0
      have hrk_half_pos : 0 < rk / 2 := ENNReal.half_pos hrk_ne0
      have h_inf_le : (⨅ t : ℕ → Set X, ⨅ (_ : s ⊆ ⋃ n, t n),
          ⨅ (_ : ∀ n, Metric.ediam (t n) ≤ rk / 2),
          ∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ d) ≤
          (μH[d] : Measure X) s := by
        rw [Measure.hausdorffMeasure_apply]; exact le_iSup₂_of_le (rk / 2) hrk_half_pos le_rfl
      have hlt : (⨅ t : ℕ → Set X, ⨅ (_ : s ⊆ ⋃ n, t n),
          ⨅ (_ : ∀ n, Metric.ediam (t n) ≤ rk / 2),
          ∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ d) <
          (μH[d] : Measure X) s + rk :=
        h_inf_le.trans_lt (ENNReal.lt_add_right hfin.ne hrk_ne0)
      obtain ⟨t, hlt1⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hst, hlt2⟩ := iInf_lt_iff.mp hlt1
      obtain ⟨ht_diam, ht_sum⟩ := iInf_lt_iff.mp hlt2
      have hδ_exists : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ 2 * ENNReal.ofReal δ ≤ rk / 2 ∧
          (Metric.ediam (t n) + 2 * ENNReal.ofReal δ) ^ d ≤
            Metric.ediam (t n) ^ d + (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * rk := by
        intro n
        have hdiam_lt : Metric.ediam (t n) < ⊤ :=
          (ht_diam n).trans_lt
            (lt_of_le_of_lt ENNReal.half_le_self (ENNReal.inv_lt_top.mpr (by positivity)))
        have hε_pos : 0 < (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * rk :=
          ENNReal.mul_pos (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))) hrk_ne0
        exact exists_pos_rpow_add_le hd hdiam_lt hε_pos hrk_half_pos
      choose δ hδ_pos hδ_diam hδ_pow using hδ_exists
      let V : ℕ → Set X := fun n ↦ ⋃ x ∈ t n, Metric.ball x (δ n)
      refine ⟨⋃ n, V n, ?_, isOpen_iUnion fun n ↦ isOpen_biUnion fun x _ ↦ Metric.isOpen_ball, ?_⟩
      · refine hst.trans (iUnion_mono fun n x hx ↦ ?_)
        exact mem_biUnion hx (Metric.mem_ball_self (hδ_pos n))
      · refine iInf₂_le_of_le V Subset.rfl ?_
        have hV_diam : ∀ n, Metric.ediam (V n) ≤ rk := fun n ↦ by
          calc
            Metric.ediam (V n) ≤ Metric.ediam (t n) + 2 * ENNReal.ofReal (δ n) :=
              ediam_openThickening_le
            _ ≤ rk / 2 + rk / 2 := add_le_add (ht_diam n) (hδ_diam n)
            _ = rk := ENNReal.add_halves rk
        refine iInf_le_of_le hV_diam ?_
        have hterm : ∀ n, (⨆ (_ : (V n).Nonempty), Metric.ediam (V n) ^ d) ≤
            (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ d) + (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * rk := by
          intro n
          by_cases htn : (t n).Nonempty
          · have hVn : (V n).Nonempty := by
              obtain ⟨x, hx⟩ := htn
              exact ⟨x, mem_biUnion hx (Metric.mem_ball_self (hδ_pos n))⟩
            simp only [hVn, ciSup_pos, htn]
            calc
              Metric.ediam (V n) ^ d
                  ≤ (Metric.ediam (t n) + 2 * ENNReal.ofReal (δ n)) ^ d :=
                ENNReal.rpow_le_rpow ediam_openThickening_le hd
              _ ≤ Metric.ediam (t n) ^ d + (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * rk := hδ_pow n
          · have hVn_not : ¬ (V n).Nonempty := by
              rw [not_nonempty_iff_eq_empty] at htn ⊢; simp [V, htn]
            simp [hVn_not]
        have hgeo : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * rk) = rk := by
          rw [ENNReal.tsum_mul_right]
          have h0 : (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n) = 2 := by
            rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
          have h1 : (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) =
              (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := by
            simp_rw [pow_succ', ENNReal.tsum_mul_left]
          rw [h1, h0, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
        calc
          ∑' n : ℕ, (⨆ (_ : (V n).Nonempty), Metric.ediam (V n) ^ d)
              ≤ ∑' n : ℕ, ((⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ d) +
                  (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * rk) := tsum_le_tsum hterm
          _ = (∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ d) +
                ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * rk := tsum_add
          _ ≤ ((μH[d] : Measure X) s + rk) + rk := by rw [hgeo]; gcongr
          _ = (μH[d] : Measure X) s + 2 * rk := by rw [add_assoc, two_mul]
    choose G hsG hGo hGbd using hstep
    refine ⟨⋂ k : ℕ, G k, subset_iInter hsG, IsGδ.iInter fun k ↦ (hGo k).isGδ, ?_⟩
    refine le_antisymm ?_ (measure_mono (subset_iInter hsG))
    rw [Measure.hausdorffMeasure_apply]
    refine iSup₂_le fun r hr ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let m : ℝ≥0∞ := min r ((ε : ℝ≥0∞) / 2)
    have hm_pos : 0 < m := lt_min hr (ENNReal.half_pos (ENNReal.coe_ne_zero.mpr hε.ne'))
    obtain ⟨K, hK⟩ := ENNReal.exists_inv_nat_lt hm_pos.ne'
    have hrK_le_r : ((K + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ r := by
      have : (K : ℝ≥0∞)⁻¹ ≤ r := hK.le.trans (min_le_left _ _)
      exact (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ K)).trans this
    have h2rk_le_ε : 2 * (((K + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ (ε : ℝ≥0∞) := by
      have hK_le : (K : ℝ≥0∞)⁻¹ ≤ (ε : ℝ≥0∞) / 2 := hK.le.trans (min_le_right _ _)
      have hK1_le : ((K + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (ε : ℝ≥0∞) / 2 :=
        (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ K)).trans hK_le
      calc
        2 * (((K + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ 2 * ((ε : ℝ≥0∞) / 2) :=
          mul_le_mul_of_nonneg_left hK1_le zero_le
        _ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel' (by norm_num) (by norm_num)
    have hG_sub : (⋂ k : ℕ, G k) ⊆ G K := iInter_subset G K
    calc
      (⨅ t : ℕ → Set X, ⨅ (_ : (⋂ k, G k) ⊆ ⋃ n, t n),
          ⨅ (_ : ∀ n, Metric.ediam (t n) ≤ r),
          ∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ d)
          ≤ ⨅ t : ℕ → Set X, ⨅ (_ : G K ⊆ ⋃ n, t n),
            ⨅ (_ : ∀ n, Metric.ediam (t n) ≤ ((K + 1 : ℕ) : ℝ≥0∞)⁻¹),
            ∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ d := by
        refine le_iInf fun t ↦ le_iInf fun hGK ↦ le_iInf fun htd ↦ ?_
        exact iInf_le_of_le t (iInf_le_of_le (hG_sub.trans hGK)
          (iInf_le_of_le (fun n ↦ (htd n).trans hrK_le_r) le_rfl))
      _ ≤ (μH[d] : Measure X) s + 2 * (((K + 1 : ℕ) : ℝ≥0∞)⁻¹) := hGbd K
      _ ≤ (μH[d] : Measure X) s + (ε : ℝ≥0∞) := by gcongr

/-- **Theorem (iii)** (`main.tex:59-66`): for `0 < α`, the $\alpha$-dimensional Hausdorff measure
in a separable metric space admits decomposition `(*)`. -/
theorem theorem_iii {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X]
    [BorelSpace X] {α : ℝ} (hα : 0 < α) :
    HasMeasureCategoryDecomposition (μH[α] : Measure X) := by
  refine theorem_ii (μH[α] : Measure X) fun D hDc ↦ ?_
  have hD0 : (μH[α] : Measure X) D = 0 :=
    (measure_biUnion_null_iff hDc).mpr (fun x _ ↦ hausdorffMeasure_singleton_of_pos hα x) |>
      fun h ↦ measure_mono_null (fun x hx ↦ mem_biUnion hx rfl) h
  obtain ⟨H, hDH, hHG, hHμ⟩ :=
    hasPropertyDelta_hausdorffMeasure (X := X) hα.le D hDc.measurableSet
  exact ⟨H, hDH, hHG, hHμ.trans hD0⟩

/-- **Theorem (iv)** (`main.tex:68-81`): every $\sigma$-finite Borel measure in a metric space
possesses property `($\delta$)`. -/
theorem theorem_iv {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [SigmaFinite μ] :
    HasPropertyDelta μ := by
  have h_finite : ∀ (ν : Measure X) [IsFiniteMeasure ν], HasPropertyDelta ν := by
    intro ν _ s hs
    have hstep : ∀ n : ℕ, ∃ G : Set X, s ⊆ G ∧ IsOpen G ∧
        ν G ≤ ν s + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      intro n
      have hε : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (n + 1))
      obtain ⟨G, hsG, hGo, _, hGlt⟩ := hs.exists_isOpen_sdiff_lt (measure_ne_top ν s) hε
      refine ⟨G, hsG, hGo, ?_⟩
      calc
        ν G = ν (G \ s) + ν s := by
          rw [← measure_union disjoint_sdiff_self_left hs, sdiff_union_of_subset hsG]
        _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ + ν s := by gcongr
        _ = ν s + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := add_comm _ _
    choose G hsG hGo hGbd using hstep
    refine ⟨⋂ n : ℕ, G n, subset_iInter hsG, IsGδ.iInter fun n ↦ (hGo n).isGδ, ?_⟩
    refine le_antisymm ?_ (measure_mono (subset_iInter hsG))
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
    have hn' : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (ε : ℝ≥0∞) :=
      (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans hn.le
    calc
      ν (⋂ k : ℕ, G k) ≤ ν (G n) := measure_mono (iInter_subset G n)
      _ ≤ ν s + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := hGbd n
      _ ≤ ν s + (ε : ℝ≥0∞) := by gcongr
  intro s hs
  let S : ℕ → Set X := disjointed (spanningSets μ)
  have hSm : ∀ n : ℕ, MeasurableSet (S n) :=
    MeasurableSet.disjointed fun n ↦ measurableSet_spanningSets μ n
  have hSdisj : Pairwise (Disjoint on S) := disjoint_disjointed (spanningSets μ)
  have hSuniv : ⋃ n : ℕ, S n = Set.univ := by rw [iUnion_disjointed, iUnion_spanningSets]
  have h_fin_n : ∀ n : ℕ, IsFiniteMeasure (μ.restrict (S n)) := fun n ↦
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top μ n)⟩
  have hHn : ∀ n : ℕ, ∃ H : Set X, s ⊆ H ∧ IsGδ H ∧ μ.restrict (S n) H = μ.restrict (S n) s :=
    fun n ↦ h_finite (μ.restrict (S n)) s hs
  choose H hsH hHG hHμ using hHn
  refine ⟨⋂ n : ℕ, H n, subset_iInter hsH, IsGδ.iInter fun n ↦ hHG n, ?_⟩
  have hH_meas : MeasurableSet (⋂ n : ℕ, H n) :=
    MeasurableSet.iInter fun n ↦ (hHG n).measurableSet
  have h_eq_sum : ∀ (A : Set X), MeasurableSet A → μ A = ∑' n : ℕ, μ (A ∩ S n) := by
    intro A hA
    have hA_eq : A = ⋃ n : ℕ, (A ∩ S n) := by rw [← inter_iUnion, hSuniv, inter_univ]
    conv_lhs => rw [hA_eq]
    exact measure_iUnion (fun i j hij ↦ (hSdisj hij).mono inter_subset_right inter_subset_right)
      fun n ↦ hA.inter (hSm n)
  rw [h_eq_sum (⋂ n : ℕ, H n) hH_meas, h_eq_sum s hs]
  refine tsum_congr fun n ↦ ?_
  have h1 : μ ((⋂ k, H k) ∩ S n) = μ.restrict (S n) (⋂ k, H k) :=
    (Measure.restrict_apply hH_meas).symm
  have h2 : μ (s ∩ S n) = μ.restrict (S n) s := (Measure.restrict_apply hs).symm
  rw [h1, h2]
  exact le_antisymm
    ((measure_mono (iInter_subset H n)).trans (hHμ n).le)
    (measure_mono (subset_iInter hsH))

/-- **Theorem (v)** (`main.tex:83-86`): if `X` is a separable metric space, decomposition `(*)`
exists for every $\sigma$-finite Borel measure vanishing on all singletons. -/
theorem theorem_v {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [SigmaFinite μ] (hsingle : ∀ x : X, μ {x} = 0) :
    HasMeasureCategoryDecomposition μ := by
  refine theorem_ii μ fun D hDc ↦ ?_
  have hD0 : μ D = 0 :=
    (measure_biUnion_null_iff hDc).mpr (fun x _ ↦ hsingle x) |>
      fun h ↦ measure_mono_null (fun x hx ↦ mem_biUnion hx rfl) h
  obtain ⟨H, hDH, hHG, hHμ⟩ := theorem_iv μ D hDc.measurableSet
  exact ⟨H, hDH, hHG, hHμ.trans hD0⟩

/-! ### Specializations of Theorem (iii) / (v) and Sharpness for α = 0 -/

/-- Special case of Theorem `(iii)` (`main.tex:59`): Lebesgue measure on `ℝ` admits
decomposition `(*)`. -/
theorem theorem_iii_real :
    HasMeasureCategoryDecomposition (volume : Measure ℝ) :=
  theorem_v volume fun _ ↦ Real.volume_singleton

/-- Special case of Theorem `(iii)` (`main.tex:59`): Lebesgue measure on $n$-dimensional Euclidean
space `EuclideanSpace ℝ (Fin n)` (`0 < n`) admits decomposition `(*)`. -/
theorem theorem_iii_euclidean {n : ℕ} [NeZero n] :
    HasMeasureCategoryDecomposition (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  theorem_v volume fun x ↦ measure_singleton x

/-- Special case of Theorem `(iii)` (`main.tex:59`): linear (`1`-dimensional Hausdorff) measure
in the plane `EuclideanSpace ℝ (Fin 2)` admits decomposition `(*)`. -/
theorem theorem_iii_plane_linear :
    HasMeasureCategoryDecomposition (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) :=
  theorem_iii zero_lt_one

/-- Sharpness for `α = 0` in Theorem `(iii)`: $0$-dimensional Hausdorff measure on `ℝ` is
counting measure (`μH[0] {x} = 1`), so it does not admit decomposition `(*)`. -/
theorem not_theorem_iii_zero :
    ¬ HasMeasureCategoryDecomposition (μH[0] : Measure ℝ) := by
  rintro ⟨H, K, hHK, hH0, hKm⟩
  have hH_empty : H = ∅ := by
    ext x; simp only [mem_empty_iff_false, iff_false]
    intro hxH
    have h1 : (1 : ℝ≥0∞) ≤ (μH[0] : Measure ℝ) {x} := by
      rw [Measure.hausdorffMeasure_apply]
      refine le_iSup₂_of_le 1 one_pos ?_
      refine le_iInf fun t ↦ le_iInf fun hxt ↦ le_iInf fun _ ↦ ?_
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hxt (mem_singleton x))
      have hne : (t n).Nonempty := ⟨x, hn⟩
      calc
        (1 : ℝ≥0∞) = ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (0 : ℝ) := by simp [hne]
        _ ≤ ∑' k : ℕ, ⨆ (_ : (t k).Nonempty), Metric.ediam (t k) ^ (0 : ℝ) :=
          le_tsum (fun k ↦ ⨆ (_ : (t k).Nonempty), Metric.ediam (t k) ^ (0 : ℝ)) n
    have h0 : (μH[0] : Measure ℝ) {x} = 0 := measure_mono_null (singleton_subset_iff.mpr hxH) hH0
    exact (one_pos.ne' (le_antisymm (h0 ▸ h1) zero_le)).elim
  have hK_univ : K = Set.univ := by simpa [hH_empty] using hHK
  rw [hK_univ] at hKm; exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty hKm


universe u

/-! ### Weakly Inaccessible Cardinals and Ulam's Theorem -/

/-- A cardinal `κ` is *weakly inaccessible* (`main.tex:90`, Footnote 11) if `ℵ₀ < κ`, `κ` is
regular (`κ.IsRegular`), and `κ` is a limit cardinal (`Order.IsSuccLimit κ`). -/
@[expose, nolint defsWithUnderscore] def IsWeaklyInaccessible (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ κ.IsRegular ∧ Order.IsSuccLimit κ

lemma isWeaklyInaccessible_def (κ : Cardinal.{u}) :
    IsWeaklyInaccessible κ = (ℵ₀ < κ ∧ κ.IsRegular ∧ Order.IsSuccLimit κ) := rfl

@[simp, grind =]
lemma isWeaklyInaccessible_iff {κ : Cardinal.{u}} :
    IsWeaklyInaccessible κ ↔ ℵ₀ < κ ∧ κ.IsRegular ∧ Order.IsSuccLimit κ := Iff.rfl

private lemma countable_of_pairwiseDisjoint_measure_pos {I X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : I → Set X}
    (hAm : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A))
    (hpos : ∀ i, 0 < μ (A i)) : Countable I := by
  let S : ℕ → Set I := fun n ↦ {i : I | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ (A i)}
  have hcov : (Set.univ : Set I) = ⋃ n : ℕ, S n := by
    ext i; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff, S]
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (hpos i).ne'
    exact ⟨n, (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans hn.le⟩
  have hfin : ∀ n : ℕ, (S n).Finite := by
    intro n
    by_contra hinf
    have hinf' : (S n).Infinite := hinf
    obtain ⟨N, hN⟩ := exists_nat_gt ((μ Set.univ * ((n + 1 : ℕ) : ℝ≥0∞)).toNNReal)
    obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq (N + 1)
    have hsum_le : (F.card : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ Set.univ := by
      have h1 : (F.card : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ∑ i ∈ F, μ (A i) := by
        calc
          (F.card : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
              = ∑ _i ∈ F, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            simp [Finset.sum_const, _root_.nsmul_eq_mul]
          _ ≤ ∑ i ∈ F, μ (A i) := Finset.sum_le_sum fun i hi ↦ hFS hi
      have h2 : ∑ i ∈ F, μ (A i) = μ (⋃ i ∈ F, A i) := by
        symm
        exact measure_biUnion_finset (fun a _ b _ hab ↦ hdisj hab) (fun a _ ↦ hAm a)
      calc
        (F.card : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ (⋃ i ∈ F, A i) := h2 ▸ h1
        _ ≤ μ Set.univ := measure_mono (subset_univ _)
    have hne0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hntop : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (n + 1)
    have hcard_le : (F.card : ℝ≥0∞) ≤ μ Set.univ * ((n + 1 : ℕ) : ℝ≥0∞) := by
      calc
        (F.card : ℝ≥0∞) = (F.card : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞) := by
          rw [mul_assoc, ENNReal.inv_mul_cancel hne0 hntop, mul_one]
        _ ≤ μ Set.univ * ((n + 1 : ℕ) : ℝ≥0∞) := mul_le_mul_of_nonneg_right hsum_le zero_le
    have htot_fin : μ Set.univ * ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top μ Set.univ) hntop
    have hcard_nn : (F.card : ℝ≥0) ≤ (μ Set.univ * ((n + 1 : ℕ) : ℝ≥0∞)).toNNReal := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal htot_fin, ENNReal.coe_natCast]
      exact hcard_le
    have hlt_nat : F.card < N := by
      exact_mod_cast (hcard_nn.trans_lt hN : (F.card : ℝ≥0) < (N : ℝ≥0))
    omega
  have hcnt : (Set.univ : Set I).Countable := hcov ▸ countable_iUnion fun n ↦ (hfin n).countable
  exact countable_univ_iff.mp hcnt

private noncomputable def measure_of_disjoint_top {I X : Type*} (μ : @Measure X ⊤)
    {A : I → Set X} (hdisj : Pairwise (Disjoint on A)) :
    @Measure I ⊤ :=
  @Measure.ofMeasurable I ⊤ (fun S _ ↦ μ (⋃ i ∈ S, A i))
    (by simp)
    (fun f _ hfdisj ↦ by
      let _ : MeasurableSpace X := ⊤
      have hf' : Pairwise (Disjoint on fun n ↦ ⋃ i ∈ f n, A i) := by
        intro m n hmn; change Disjoint (⋃ i ∈ f m, A i) (⋃ i ∈ f n, A i); rw [Set.disjoint_left]
        rintro x hx hy; rw [Set.mem_iUnion₂] at hx hy
        obtain ⟨i, hi, hxi⟩ := hx
        obtain ⟨j, hj, hyj⟩ := hy
        have hij : i ≠ j := by rintro rfl; exact Set.disjoint_left.mp (hfdisj hmn) hi hj
        exact Set.disjoint_left.mp (hdisj hij) hxi hyj
      have heq : (⋃ i ∈ ⋃ n, f n, A i) = ⋃ n, ⋃ i ∈ f n, A i := by
        ext x; simp only [mem_iUnion, exists_prop]
        exact ⟨fun ⟨i, ⟨n, hn⟩, hx⟩ ↦ ⟨n, i, hn, hx⟩, fun ⟨n, i, hn, hx⟩ ↦ ⟨i, ⟨n, hn⟩, hx⟩⟩
      rw [heq]
      exact measure_iUnion hf' (fun _ ↦ trivial))

private lemma measure_of_disjoint_top_apply {I X : Type*} (μ : @Measure X ⊤)
    {A : I → Set X} (hdisj : Pairwise (Disjoint on A)) (S : Set I) :
    measure_of_disjoint_top μ hdisj S = μ (⋃ i ∈ S, A i) := by
  unfold measure_of_disjoint_top
  exact @Measure.ofMeasurable_apply I ⊤ _ _ _ S trivial

/-- Monotonicity of `CardinalHasMeasureZero`: if `m₁ ≤ m₂` and `m₂` has measure zero, then `m₁`
has measure zero. -/
theorem cardinalHasMeasureZero_mono {m₁ m₂ : Cardinal.{u}} (hle : m₁ ≤ m₂)
    (hm₂ : CardinalHasMeasureZero m₂) : CardinalHasMeasureZero m₁ := by
  intro Y₁ hY₁ μ₁ hfin hsingle
  let Y₂ : Type u := m₂.out
  have hY₂ : #Y₂ = m₂ := Cardinal.mk_out m₂
  have hle' : m₁ ≤ #(Set.univ : Set Y₂) := by simpa [Y₂, hY₂] using hle
  obtain ⟨p, _, hp⟩ := Cardinal.le_mk_iff_exists_subset.mp hle'
  obtain ⟨e⟩ := Cardinal.eq.mp (hY₁.trans hp.symm)
  let f : Y₁ → Y₂ := fun y₁ ↦ (e y₁).1
  have hf_inj : Function.Injective f := fun a b h ↦ e.injective (Subtype.ext h)
  let ν : @Measure Y₂ ⊤ := @Measure.map Y₁ Y₂ ⊤ ⊤ f μ₁
  have hf_meas : @Measurable Y₁ Y₂ ⊤ ⊤ f := fun _ _ ↦ trivial
  have hν_fin : @IsFiniteMeasure Y₂ ⊤ ν := @Measure.isFiniteMeasure_map Y₁ Y₂ ⊤ ⊤ μ₁ hfin f
  have hν_single : ∀ y₂ : Y₂, ν {y₂} = 0 := by
    intro y₂; rw [@Measure.map_apply Y₁ Y₂ ⊤ ⊤ μ₁ f hf_meas {y₂} trivial]
    by_cases hy : ∃ y₁ : Y₁, f y₁ = y₂
    · obtain ⟨y₁, rfl⟩ := hy
      have hpre : f ⁻¹' {f y₁} = {y₁} := by
        ext z; simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ hf_inj h, fun h ↦ h ▸ rfl⟩
      rw [hpre]; exact hsingle y₁
    · have hpre : f ⁻¹' {y₂} = ∅ := by
        ext z; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro hz; exact hy ⟨z, hz⟩
      rw [hpre, measure_empty]
  have hν0 : ν = 0 := hm₂ Y₂ hY₂ ν hν_fin hν_single
  have hμ_univ : μ₁ Set.univ = 0 := by
    have h1 : ν Set.univ = 0 := by simp [hν0]
    rwa [@Measure.map_apply Y₁ Y₂ ⊤ ⊤ μ₁ f hf_meas Set.univ trivial, preimage_univ] at h1
  exact (@Measure.measure_univ_eq_zero Y₁ ⊤ μ₁).mp hμ_univ

/-- **Ulam's theorem** (`main.tex:90`, [11]): every cardinal `m` such that no cardinal `κ ≤ m` is
weakly inaccessible has measure zero. -/
theorem ulam_cardinalHasMeasureZero_of_forall_le_not_isWeaklyInaccessible
    {m : Cardinal.{u}} (hm : ∀ κ ≤ m, ¬ IsWeaklyInaccessible κ) :
    CardinalHasMeasureZero m := by
  by_contra hm_not
  let S : Set Cardinal.{u} := {c : Cardinal.{u} | ¬ CardinalHasMeasureZero c}
  have hm_mem : m ∈ S := hm_not
  have hwf : WellFounded ((· < ·) : Cardinal.{u} → Cardinal.{u} → Prop) := wellFounded_lt
  let κ : Cardinal.{u} := WellFounded.min hwf S ⟨m, hm_mem⟩
  have hκ_mem : κ ∈ S := WellFounded.min_mem hwf S ⟨m, hm_mem⟩
  have hκ_le : κ ≤ m := not_lt.mp (WellFounded.not_lt_min hwf S hm_mem)
  have hmin : ∀ c < κ, CardinalHasMeasureZero c := by
    intro c hc
    by_contra hc_not
    exact WellFounded.not_lt_min hwf S hc_not hc
  have h_not_inacc : ¬ IsWeaklyInaccessible κ := hm κ hκ_le
  dsimp only [S] at hκ_mem; rw [mem_ofPred_eq, cardinalHasMeasureZero_iff] at hκ_mem
  push Not at hκ_mem
  obtain ⟨Y, hYcard, μ, hμfin, hμsingle, hμne0⟩ := hκ_mem
  have hμpos : 0 < μ Set.univ :=
    pos_iff_ne_zero.mpr fun h ↦ hμne0 ((@Measure.measure_univ_eq_zero Y ⊤ μ).mp h)
  -- 1. `ℵ₀ < κ`
  have h_aleph0_lt : ℵ₀ < κ := by
    by_contra hle
    have hle' : κ ≤ ℵ₀ := not_lt.mp hle
    have hcnt : Countable Y := by
      have hle_emb : #Y ≤ #(ULift.{u, 0} ℕ) := by simpa using hYcard.trans_le hle'
      obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle_emb
      exact f.injective.countable
    have h0 : μ Set.univ = 0 := by
      let _ : MeasurableSpace Y := ⊤
      have : (Set.univ : Set Y) = ⋃ y : Y, ({y} : Set Y) := by ext y; simp
      rw [this]; exact measure_iUnion_null hμsingle
    exact hμpos.ne' h0
  -- Transport `μ` to `Z := κ.ord.ToType`
  let Z := κ.ord.ToType
  have hZcard : #Z = κ := by simp [Z]
  obtain ⟨e⟩ := Cardinal.eq.mp (hYcard.trans hZcard.symm)
  let μZ : @Measure Z ⊤ := @Measure.map Y Z ⊤ ⊤ e μ
  have he_meas : @Measurable Y Z ⊤ ⊤ e := fun _ _ ↦ trivial
  have hμZ_fin : @IsFiniteMeasure Z ⊤ μZ := @Measure.isFiniteMeasure_map Y Z ⊤ ⊤ μ hμfin e
  have hμZ_pos : 0 < μZ Set.univ := by
    rwa [@Measure.map_apply Y Z ⊤ ⊤ μ e he_meas Set.univ trivial, preimage_univ]
  have hμZ_single : ∀ z : Z, μZ {z} = 0 := by
    intro z; rw [@Measure.map_apply Y Z ⊤ ⊤ μ e he_meas {z} trivial]
    have hpre : e ⁻¹' {z} = {e.symm z} := by ext y; simp [Equiv.eq_symm_apply]
    rw [hpre]; exact hμsingle (e.symm z)
  have hμZ_lt : ∀ {T : Set Z}, #T < κ → μZ T = 0 := by
    intro T hT
    have hT_disj : Pairwise (Disjoint on fun a : T ↦ ({a.1} : Set Z)) := fun a b hab ↦
      disjoint_singleton.mpr (fun h ↦ hab (Subtype.ext h))
    let ν : @Measure T ⊤ := measure_of_disjoint_top μZ hT_disj
    have hν_apply : ∀ U : Set T, ν U = μZ (Subtype.val '' U) := fun U ↦ by
      dsimp only [ν]; rw [measure_of_disjoint_top_apply μZ hT_disj U]; congr 1; ext z; simp
    have hν_fin : @IsFiniteMeasure T ⊤ ν :=
      ⟨by
        rw [hν_apply]
        exact lt_of_le_of_lt (measure_mono (subset_univ _)) (@measure_lt_top Z ⊤ μZ hμZ_fin univ)⟩
    have hν_single : ∀ a : T, ν {a} = 0 := fun a ↦ by
      rw [hν_apply, image_singleton]; exact hμZ_single a.1
    have hν0 : ν = 0 := hmin (#T) hT T rfl ν hν_fin hν_single
    have h1 : ν Set.univ = 0 := by simp [hν0]
    rwa [hν_apply, Subtype.coe_image_univ] at h1
  -- 2. `κ.IsRegular`
  have h_reg : κ.IsRegular := by
    rw [Cardinal.isRegular_iff]
    refine ⟨h_aleph0_lt.le, ?_⟩
    by_contra hcof_lt
    have hcof_lt' : κ.ord.cof < κ := not_le.mp hcof_lt
    have hZ_cof : ¬ κ ≤ Order.cof Z := by
      rw [← Ordinal.cof_type Z]; exact not_le.mpr (by simpa [Z] using hcof_lt')
    rw [Order.le_cof_iff] at hZ_cof
    push Not at hZ_cof
    obtain ⟨s, hs_cof, hs_card⟩ := hZ_cof
    let f' : s → Set Z := fun b ↦ {z : Z | z ≤ b.1 ∧ ∀ a : s, a < b → ¬ z ≤ a.1}
    have hf'_disj : Pairwise (Disjoint on f') := by
      intro a b hab; change Disjoint (f' a) (f' b); rw [Set.disjoint_left]
      intro z hza hzb
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact hzb.2 a hlt hza.1
      · exact hza.2 b hlt hzb.1
    have hf'_cov : (⋃ b : s, f' b) = Set.univ := by
      ext z; simp only [mem_iUnion, mem_univ, iff_true]
      have hne : {b : s | z ≤ b.1}.Nonempty := by
        obtain ⟨b, hbs, hzb⟩ := hs_cof z
        exact ⟨⟨b, hbs⟩, hzb⟩
      let b₀ : s := WellFounded.min wellFounded_lt {b : s | z ≤ b.1} hne
      have hb₀_mem : z ≤ b₀.1 := WellFounded.min_mem wellFounded_lt {b : s | z ≤ b.1} hne
      refine ⟨b₀, hb₀_mem, fun a ha hza ↦ ?_⟩
      exact WellFounded.not_lt_min wellFounded_lt {b : s | z ≤ b.1} hza ha
    have hf'_null : ∀ b : s, μZ (f' b) = 0 := by
      intro b
      apply hμZ_lt
      have hsub : f' b ⊆ Set.Iic b.1 := fun _ hz ↦ hz.1
      have hIic : Set.Iic b.1 = insert b.1 (Set.Iio b.1) := by ext z; simp [le_iff_lt_or_eq]
      have hcard_Iio : #(Set.Iio b.1) < κ :=
        (Cardinal.mk_Iio_lt b.1 (by simp [Z])).trans_eq hZcard
      have hcard_Iic : #(Set.Iic b.1) < κ := by
        rw [hIic]
        exact (Cardinal.mk_insert_le).trans_lt
          (Cardinal.add_lt_of_lt h_aleph0_lt.le hcard_Iio
            (Cardinal.one_lt_aleph0.trans h_aleph0_lt))
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt hcard_Iic
    let ν : @Measure s ⊤ := measure_of_disjoint_top μZ hf'_disj
    have hν_apply : ∀ U : Set s, ν U = μZ (⋃ b ∈ U, f' b) := fun U ↦ by
      dsimp only [ν]; exact measure_of_disjoint_top_apply μZ hf'_disj U
    have hν_fin : @IsFiniteMeasure s ⊤ ν :=
      ⟨by
        rw [hν_apply]
        exact lt_of_le_of_lt (measure_mono (subset_univ _)) (@measure_lt_top Z ⊤ μZ hμZ_fin univ)⟩
    have hν_single : ∀ b : s, ν {b} = 0 := fun b ↦ by
      rw [hν_apply]; simpa using hf'_null b
    have hν0 : ν = 0 := hmin (#s) hs_card s rfl ν hν_fin hν_single
    have h1 : ν Set.univ = 0 := by simp [hν0]
    rw [hν_apply] at h1
    have huniv : (⋃ b ∈ (Set.univ : Set s), f' b) = Set.univ := by simpa using hf'_cov
    rw [huniv] at h1; exact hμZ_pos.ne' h1
  -- 3. `Order.IsSuccLimit κ`
  have h_lim : Order.IsSuccLimit κ := by
    by_contra hnotlim
    rw [Order.not_isSuccLimit_iff] at hnotlim
    have hnotmin : ¬ IsMin κ := fun hmin_κ ↦
      (Cardinal.aleph0_pos.trans h_aleph0_lt).not_ge (hmin_κ zero_le)
    have hnotpre : ¬ Order.IsSuccPrelimit κ := hnotlim.resolve_left hnotmin
    rw [Order.not_isSuccPrelimit_iff] at hnotpre
    obtain ⟨c, hc_cov⟩ := hnotpre
    have hsucc : Order.succ c = κ := hc_cov.succ_eq
    have hc_lt : c < κ := hc_cov.lt
    have hc_aleph0 : ℵ₀ ≤ c := by
      by_contra hlt
      have hlt' : c < ℵ₀ := not_le.mp hlt
      have hlt1 : c + 1 < ℵ₀ := Cardinal.add_lt_aleph0 hlt' Cardinal.one_lt_aleph0
      obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hlt'
      have hlt2 : (n : Cardinal.{u}) < (n : Cardinal.{u}) + 1 := by
        exact_mod_cast Nat.lt_succ_self n
      have hκ_le1 : κ ≤ (n : Cardinal.{u}) + 1 := hc_cov.ge_of_gt hlt2
      exact (h_aleph0_lt.trans (hκ_le1.trans_lt hlt1)).false
    let I := c.out
    have hIcard : #I = c := Cardinal.mk_out c
    have hg_exists : ∀ β : Z, ∃ g : Set.Iio β → I, Function.Injective g := by
      intro β
      have hIio_lt : #(Set.Iio β) < κ := (Cardinal.mk_Iio_lt β (by simp [Z])).trans_eq hZcard
      have hIio_le : #(Set.Iio β) ≤ c := Order.lt_succ_iff.mp (hsucc.symm ▸ hIio_lt)
      obtain ⟨f⟩ := (Cardinal.le_def _ _).mp (hIcard.symm ▸ hIio_le)
      exact ⟨f, f.injective⟩
    choose g hg_inj using hg_exists
    let A : I → Z → Set Z := fun ξ α ↦ {β : Z | ∃ h : α < β, g β ⟨α, h⟩ = ξ}
    have hA_row_disj : ∀ ξ : I, Pairwise (Disjoint on A ξ) := by
      intro ξ α₁ α₂ hne; change Disjoint (A ξ α₁) (A ξ α₂); rw [Set.disjoint_left]
      rintro β ⟨h1, hg1⟩ ⟨h2, hg2⟩
      have h_eq := hg_inj β (hg1.trans hg2.symm)
      exact hne (congrArg Subtype.val h_eq)
    have hA_col_disj : ∀ α : Z, Pairwise (Disjoint on fun ξ ↦ A ξ α) := by
      intro α ξ₁ ξ₂ hne; change Disjoint (A ξ₁ α) (A ξ₂ α); rw [Set.disjoint_left]
      rintro β ⟨h1, hg1⟩ ⟨_, hg2⟩; exact hne (hg1.symm.trans hg2)
    have hA_col_cov : ∀ α : Z, (Set.univ \ ⋃ ξ : I, A ξ α) ⊆ Set.Iic α := by
      intro α β hβ
      by_contra hnot
      have hlt : α < β := not_le.mp hnot
      exact hβ.2 (mem_iUnion.mpr ⟨g β ⟨α, hlt⟩, hlt, rfl⟩)
    have hA_col_pos : ∀ α : Z, ∃ ξ : I, 0 < μZ (A ξ α) := by
      intro α
      let ν : @Measure I ⊤ := measure_of_disjoint_top μZ (hA_col_disj α)
      have hν_apply : ∀ S : Set I, ν S = μZ (⋃ ξ ∈ S, A ξ α) := fun S ↦ by
        dsimp only [ν]; exact measure_of_disjoint_top_apply μZ (hA_col_disj α) S
      have hν_fin : @IsFiniteMeasure I ⊤ ν :=
        ⟨by
          rw [hν_apply]
          exact lt_of_le_of_lt (measure_mono (subset_univ _)) (@measure_lt_top Z ⊤ μZ hμZ_fin univ)⟩
      have hν_univ : 0 < ν Set.univ := by
        rw [hν_apply]
        have hcomp0 : μZ (Set.univ \ ⋃ ξ : I, A ξ α) = 0 := by
          apply hμZ_lt
          have hsub := hA_col_cov α
          have hIic : Set.Iic α = insert α (Set.Iio α) := by ext z; simp [le_iff_lt_or_eq]
          have hcard_Iio : #(Set.Iio α) < κ :=
            (Cardinal.mk_Iio_lt α (by simp [Z])).trans_eq hZcard
          have hcard_Iic : #(Set.Iic α) < κ := by
            rw [hIic]
            exact Cardinal.mk_insert_le.trans_lt
              (Cardinal.add_lt_of_lt h_aleph0_lt.le hcard_Iio
                (Cardinal.one_lt_aleph0.trans h_aleph0_lt))
          exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt hcard_Iic
        have h_eq_univ : μZ (⋃ ξ : I, A ξ α) = μZ Set.univ := by
          have hun : (⋃ ξ : I, A ξ α) ∪ (Set.univ \ ⋃ ξ : I, A ξ α) = Set.univ := by
            ext z; simp only [mem_union, Set.mem_sdiff, mem_univ, true_and]; tauto
          calc
            μZ (⋃ ξ : I, A ξ α) = μZ (⋃ ξ : I, A ξ α) + μZ (Set.univ \ ⋃ ξ : I, A ξ α) := by
              rw [hcomp0, add_zero]
            _ = μZ ((⋃ ξ : I, A ξ α) ∪ (Set.univ \ ⋃ ξ : I, A ξ α)) := by
              let _ : MeasurableSpace Z := ⊤
              exact (measure_union (m := ⊤) disjoint_sdiff_self_right trivial).symm
            _ = μZ Set.univ := by rw [hun]
        have h2 : (⋃ ξ ∈ (Set.univ : Set I), A ξ α) = ⋃ ξ : I, A ξ α := by simp
        rw [h2, h_eq_univ]; exact hμZ_pos
      by_contra h_all0
      push Not at h_all0
      have hν_single : ∀ ξ : I, ν {ξ} = 0 := fun ξ ↦ by
        rw [hν_apply]; simpa using le_antisymm (h_all0 ξ) zero_le
      have hν0 : ν = 0 := hmin c hc_lt I hIcard ν hν_fin hν_single
      simp [hν0] at hν_univ
    choose ξ₀ hξ₀_pos using hA_col_pos
    have h_exists_uncountable : ∃ ξ : I, ¬ {α : Z | ξ₀ α = ξ}.Countable := by
      by_contra h_all_cnt
      push Not at h_all_cnt
      have hcov_Z : (Set.univ : Set Z) = ⋃ ξ : I, {α : Z | ξ₀ α = ξ} := by ext α; simp
      have hle_sum : #Z ≤ Cardinal.sum (fun ξ : I ↦ #({α : Z | ξ₀ α = ξ})) := by
        calc
          #Z = #(Set.univ : Set Z) := by simp
          _ = #(⋃ ξ : I, {α : Z | ξ₀ α = ξ}) := by rw [hcov_Z]
          _ ≤ Cardinal.sum (fun ξ : I ↦ #({α : Z | ξ₀ α = ξ})) := Cardinal.mk_iUnion_le_sum_mk
      have hle_mul : Cardinal.sum (fun ξ : I ↦ #({α : Z | ξ₀ α = ξ})) ≤ c * ℵ₀ := by
        calc
          Cardinal.sum (fun ξ : I ↦ #({α : Z | ξ₀ α = ξ}))
              ≤ Cardinal.sum (fun _ : I ↦ (ℵ₀ : Cardinal.{u})) :=
            Cardinal.sum_le_sum _ _ fun ξ ↦ Cardinal.le_aleph0_iff_set_countable.mpr (h_all_cnt ξ)
          _ = #I * ℵ₀ := Cardinal.sum_const' I ℵ₀
          _ = c * ℵ₀ := by rw [hIcard]
      have hc_mul : c * ℵ₀ = c := Cardinal.mul_eq_left hc_aleph0 hc_aleph0 Cardinal.aleph0_ne_zero
      have hlt_κ : #Z < κ := (hle_sum.trans hle_mul).trans_lt (by simpa [hc_mul] using hc_lt)
      exact hlt_κ.ne hZcard
    obtain ⟨ξstar, hF_uncountable⟩ := h_exists_uncountable
    let F := {α : Z | ξ₀ α = ξstar}
    let _ : MeasurableSpace Z := ⊤
    have hF_cnt : Countable F :=
      countable_of_pairwiseDisjoint_measure_pos (I := F) (μ := μZ)
        (fun _ ↦ trivial)
        (fun a b hab ↦ hA_row_disj ξstar (fun h ↦ hab (Subtype.ext h)))
        (fun a ↦ by
          have ha : ξ₀ a.1 = ξstar := a.2
          rw [← ha]
          exact hξ₀_pos a.1)
    exact hF_uncountable (countable_coe_iff.mp hF_cnt)
  exact h_not_inacc ⟨h_aleph0_lt, h_reg, h_lim⟩

/-- **Ulam's theorem** (`main.tex:90`, [11]): every cardinal strictly less than a weakly
inaccessible cardinal `θ` has measure zero. -/
theorem ulam_cardinalHasMeasureZero_of_lt_isWeaklyInaccessible {m θ : Cardinal.{u}}
    (_hθ : IsWeaklyInaccessible θ)
    (hfirst : ∀ κ < θ, ¬ IsWeaklyInaccessible κ) (hm : m < θ) :
    CardinalHasMeasureZero m :=
  ulam_cardinalHasMeasureZero_of_forall_le_not_isWeaklyInaccessible
    fun κ hκ ↦ hfirst κ (hκ.trans_lt hm)

/-! ### Helper Lemmas on Countable Cardinals, Finite Measures, and Subspace Meagre Sets -/

/-- Every cardinal `≤ ℵ₀` (in any universe) has measure zero. -/
theorem cardinalHasMeasureZero_of_le_aleph0 {m : Cardinal.{u}} (hm : m ≤ ℵ₀) :
    CardinalHasMeasureZero m := by
  intro Y hY μ _ hsingle
  have hle : #Y ≤ #(ULift.{u, 0} ℕ) := by simpa using hY.trans_le hm
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle
  have : Countable Y := f.injective.countable
  let _ : MeasurableSpace Y := ⊤
  have huniv : μ Set.univ = 0 := by
    have : (Set.univ : Set Y) = ⋃ y : Y, ({y} : Set Y) := by ext y; simp
    rw [this]; exact measure_iUnion_null hsingle
  exact (@Measure.measure_univ_eq_zero Y ⊤ μ).mp huniv

/-- If `m` has measure zero, then `m * ℵ₀` has measure zero. -/
theorem cardinalHasMeasureZero_mul_aleph0 {m : Cardinal.{u}} (hm : CardinalHasMeasureZero m) :
    CardinalHasMeasureZero (m * ℵ₀) := by
  rcases le_or_gt (ℵ₀ : Cardinal.{u}) m with hge | hlt
  · simpa [Cardinal.mul_eq_left hge hge Cardinal.aleph0_ne_zero] using hm
  · apply cardinalHasMeasureZero_of_le_aleph0
    exact (mul_le_mul' hlt.le le_rfl).trans (by simp)

/-- Every $\sigma$-finite measure `μ` is mutually absolutely continuous (with identical null sets
on all subsets) with a finite measure `ν`. -/
theorem exists_finiteMeasure_equiv_null {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ∀ s : Set X, ν s = 0 ↔ μ s = 0 := by
  let B : ℕ → Set X := spanningSets μ
  let c : ℕ → ℝ≥0∞ := fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μ (B n) + 1)⁻¹
  let ν : Measure X := Measure.sum fun n : ℕ ↦ c n • μ.restrict (B n)
  have hc_pos : ∀ n : ℕ, 0 < c n := by
    intro n
    have h1 : (2 : ℝ≥0∞)⁻¹ ^ (n + 1) ≠ 0 := pow_ne_zero _ (by simp)
    have h2 : (μ (B n) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr
      (ENNReal.add_ne_top.mpr ⟨(measure_spanningSets_lt_top μ n).ne, ENNReal.one_ne_top⟩)
    exact pos_iff_ne_zero.mpr (mul_ne_zero h1 h2)
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have hsum_apply : ν Set.univ = ∑' n : ℕ, c n * μ (B n) := by
      simp only [ν, Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    have hterm : ∀ n : ℕ, c n * μ (B n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
      intro n
      have hne0 : μ (B n) + 1 ≠ 0 := by simp
      have hntop : μ (B n) + 1 ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨(measure_spanningSets_lt_top μ n).ne, ENNReal.one_ne_top⟩
      have h_le1 : μ (B n) * (μ (B n) + 1)⁻¹ ≤ 1 := by
        calc
          μ (B n) * (μ (B n) + 1)⁻¹ ≤ (μ (B n) + 1) * (μ (B n) + 1)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_add_right le_rfl) zero_le
          _ = 1 := ENNReal.mul_inv_cancel hne0 hntop
      calc
        c n * μ (B n) = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μ (B n) * (μ (B n) + 1)⁻¹) := by ring
        _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left h_le1 zero_le
        _ ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
          rw [mul_one, pow_succ]; exact mul_le_of_le_one_right zero_le (by simp)
    have hgeom : ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n < ⊤ := by
      rw [ENNReal.tsum_geometric]; exact ENNReal.inv_lt_top.mpr (by simp)
    exact (hsum_apply ▸ tsum_le_tsum hterm).trans_lt hgeom
  refine ⟨ν, hν_fin, fun s ↦ ⟨fun hνs ↦ ?_, fun hμs ↦ ?_⟩⟩
  · have hpart : ∀ n : ℕ, μ (s ∩ B n) = 0 := by
      intro n
      have hle : c n * μ (s ∩ B n) ≤ ν s := by
        calc
          c n * μ (s ∩ B n) = (c n • μ.restrict (B n)) s := by
            rw [smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_spanningSets μ n)]
          _ ≤ ν s := Measure.le_sum (fun k ↦ c k • μ.restrict (B k)) n s
      have hmul0 : c n * μ (s ∩ B n) = 0 := le_antisymm (hle.trans hνs.le) zero_le
      exact (mul_eq_zero.mp hmul0).resolve_left (hc_pos n).ne'
    have hcov : s = ⋃ n : ℕ, s ∩ B n := by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    rw [hcov]; exact measure_iUnion_null hpart
  · have hνs_le : ν s ≤ 0 := by
      let T : Set X := toMeasurable μ s
      have hTm : MeasurableSet T := measurableSet_toMeasurable μ s
      have hT0 : μ T = 0 := by simpa [T] using hμs
      have hsum0 : ∑' n : ℕ, (c n • μ.restrict (B n)) T = 0 := by
        refine tsum_eq_zero_iff.mpr fun n ↦ ?_
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply hTm]
        have hsub0 : μ (T ∩ B n) = 0 :=
          le_antisymm ((measure_mono inter_subset_left).trans hT0.le) zero_le
        simp [hsub0]
      calc
        ν s ≤ ν T := measure_mono (subset_toMeasurable μ s)
        _ = ∑' n : ℕ, (c n • μ.restrict (B n)) T := Measure.sum_apply _ hTm
        _ = 0 := hsum0
    exact le_antisymm hνs_le zero_le

/-- If `A` is nowhere dense in a subspace `S : Set X`, then `(Subtype.val '' A)` is nowhere dense
in `X`. -/
theorem isNowhereDense_subtype_image {X : Type*} [TopologicalSpace X] {S : Set X} {A : Set S}
    (hA : IsNowhereDense A) : IsNowhereDense (Subtype.val '' A) := by
  change interior (closure (Subtype.val '' A)) = ∅
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  let U : Set X := interior (closure (Subtype.val '' A))
  have hU_open : IsOpen U := isOpen_interior
  have hU_sub : U ⊆ closure (Subtype.val '' A) := interior_subset
  have hpre_open : IsOpen (Subtype.val ⁻¹' U : Set S) := hU_open.preimage continuous_subtype_val
  have hpre_sub : (Subtype.val ⁻¹' U : Set S) ⊆ closure A := by
    intro y hy
    have hy' : y.1 ∈ closure (Subtype.val '' A) := hU_sub hy
    rw [_root_.mem_closure_iff]
    intro V hV hyV
    obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hV
    have hyW : y.1 ∈ W := hyV
    obtain ⟨z, hzW, hzA⟩ := _root_.mem_closure_iff.mp hy' W hW_open hyW
    rcases hzA with ⟨w, hwA, rfl⟩
    exact ⟨w, hzW, hwA⟩
  have hpre_empty : (Subtype.val ⁻¹' U : Set S) = ∅ := by
    rw [← Set.subset_empty_iff, ← show interior (closure A) = ∅ from hA]
    exact interior_maximal hpre_sub hpre_open
  have hdisj : Disjoint U (Subtype.val '' A) := by
    rw [Set.disjoint_left]
    rintro z hzU ⟨y, _, rfl⟩
    have hy_mem : y ∈ (Subtype.val ⁻¹' U : Set S) := hzU
    rw [hpre_empty] at hy_mem; exact hy_mem
  have hx_cl : x ∈ closure (Subtype.val '' A) := hU_sub hx
  obtain ⟨z, hzU, hzA⟩ := _root_.mem_closure_iff.mp hx_cl U hU_open hx
  exact Set.disjoint_left.mp hdisj hzU hzA

/-- If `K` is meagre in a subspace `S : Set X`, then `(Subtype.val '' K)` is meagre in `X`. -/
theorem isMeagre_subtype_image {X : Type*} [TopologicalSpace X] {S : Set X} {K : Set S}
    (hK : IsMeagre K) : IsMeagre (Subtype.val '' K) := by
  rw [isMeagre_iff_countable_union_isNowhereDense] at hK ⊢
  obtain ⟨F, hF_nd, hF_cnt, hKF⟩ := hK
  refine ⟨(fun A ↦ Subtype.val '' A) '' F, ?_, hF_cnt.image _, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact isNowhereDense_subtype_image (hF_nd A hA)
  · intro x hx
    rcases hx with ⟨y, hyK, rfl⟩
    obtain ⟨A, hAF, hyA⟩ := Set.mem_sUnion.mp (hKF hyK)
    exact Set.mem_sUnion.mpr ⟨Subtype.val '' A, ⟨A, hAF, rfl⟩, ⟨y, hyA, rfl⟩⟩


/-- In a space with measurable singletons, every $\sigma$-finite measure has at most countably
many points of positive measure (`main.tex:111`). -/
theorem sigmaFinite_countable_support_pos {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [SigmaFinite μ] :
    {x : X | 0 < μ {x}}.Countable := by
  obtain ⟨ν, hν_fin, hν_eq⟩ := exists_finiteMeasure_equiv_null μ
  let _ : IsFiniteMeasure ν := hν_fin
  have h_eq : {x : X | 0 < μ {x}} = {x : X | 0 < ν {x}} := by
    ext x; simp only [Set.mem_ofPred_eq, pos_iff_ne_zero, ne_eq, hν_eq]
  rw [h_eq]
  let S : ℕ → Set X := fun n ↦ {x : X | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ν {x}}
  have hcov : {x : X | 0 < ν {x}} = ⋃ n : ℕ, S n := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by simp) hn⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx.ne'
    exact ⟨n, (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans hn.le⟩
  have hfin : ∀ n : ℕ, (S n).Finite := by
    intro n
    by_contra hinf
    have hinf' : (S n).Infinite := hinf
    obtain ⟨N, hN⟩ := exists_nat_gt ((ν Set.univ * ((n + 1 : ℕ) : ℝ≥0∞)).toNNReal)
    obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq (N + 1)
    have hsum_le : (F.card : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ν Set.univ := by
      have h1 : (F.card : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ∑ x ∈ F, ν {x} := by
        calc
          (F.card : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
              = ∑ _x ∈ F, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            simp [Finset.sum_const, _root_.nsmul_eq_mul]
          _ ≤ ∑ x ∈ F, ν {x} := Finset.sum_le_sum fun x hx ↦ hFS hx
      have h2 : ∑ x ∈ F, ν {x} = ν (⋃ x ∈ F, ({x} : Set X)) := by
        symm
        exact measure_biUnion_finset (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
          (fun a _ ↦ measurableSet_singleton a)
      calc
        (F.card : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ν (⋃ x ∈ F, ({x} : Set X)) := h2 ▸ h1
        _ ≤ ν Set.univ := measure_mono (subset_univ _)
    have hne0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hntop : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (n + 1)
    have htot_fin : ν Set.univ * ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top ν Set.univ) hntop
    have hcard_le : (F.card : ℝ≥0∞) ≤ ν Set.univ * ((n + 1 : ℕ) : ℝ≥0∞) := by
      calc
        (F.card : ℝ≥0∞) = (F.card : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞) := by
          rw [mul_assoc, ENNReal.inv_mul_cancel hne0 hntop, mul_one]
        _ ≤ ν Set.univ * ((n + 1 : ℕ) : ℝ≥0∞) := mul_le_mul_of_nonneg_right hsum_le zero_le
    have hcard_nn : (F.card : ℝ≥0) ≤ (ν Set.univ * ((n + 1 : ℕ) : ℝ≥0∞)).toNNReal := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal htot_fin, ENNReal.coe_natCast]
      exact hcard_le
    have hlt_nat : F.card < N := by
      exact_mod_cast (hcard_nn.trans_lt hN : (F.card : ℝ≥0) < (N : ℝ≥0))
    omega
  rw [hcov]; exact Set.countable_iUnion fun n ↦ (hfin n).countable


end Papers.marczewski_sikorski_measure_category_1949
