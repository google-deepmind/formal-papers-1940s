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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Symmetric-Set Effectivity and Unicity of Extensions (Łoś–Marczewski 1949, §§6–7)

This module formalizes §§6–7 of J. Łoś and E. Marczewski, *"Extensions of measure"*
(Fund. Math. 36, 1949, pp. 267–276):

- **Symmetric-set construction (`SymCarrier`, `symImage`, `symSubalgebra`)** and **§6 (i)–(iii)**
  (`liftPosSubset_mem_adjoin`, `symSubalgebra_sandwich`).
- **§6 (iv), `(*)`, and `(**)`** (`proposition_star_of_theorem3`, `proposition_star`,
  `ulam_tarski_theorem`).
- **§7 (i) Examples A and B** (`nonunique_canonical_example_A`, `nonunique_canonical_example_B`).
- **§7 (ii)–(iii) (Jarník)** (`unique_lowerCanonicalExtension`, `unique_upperCanonicalExtension`).
- **§7 (iv)–(v) Sharpness** (`nonunique_lower_when_inner_top`, `nonunique_upper_when_outer_top`).
-/

public section

namespace Papers.los_marczewski_extensions_measure_1949

open scoped ENNReal

/-! ### §6 (i)–(iii). Symmetric Sets `E^*` and Fields `M^*` -/

section SymmetricSets

section AbsDefs

variable {R : Type*} [AddCommGroup R] [LinearOrder R]

/-- The symmetrized carrier `I^* = {x : R // |x| ∈ I}` for a set `I : Set R`. -/
@[nolint defsWithUnderscore] abbrev SymCarrier (I : Set R) : Type _ := {x : R // |x| ∈ I}

/-- The canonical projection `I^* → I`, `x ↦ |x|`. -/
@[nolint defsWithUnderscore, expose] def absProj (I : Set R) (x : SymCarrier I) : I := ⟨|x.1|, x.2⟩

/-- For `E : Set I`, `symImage I E` is the subset `E^* = {x ∈ I^* | |x| ∈ E}` of `I^*`. -/
@[nolint defsWithUnderscore, expose] def symImage (I : Set R) (E : Set I) : Set (SymCarrier I) :=
  (absProj I) ⁻¹' E

/-- Embed `I` itself as the positive subset `{x ∈ I^* | x ∈ I}` of `I^*`. -/
@[nolint defsWithUnderscore, expose] def posSubset (I : Set R) : Set (SymCarrier I) :=
  {x : SymCarrier I | x.1 ∈ I}

/-- View a subset `E : Set I` inside `SymCarrier I` as `{x ∈ I^* | x ∈ I ∧ x ∈ E}`. -/
@[nolint defsWithUnderscore, expose]
def liftPosSubset (I : Set R) (E : Set I) : Set (SymCarrier I) :=
  {x : SymCarrier I | ∃ hx : x.1 ∈ I, ⟨x.1, hx⟩ ∈ E}

theorem liftPosSubset_univ (I : Set R) :
    liftPosSubset I Set.univ = posSubset I := by
  ext x
  simp [liftPosSubset, posSubset]

theorem liftPosSubset_empty (I : Set R) :
    liftPosSubset I ∅ = ∅ := by
  ext x
  simp [liftPosSubset]

theorem liftPosSubset_disjoint {I : Set R} {E₁ E₂ : Set I} (h : Disjoint E₁ E₂) :
    Disjoint (liftPosSubset I E₁) (liftPosSubset I E₂) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp only [Set.mem_inter_iff, liftPosSubset, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro ⟨hx, h1⟩ ⟨_, h2⟩
  exact Set.disjoint_left.mp h h1 h2

theorem liftPosSubset_union (I : Set R) (E₁ E₂ : Set I) :
    liftPosSubset I (E₁ ∪ E₂) = liftPosSubset I E₁ ∪ liftPosSubset I E₂ := by
  ext x
  simp only [liftPosSubset, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, h | h⟩
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
    · exact ⟨hx, Or.inl h⟩
    · exact ⟨hx, Or.inr h⟩

theorem liftPosSubset_iUnion (I : Set R) (s : ℕ → Set I) :
    liftPosSubset I (⋃ n, s n) = ⋃ n, liftPosSubset I (s n) := by
  ext x
  simp only [liftPosSubset, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx, n, hn⟩ ↦ ⟨n, hx, hn⟩, fun ⟨n, hx, hn⟩ ↦ ⟨hx, n, hn⟩⟩

@[simp]
theorem absProj_val (I : Set R) (x : SymCarrier I) :
    ((absProj I x : I) : R) = |x.1| := rfl

theorem absProj_neg (I : Set R) (x : SymCarrier I)
    (hx : |-x.1| ∈ I := by simpa [abs_neg] using x.2) :
    absProj I ⟨-x.1, hx⟩ = absProj I x := by
  ext
  simp

@[simp]
theorem mem_symImage (I : Set R) (E : Set I) (x : SymCarrier I) :
    x ∈ symImage I E ↔ absProj I x ∈ E := Iff.rfl

theorem symImage_iUnion (I : Set R) (B : ℕ → Set I) :
    symImage I (⋃ n, B n) = ⋃ n, symImage I (B n) :=
  Set.preimage_iUnion

/-- **§6 (i)** (`main.tex:246`): `M^*` is a field of subsets of `I^*` (a `BooleanSubalgebra` of
`Set (SymCarrier I)`). -/
@[nolint defsWithUnderscore, expose] def symSubalgebra (I : Set R) (M : BooleanSubalgebra (Set I)) :
    BooleanSubalgebra (Set (SymCarrier I)) where
  carrier := {S : Set (SymCarrier I) | ∃ E ∈ M, S = symImage I E}
  supClosed' := by
    rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩
    exact ⟨E₁ ∪ E₂, M.sup_mem hE₁ hE₂, rfl⟩
  infClosed' := by
    rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩
    exact ⟨E₁ ∩ E₂, M.inf_mem hE₁ hE₂, rfl⟩
  compl_mem' := by
    rintro _ ⟨E, hE, rfl⟩
    exact ⟨Eᶜ, M.compl_mem hE, rfl⟩
  bot_mem' := ⟨∅, M.bot_mem, rfl⟩

end AbsDefs

section OrderedProps

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

theorem absProj_surjective (I : Set R) (hI : ∀ x ∈ I, (0 : R) < x) :
    Function.Surjective (absProj I) := by
  intro y
  have hy_pos : 0 < y.1 := hI y.1 y.2
  refine ⟨⟨y.1, by simp [abs_of_pos hy_pos]⟩, ?_⟩
  ext
  exact abs_of_pos hy_pos

theorem absProj_image_symImage (I : Set R) (hI : ∀ x ∈ I, (0 : R) < x) (E : Set I) :
    absProj I '' symImage I E = E := by
  rw [symImage, Set.image_preimage_eq_iff, Set.range_eq_univ.mpr (absProj_surjective I hI)]
  exact Set.subset_univ E

theorem liftPosSubset_eq_symImage_inter (I : Set R) (hI : ∀ x ∈ I, (0 : R) < x) (E : Set I) :
    liftPosSubset I E = symImage I E ∩ posSubset I := by
  ext x
  constructor
  · rintro ⟨hxI, hxE⟩
    have hx_pos : 0 < x.1 := hI x.1 hxI
    refine ⟨?_, hxI⟩
    change absProj I x ∈ E
    have hproj : absProj I x = ⟨x.1, hxI⟩ := Subtype.ext (abs_of_pos hx_pos)
    rwa [hproj]
  · rintro ⟨hx_sym, hxI⟩
    have hx_pos : 0 < x.1 := hI x.1 hxI
    refine ⟨hxI, ?_⟩
    change absProj I x ∈ E at hx_sym
    have hproj : absProj I x = ⟨x.1, hxI⟩ := Subtype.ext (abs_of_pos hx_pos)
    rwa [← hproj]

/-- **§6 (ii)** (`main.tex:248`): The field `[M^*, I]` contains `M` (every `E ∈ M`, embedded via
`liftPosSubset I E`, belongs to `(symSubalgebra I M).adjoin (posSubset I)`). -/
theorem liftPosSubset_mem_adjoin (I : Set R) (hI : ∀ x ∈ I, (0 : R) < x)
    (M : BooleanSubalgebra (Set I)) {E : Set I} (hE : E ∈ M) :
    liftPosSubset I E ∈ (symSubalgebra I M).adjoin (posSubset I) := by
  rw [BooleanSubalgebra.mem_adjoin_iff]
  refine ⟨symImage I E, ⟨E, hE, rfl⟩, ∅, (symSubalgebra I M).bot_mem, ?_⟩
  rw [liftPosSubset_eq_symImage_inter I hI]
  change symImage I E ∩ posSubset I = (symImage I E ∩ posSubset I) ∪ (∅ ∩ (posSubset I)ᶜ)
  simp

/-- **§6 (iii)** (`main.tex:250`): If `E₁, E₂ ∈ M^*` and `E₁ ⊆ I ⊆ E₂`, then `E₁ = ∅` and
`E₂ = I^*` (`Set.univ`). -/
theorem symSubalgebra_sandwich (I : Set R) (hI : ∀ x ∈ I, (0 : R) < x)
    (M : BooleanSubalgebra (Set I)) {E₁ E₂ : Set (SymCarrier I)}
    (hE₁ : E₁ ∈ symSubalgebra I M) (hE₂ : E₂ ∈ symSubalgebra I M)
    (h1 : E₁ ⊆ posSubset I) (h2 : posSubset I ⊆ E₂) :
    E₁ = ∅ ∧ E₂ = Set.univ := by
  rcases hE₁ with ⟨A₁, _, rfl⟩
  rcases hE₂ with ⟨A₂, _, rfl⟩
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx_abs_pos : 0 < |x.1| := hI |x.1| x.2
    let y : SymCarrier I := ⟨-|x.1|, by simpa [abs_neg, abs_of_pos hx_abs_pos] using x.2⟩
    have hy_mem : y ∈ symImage I A₁ := by
      change absProj I y ∈ A₁
      have heq : absProj I y = absProj I x := by
        ext
        simp [absProj, y, abs_neg, abs_of_pos hx_abs_pos]
      rw [heq]
      exact hx
    have hy_pos : y ∈ posSubset I := h1 hy_mem
    have hy_gt : 0 < -|x.1| := hI (-|x.1|) hy_pos
    exact lt_irrefl (0 : R) (hx_abs_pos.trans (neg_pos.mp hy_gt))
  · apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx_abs_pos : 0 < |x.1| := hI |x.1| x.2
    let y : SymCarrier I := ⟨|x.1|, by simpa [abs_of_pos hx_abs_pos] using x.2⟩
    have hy_pos : y ∈ posSubset I := by
      change |x.1| ∈ I
      exact x.2
    have hy_mem : y ∈ symImage I A₂ := h2 hy_pos
    change absProj I x ∈ A₂
    have heq : absProj I x = absProj I y := by
      ext
      simp [absProj, y, abs_of_pos hx_abs_pos]
    rw [heq]
    exact hy_mem

end OrderedProps

end SymmetricSets

/-! ### §6 (iv). Problem of Effectivity (`(*)` and `(**)`) -/

section Effectivity

/-- The set of positive integers inside `ℤ`. -/
@[nolint defsWithUnderscore, expose] def posIntSet : Set ℤ := {n : ℤ | 0 < n}

@[simp]
theorem mem_posIntSet (n : ℤ) : n ∈ posIntSet ↔ 0 < n := Iff.rfl

theorem posIntSet_pos : ∀ n ∈ posIntSet, (0 : ℤ) < n := fun _ hn ↦ hn

/-- The statement of Theorem 3 as an explicit `Prop` hypothesis for effective implications. -/
@[nolint defsWithUnderscore, expose] def Theorem3Statement : Prop :=
  ∀ {α : Type} [BooleanAlgebra α] {M : BooleanSubalgebra α}
    (μ : BooleanMeasure M) (Z : α),
    outerMeasure μ Z = ⊤ → ∀ {ξ : ℝ≥0∞}, innerMeasure μ Z ≤ ξ →
      ∃ ν : BooleanMeasure (M.adjoin Z),
        IsExtension (M.le_adjoin Z) μ ν ∧ ν ⟨Z, M.mem_adjoin_self Z⟩ = ξ

/-- `Theorem3Statement` holds unconditionally by `theorem3`. -/
theorem theorem3Statement_holds : Theorem3Statement :=
  fun μ Z hinf _ hξ ↦ theorem3 μ Z hinf hξ

private theorem symImage_finite_iff {I : Set ℤ} (hI : ∀ x ∈ I, (0 : ℤ) < x) (E : Set I) :
    (symImage I E).Finite ↔ E.Finite := by
  constructor
  · intro hfin
    rw [← absProj_image_symImage I hI E]
    exact hfin.image (absProj I)
  · intro hfin
    have hsub : symImage I E ⊆ (fun y : I ↦ (⟨y.1, by
        simp [abs_of_pos (hI y.1 y.2)]⟩ : SymCarrier I)) '' E ∪
      (fun y : I ↦ (⟨-y.1, by
        simp [abs_neg, abs_of_pos (hI y.1 y.2)]⟩ : SymCarrier I)) '' E := by
      intro x hx
      rcases le_total 0 x.1 with hx0 | hx0
      · left
        have hx_pos : 0 < x.1 := lt_of_le_of_ne hx0 (by
          intro h0
          have : (0 : ℤ) ∈ I := by simpa [← h0] using x.2
          exact (hI 0 this).false)
        refine ⟨absProj I x, hx, ?_⟩
        ext
        simp [absProj, abs_of_pos hx_pos]
      · right
        refine ⟨absProj I x, hx, ?_⟩
        ext
        simp [absProj, abs_of_nonpos hx0]
    exact ((hfin.image _).union (hfin.image _)).subset hsub

/-- **§6 (iv)** (`main.tex:254-264`): Theorem 3 implies effectively proposition `(*)`:
there exists a finite measure on all subsets of positive integers vanishing on all finite sets. -/
theorem proposition_star_of_theorem3 (hTh3 : Theorem3Statement) :
    ∃ ν : BooleanMeasure (⊤ : BooleanSubalgebra (Set posIntSet)),
      IsFinite ν ∧ ν ⊤ = 1 ∧ ∀ s : Set posIntSet, s.Finite → ν ⟨s, trivial⟩ = 0 := by
  classical
  let Mstar : BooleanSubalgebra (Set (SymCarrier posIntSet)) :=
    symSubalgebra posIntSet ⊤
  let f : Mstar → ℝ≥0∞ := fun E ↦ if (E : Set (SymCarrier posIntSet)).Finite then 0 else ⊤
  let μ : BooleanMeasure Mstar :=
    { toFun := f
      map_bot' := by simp [f]
      map_sup_disjoint' := fun a b _ ↦ by
        change f ⟨(a : Set (SymCarrier posIntSet)) ∪ b, _⟩ = f a + f b
        by_cases ha : (a : Set (SymCarrier posIntSet)).Finite <;>
          by_cases hb : (b : Set (SymCarrier posIntSet)).Finite
        · simp [f, ha, hb, ha.union hb]
        · have hun : ¬ ((a : Set (SymCarrier posIntSet)) ∪ b).Finite :=
            fun h ↦ hb (h.subset Set.subset_union_right)
          simp [f, ha, hb, hun]
        · have hun : ¬ ((a : Set (SymCarrier posIntSet)) ∪ b).Finite :=
            fun h ↦ ha (h.subset Set.subset_union_left)
          simp [f, ha, hb, hun]
        · have hun : ¬ ((a : Set (SymCarrier posIntSet)) ∪ b).Finite :=
            fun h ↦ ha (h.subset Set.subset_union_left)
          simp [f, ha, hb, hun] }
  have hμ_app : ∀ E : Mstar, μ E = f E := fun _ ↦ rfl
  let Z : Set (SymCarrier posIntSet) := posSubset posIntSet
  have hμ_inner : innerMeasure μ Z = 0 := by
    apply le_antisymm _ bot_le
    refine iSup_le fun k ↦ ?_
    have hk_empty : (k.1 : Set (SymCarrier posIntSet)) = ∅ :=
      (symSubalgebra_sandwich posIntSet posIntSet_pos ⊤ k.1.2 Mstar.top_mem k.2
        (Set.subset_univ _)).1
    simp [hμ_app, f, hk_empty]
  have hμ_outer : outerMeasure μ Z = ⊤ := by
    rw [eq_top_iff]
    refine le_iInf fun k ↦ ?_
    have hk_univ : (k.1 : Set (SymCarrier posIntSet)) = Set.univ :=
      (symSubalgebra_sandwich posIntSet posIntSet_pos ⊤ Mstar.bot_mem k.1.2
        (Set.empty_subset _) k.2).2
    have hinf_univ : ¬ (Set.univ : Set (SymCarrier posIntSet)).Finite := by
      intro hfin
      have hpos_inf : (Set.univ : Set posIntSet).Infinite := by
        refine Set.infinite_of_injective_forall_mem
          (f := fun n : ℕ ↦ (⟨(n + 1 : ℤ), by simp [posIntSet]⟩ : posIntSet)) ?_ (fun _ ↦ trivial)
        intro a b hab
        have h' := congrArg Subtype.val hab
        dsimp at h'
        omega
      have himg : (absProj posIntSet) '' (Set.univ : Set (SymCarrier posIntSet)) = Set.univ :=
        Set.image_univ.trans (Set.range_eq_univ.mpr (absProj_surjective posIntSet posIntSet_pos))
      exact hpos_inf (himg ▸ hfin.image _)
    simp [hμ_app, f, hk_univ, hinf_univ]
  rcases hTh3 μ Z hμ_outer (ξ := 1) (by rw [hμ_inner]; exact zero_le_one) with
    ⟨νext, hext, hνZ⟩
  let ν : BooleanMeasure (⊤ : BooleanSubalgebra (Set posIntSet)) :=
    { toFun := fun s ↦ νext ⟨liftPosSubset posIntSet s.1,
        liftPosSubset_mem_adjoin posIntSet posIntSet_pos ⊤ trivial⟩
      map_bot' := by
        have hbot : (⟨liftPosSubset posIntSet ((⊥ : (⊤ : BooleanSubalgebra (Set posIntSet))).1),
            liftPosSubset_mem_adjoin posIntSet posIntSet_pos ⊤ trivial⟩ : Mstar.adjoin Z) =
            ⊥ := by
          apply Subtype.ext
          exact liftPosSubset_empty posIntSet
        rw [hbot]
        exact νext.map_bot
      map_sup_disjoint' := fun a b hab ↦ by
        have hab' : Disjoint (a : Set posIntSet) (b : Set posIntSet) :=
          disjoint_iff.mpr (congrArg Subtype.val hab.eq_bot)
        have hdisj_lift : Disjoint
            (⟨liftPosSubset posIntSet a.1,
              liftPosSubset_mem_adjoin posIntSet posIntSet_pos ⊤ trivial⟩ : Mstar.adjoin Z)
            ⟨liftPosSubset posIntSet b.1,
              liftPosSubset_mem_adjoin posIntSet posIntSet_pos ⊤ trivial⟩ := by
          rw [disjoint_iff]
          apply Subtype.ext
          exact (liftPosSubset_disjoint hab').eq_bot
        have hsup_lift :
            (⟨liftPosSubset posIntSet ((a ⊔ b : (⊤ : BooleanSubalgebra (Set posIntSet))).1),
              liftPosSubset_mem_adjoin posIntSet posIntSet_pos ⊤ trivial⟩ : Mstar.adjoin Z) =
            ⟨liftPosSubset posIntSet a.1,
              liftPosSubset_mem_adjoin posIntSet posIntSet_pos ⊤ trivial⟩ ⊔
            ⟨liftPosSubset posIntSet b.1,
              liftPosSubset_mem_adjoin posIntSet posIntSet_pos ⊤ trivial⟩ := by
          apply Subtype.ext
          exact liftPosSubset_union posIntSet a.1 b.1
        rw [hsup_lift, νext.map_sup_disjoint hdisj_lift] }
  have hν_top : ν ⊤ = 1 := by
    change νext ⟨liftPosSubset posIntSet Set.univ, _⟩ = 1
    have hEq : (⟨liftPosSubset posIntSet Set.univ,
        liftPosSubset_mem_adjoin posIntSet posIntSet_pos ⊤ trivial⟩ : Mstar.adjoin Z) =
        ⟨Z, Mstar.mem_adjoin_self Z⟩ := by
      apply Subtype.ext
      exact liftPosSubset_univ posIntSet
    rw [hEq, hνZ]
  refine ⟨ν, (isFinite_iff_top_ne_top ν).mpr (by rw [hν_top]; exact ENNReal.one_ne_top), hν_top,
    fun s hs ↦ ?_⟩
  change νext ⟨liftPosSubset posIntSet s, _⟩ = 0
  have hs_sym_fin : (symImage posIntSet s).Finite :=
    (symImage_finite_iff posIntSet_pos s).mpr hs
  have hs_mem : symImage posIntSet s ∈ Mstar := ⟨s, trivial, rfl⟩
  have hle_sym : (⟨liftPosSubset posIntSet s,
      liftPosSubset_mem_adjoin posIntSet posIntSet_pos ⊤ trivial⟩ : Mstar.adjoin Z) ≤
      BooleanSubalgebra.inclusion (Mstar.le_adjoin Z) ⟨symImage posIntSet s, hs_mem⟩ := by
    change liftPosSubset posIntSet s ⊆ symImage posIntSet s
    rw [liftPosSubset_eq_symImage_inter posIntSet posIntSet_pos]
    exact Set.inter_subset_left
  have h0 : νext (BooleanSubalgebra.inclusion (Mstar.le_adjoin Z)
      ⟨symImage posIntSet s, hs_mem⟩) = 0 := by
    rw [hext ⟨symImage posIntSet s, hs_mem⟩, hμ_app]
    simp [f, hs_sym_fin]
  exact le_antisymm ((νext.mono hle_sym).trans h0.le) bot_le

/-- **§6 `(*)`** (`main.tex:256`): Unconditional existence of a finite nontrivial measure on all
sets of positive integers vanishing on all finite sets. -/
theorem proposition_star :
    ∃ ν : BooleanMeasure (⊤ : BooleanSubalgebra (Set posIntSet)),
      IsFinite ν ∧ ν ⊤ = 1 ∧ ∀ s : Set posIntSet, s.Finite → ν ⟨s, trivial⟩ = 0 :=
  proposition_star_of_theorem3 (fun μ Z hinf _ hξ ↦ theorem3 μ Z hinf hξ)

/-- **§6 `(**)` (Ulam–Tarski theorem)** (`main.tex:268`): Deduced from §4 (ii), there exists a
finite two-valued measure on all sets of positive integers vanishing on all finite sets. -/
theorem ulam_tarski_theorem :
    ∃ ν : BooleanMeasure (⊤ : BooleanSubalgebra (Set posIntSet)),
      IsTwoValued ν ∧ IsFinite ν ∧ ν ⊤ = 1 ∧
      ∀ s : Set posIntSet, s.Finite → ν ⟨s, trivial⟩ = 0 := by
  classical
  let M : BooleanSubalgebra (Set posIntSet) :=
    { carrier := {s : Set posIntSet | s.Finite ∨ sᶜ.Finite}
      supClosed' := fun a ha b hb ↦ by
        rcases ha with ha | hac
        · rcases hb with hb | hbc
          · exact Or.inl (ha.union hb)
          · exact Or.inr (hbc.subset (by rw [Set.compl_union]; exact Set.inter_subset_right))
        · exact Or.inr (hac.subset (by rw [Set.compl_union]; exact Set.inter_subset_left))
      infClosed' := fun a ha b hb ↦ by
        rcases ha with ha | hac
        · exact Or.inl (ha.subset Set.inter_subset_left)
        · rcases hb with hb | hbc
          · exact Or.inl (hb.subset Set.inter_subset_right)
          · exact Or.inr (by rw [Set.compl_inter]; exact hac.union hbc)
      compl_mem' := fun {a} ha ↦ ha.elim (fun h ↦ Or.inr (by simpa using h)) Or.inl
      bot_mem' := Or.inl Set.finite_empty }
  have hpos_inf : (Set.univ : Set posIntSet).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ (⟨(n + 1 : ℤ), by simp [posIntSet]⟩ : posIntSet)) ?_ (fun _ ↦ trivial)
    intro a b hab
    have h' := congrArg Subtype.val hab
    dsimp at h'
    omega
  let f : M → ℝ≥0∞ := fun s ↦ if (s : Set posIntSet).Finite then 0 else 1
  let μ : BooleanMeasure M :=
    { toFun := f
      map_bot' := by simp [f]
      map_sup_disjoint' := fun a b hab ↦ by
        have hab' : Disjoint (a : Set posIntSet) (b : Set posIntSet) :=
          disjoint_iff.mpr (congrArg Subtype.val hab.eq_bot)
        by_cases ha : (a : Set posIntSet).Finite <;> by_cases hb : (b : Set posIntSet).Finite
        · simp [f, ha, hb, ha.union hb]
        · have hun : ¬ ((a : Set posIntSet) ∪ b).Finite :=
            fun h ↦ hb (h.subset Set.subset_union_right)
          simp [f, ha, hb, hun]
        · have hun : ¬ ((a : Set posIntSet) ∪ b).Finite :=
            fun h ↦ ha (h.subset Set.subset_union_left)
          simp [f, ha, hb, hun]
        · exfalso
          have hbc : (b : Set posIntSet)ᶜ.Finite := b.2.resolve_left hb
          have ha_sub : (a : Set posIntSet) ⊆ (b : Set posIntSet)ᶜ := hab'.subset_compl_right
          exact ha (hbc.subset ha_sub) }
  have hμ_app : ∀ s : M, μ s = f s := fun _ ↦ rfl
  have htwo : IsTwoValued μ := by
    refine ⟨0, 1, zero_ne_one, ?_⟩
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      rw [hμ_app]
      by_cases hs : (s : Set posIntSet).Finite <;> simp [f, hs]
    · rintro (rfl | rfl)
      · exact ⟨⊥, by simp [hμ_app, f]⟩
      · exact ⟨⊤, by simp [hμ_app, f, hpos_inf]⟩
  have hfin : IsFinite μ := by
    intro s
    rw [hμ_app]
    by_cases hs : (s : Set posIntSet).Finite <;> simp [f, hs]
  rcases exists_twoValued_finite_extension μ htwo hfin with ⟨ν, hext, htwo_ν, hfin_ν⟩
  refine ⟨ν, htwo_ν, hfin_ν, ?_, ?_⟩
  · have h := hext ⊤
    rw [hμ_app] at h
    simpa [f, hpos_inf] using h
  · intro s hs
    have hsM : s ∈ M := Or.inl hs
    have h := hext ⟨s, hsM⟩
    rw [hμ_app] at h
    simpa [f, hs] using h

end Effectivity

/-! ### Helper: Weighted Measures on `Set (Fin n)` -/

section FinWeightMeasure

private noncomputable def finWeightMeasure {n : ℕ} (w : Fin n → ℝ≥0∞) :
    BooleanMeasure (⊤ : BooleanSubalgebra (Set (Fin n))) where
  toFun s := ∑ i : Fin n, @ite ℝ≥0∞ (i ∈ (s : Set (Fin n))) (Classical.propDecidable _) (w i) 0
  map_bot' := by simp
  map_sup_disjoint' a b hab := by
    have hab' : Disjoint (a : Set (Fin n)) (b : Set (Fin n)) :=
      disjoint_iff.mpr (congrArg Subtype.val hab.eq_bot)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases ha : i ∈ (a : Set (Fin n)) <;> by_cases hb : i ∈ (b : Set (Fin n))
    · exfalso; exact Set.disjoint_left.mp hab' ha hb
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]

private theorem finWeightMeasure_apply {n : ℕ} (w : Fin n → ℝ≥0∞)
    (s : (⊤ : BooleanSubalgebra (Set (Fin n)))) :
    finWeightMeasure w s =
      ∑ i : Fin n, @ite ℝ≥0∞ (i ∈ (s : Set (Fin n))) (Classical.propDecidable _) (w i) 0 := rfl

private noncomputable def restrictMeasure {α : Type*} [BooleanAlgebra α]
    {M N : BooleanSubalgebra α} (hMN : M ≤ N) (ν : BooleanMeasure N) : BooleanMeasure M where
  toFun m := ν (BooleanSubalgebra.inclusion hMN m)
  map_bot' := ν.map_bot
  map_sup_disjoint' a b hab := by
    have hbot : (a : α) ⊓ (b : α) = ⊥ := congrArg Subtype.val hab.eq_bot
    have hab' : Disjoint (BooleanSubalgebra.inclusion hMN a) (BooleanSubalgebra.inclusion hMN b) :=
      disjoint_iff.mpr (Subtype.ext hbot)
    exact ν.map_sup_disjoint hab'

private theorem restrictMeasure_apply {α : Type*} [BooleanAlgebra α]
    {M N : BooleanSubalgebra α} (hMN : M ≤ N) (ν : BooleanMeasure N) (m : M) :
    restrictMeasure hMN ν m = ν (BooleanSubalgebra.inclusion hMN m) := rfl

end FinWeightMeasure

/-! ### §7 (i). Non-Unicity of Extensions (Examples A and B) -/

section NonUnicityExamples

private def exampleField4 : BooleanSubalgebra (Set (Fin 4)) where
  carrier := {s : Set (Fin 4) | s = ∅ ∨ s = Set.univ ∨ s = {0, 1} ∨ s = {2, 3}}
  supClosed' a ha b hb := by
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals simp only [Fin.isValue, Set.empty_union, Set.union_empty, Set.univ_union,
      Set.union_univ, Set.union_self, Set.mem_ofPred_eq]
    all_goals first
      | (left; trivial)
      | (right; left; trivial)
      | (right; right; left; trivial)
      | (right; right; right; trivial)
      | (right; left; ext x; fin_cases x <;> simp)
  infClosed' a ha b hb := by
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals simp only [Fin.isValue, Set.empty_inter, Set.inter_empty, Set.univ_inter,
      Set.inter_univ, Set.inter_self, Set.mem_ofPred_eq]
    all_goals first
      | (left; trivial)
      | (right; left; trivial)
      | (right; right; left; trivial)
      | (right; right; right; trivial)
      | (left; ext x; fin_cases x <;> simp)
  compl_mem' {a} ha := by
    rcases ha with rfl | rfl | rfl | rfl
    · right; left; simp
    · left; simp
    · right; right; right; ext x; fin_cases x <;> simp
    · right; right; left; ext x; fin_cases x <;> simp
  bot_mem' := Or.inl rfl

private theorem exampleField4_adjoin_eq_top :
    exampleField4.adjoin ({0, 2} : Set (Fin 4)) = ⊤ := by
  classical
  apply eq_top_iff.mpr
  intro s _
  have h0 : ({0} : Set (Fin 4)) ∈ exampleField4.adjoin {0, 2} := by
    rw [BooleanSubalgebra.mem_adjoin_iff]
    refine ⟨{0, 1}, Or.inr (Or.inr (Or.inl rfl)), ∅, exampleField4.bot_mem, ?_⟩
    ext x; fin_cases x <;> simp
  have h1 : ({1} : Set (Fin 4)) ∈ exampleField4.adjoin {0, 2} := by
    rw [BooleanSubalgebra.mem_adjoin_iff]
    refine ⟨∅, exampleField4.bot_mem, {0, 1}, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    ext x; fin_cases x <;> simp
  have h2 : ({2} : Set (Fin 4)) ∈ exampleField4.adjoin {0, 2} := by
    rw [BooleanSubalgebra.mem_adjoin_iff]
    refine ⟨{2, 3}, Or.inr (Or.inr (Or.inr rfl)), ∅, exampleField4.bot_mem, ?_⟩
    ext x; fin_cases x <;> simp
  have h3 : ({3} : Set (Fin 4)) ∈ exampleField4.adjoin {0, 2} := by
    rw [BooleanSubalgebra.mem_adjoin_iff]
    refine ⟨∅, exampleField4.bot_mem, {2, 3}, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
    ext x; fin_cases x <;> simp
  have hs_eq : s =
      (if (0 : Fin 4) ∈ s then {0} else ∅) ∪
      (if (1 : Fin 4) ∈ s then {1} else ∅) ∪
      (if (2 : Fin 4) ∈ s then {2} else ∅) ∪
      (if (3 : Fin 4) ∈ s then {3} else ∅) := by
    ext x; fin_cases x <;> simp
  rw [hs_eq]
  refine (exampleField4.adjoin {0, 2}).sup_mem
    ((exampleField4.adjoin {0, 2}).sup_mem
      ((exampleField4.adjoin {0, 2}).sup_mem ?_ ?_) ?_) ?_
  · split_ifs <;> [exact h0; exact (exampleField4.adjoin {0, 2}).bot_mem]
  · split_ifs <;> [exact h1; exact (exampleField4.adjoin {0, 2}).bot_mem]
  · split_ifs <;> [exact h2; exact (exampleField4.adjoin {0, 2}).bot_mem]
  · split_ifs <;> [exact h3; exact (exampleField4.adjoin {0, 2}).bot_mem]

/-- **§7 (i) Example A** (`main.tex:280-284`): On `I = {0, 1, 2, 3}` with
`M = {∅, I, {0, 1}, {2, 3}}`, `Z = {0, 2}`, and counting measure `μ`, every `ε ∈ [0, 1]` yields
an extension `μ_ε` to `[M, Z] = P(I)` with `μ_ε(Z) = 2`, pairwise distinct for distinct `ε`. -/
theorem nonunique_canonical_example_A :
    ∃ (M : BooleanSubalgebra (Set (Fin 4))) (Z : Set (Fin 4)) (μ : BooleanMeasure M),
      M.adjoin Z = ⊤ ∧
      innerMeasure μ Z = 0 ∧ outerMeasure μ Z = 4 ∧
      ∃ μfam : ∀ ε : ℝ≥0∞, ε ≤ 1 → BooleanMeasure (M.adjoin Z),
        (∀ ε hε, IsExtension (M.le_adjoin Z) μ (μfam ε hε)) ∧
        (∀ ε hε, μfam ε hε ⟨Z, M.mem_adjoin_self Z⟩ = 2) ∧
        (∀ ε₁ h₁ ε₂ h₂, ε₁ ≠ ε₂ → μfam ε₁ h₁ ≠ μfam ε₂ h₂) := by
  classical
  let μ : BooleanMeasure exampleField4 :=
    restrictMeasure le_top (finWeightMeasure (fun _ : Fin 4 ↦ 1))
  let Z : Set (Fin 4) := {0, 2}
  let μfam (ε : ℝ≥0∞) (_ : ε ≤ 1) : BooleanMeasure (exampleField4.adjoin Z) :=
    restrictMeasure le_top (finWeightMeasure ![1 - ε, 1 + ε, 1 + ε, 1 - ε])
  refine ⟨exampleField4, Z, μ, exampleField4_adjoin_eq_top, ?_, ?_, μfam, ?_, ?_, ?_⟩
  · rw [← le_zero_iff]
    refine iSup_le fun k ↦ ?_
    rcases k.1.2 with hk | hk | hk | hk
    · have hkbot : k.1 = ⊥ := Subtype.ext hk
      rw [hkbot, μ.map_bot]
    · exfalso; have : (1 : Fin 4) ∈ Z := k.2 (by rw [hk]; trivial); simp [Z] at this
    · exfalso; have : (1 : Fin 4) ∈ Z := k.2 (by rw [hk]; simp); simp [Z] at this
    · exfalso; have : (3 : Fin 4) ∈ Z := k.2 (by rw [hk]; simp); simp [Z] at this
  · apply le_antisymm
    · refine (outerMeasure_le_apply μ (m := ⊤) (le_top : Z ≤ Set.univ)).trans_eq ?_
      dsimp [μ]
      rw [restrictMeasure_apply, finWeightMeasure_apply, Fin.sum_univ_four]
      simp only [BooleanSubalgebra.coe_inclusion, BooleanSubalgebra.coe_top]
      simp
      norm_num
    · refine le_iInf fun k ↦ ?_
      rcases k.1.2 with hk | hk | hk | hk
      · exfalso; have : (0 : Fin 4) ∈ (∅ : Set (Fin 4)) := hk ▸ k.2 (by simp [Z]); simp at this
      · dsimp [μ]
        rw [restrictMeasure_apply, finWeightMeasure_apply, Fin.sum_univ_four]
        refine le_of_eq (Eq.symm ?_)
        simp only [BooleanSubalgebra.coe_inclusion, BooleanSubalgebra.coe_top, hk, Set.mem_univ,
          ↓reduceIte]
        norm_num
      · exfalso; have : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := hk ▸ k.2 (by simp [Z]); simp at this
      · exfalso; have : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := hk ▸ k.2 (by simp [Z]); simp at this
  · intro ε hε m
    have hsum : (1 - ε) + (1 + ε) = 2 := by
      calc (1 - ε) + (1 + ε) = (1 - ε + ε) + 1 := by ac_rfl
        _ = 1 + 1 := by rw [tsub_add_cancel_of_le hε]
        _ = 2 := one_add_one_eq_two
    rcases m.2 with hm | hm | hm | hm
    · have : m = ⊥ := Subtype.ext hm
      subst this; simp [μ.map_bot, (μfam ε hε).map_bot]
    · dsimp [μ, μfam]
      rw [restrictMeasure_apply, restrictMeasure_apply, finWeightMeasure_apply,
        finWeightMeasure_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      trans (4 : ℝ≥0∞)
      · simp only [BooleanSubalgebra.coe_inclusion, BooleanSubalgebra.coe_top, Set.subset_univ,
          Set.inclusion_mk, hm, Set.mem_univ, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        rw [show (1 - ε) + (1 + ε) + (1 + ε) + (1 - ε) =
          ((1 - ε) + (1 + ε)) + ((1 - ε) + (1 + ε)) by ac_rfl, hsum]
        norm_num
      · symm; simp [hm]; norm_num
    · dsimp [μ, μfam]
      rw [restrictMeasure_apply, restrictMeasure_apply, finWeightMeasure_apply,
        finWeightMeasure_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      trans (2 : ℝ≥0∞)
      · simp [hm, hsum]
      · symm; simp [hm]; norm_num
    · dsimp [μ, μfam]
      rw [restrictMeasure_apply, restrictMeasure_apply, finWeightMeasure_apply,
        finWeightMeasure_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      trans (2 : ℝ≥0∞)
      · simp [hm, add_comm (1 + ε) (1 - ε), hsum]
      · symm; simp [hm]; norm_num
  · intro ε hε
    have hsum : (1 - ε) + (1 + ε) = 2 := by
      calc (1 - ε) + (1 + ε) = (1 - ε + ε) + 1 := by ac_rfl
        _ = 1 + 1 := by rw [tsub_add_cancel_of_le hε]
        _ = 2 := one_add_one_eq_two
    dsimp [μfam]
    rw [restrictMeasure_apply, finWeightMeasure_apply, Fin.sum_univ_four]
    simpa [Z] using hsum
  · intro ε₁ h₁ ε₂ h₂ hne heq
    have h0 : μfam ε₁ h₁ ⟨{0}, by rw [exampleField4_adjoin_eq_top]; trivial⟩ =
        μfam ε₂ h₂ ⟨{0}, by rw [exampleField4_adjoin_eq_top]; trivial⟩ := by
      rw [heq]
    dsimp [μfam] at h0
    rw [restrictMeasure_apply, restrictMeasure_apply, finWeightMeasure_apply,
      finWeightMeasure_apply, Fin.sum_univ_four, Fin.sum_univ_four] at h0
    have h0' : 1 - ε₁ = 1 - ε₂ := by simpa using h0
    have h1_sub : (1 - ε₁).toReal = 1 - ε₁.toReal :=
      ENNReal.toReal_sub_of_le h₁ ENNReal.one_ne_top
    have h2_sub : (1 - ε₂).toReal = 1 - ε₂.toReal :=
      ENNReal.toReal_sub_of_le h₂ ENNReal.one_ne_top
    have hr := congrArg ENNReal.toReal h0'
    rw [h1_sub, h2_sub] at hr
    have hε_real : ε₁.toReal = ε₂.toReal := by linarith
    exact hne ((ENNReal.toReal_eq_toReal_iff'
      (ne_top_of_le_ne_top ENNReal.one_ne_top h₁)
      (ne_top_of_le_ne_top ENNReal.one_ne_top h₂)).mp hε_real)

/-- **§7 (i) Example B** (`main.tex:286-294`): With `M` and `Z` as in Example A,
`ν({a, b}) = 2`, `ν({c, d}) = +∞`, every `ε ∈ [0, 1]` yields an extension `ν_ε` with
`ν_ε(Z) = 2`, pairwise distinct for distinct `ε`. -/
theorem nonunique_canonical_example_B :
    ∃ (M : BooleanSubalgebra (Set (Fin 4))) (Z : Set (Fin 4)) (ν : BooleanMeasure M),
      M.adjoin Z = ⊤ ∧
      innerMeasure ν Z = 0 ∧ outerMeasure ν Z = ⊤ ∧
      ∃ νfam : ∀ ε : ℝ≥0∞, ε ≤ 1 → BooleanMeasure (M.adjoin Z),
        (∀ ε hε, IsExtension (M.le_adjoin Z) ν (νfam ε hε)) ∧
        (∀ ε hε, νfam ε hε ⟨Z, M.mem_adjoin_self Z⟩ = 2) ∧
        (∀ ε₁ h₁ ε₂ h₂, ε₁ ≠ ε₂ → νfam ε₁ h₁ ≠ νfam ε₂ h₂) := by
  classical
  let ν : BooleanMeasure exampleField4 :=
    restrictMeasure le_top (finWeightMeasure ![1, 1, 0, ⊤])
  let Z : Set (Fin 4) := {0, 2}
  let νfam (ε : ℝ≥0∞) (_ : ε ≤ 1) : BooleanMeasure (exampleField4.adjoin Z) :=
    restrictMeasure le_top (finWeightMeasure ![1 - ε, 1 + ε, 1 + ε, ⊤])
  refine ⟨exampleField4, Z, ν, exampleField4_adjoin_eq_top, ?_, ?_, νfam, ?_, ?_, ?_⟩
  · rw [← le_zero_iff]
    refine iSup_le fun k ↦ ?_
    rcases k.1.2 with hk | hk | hk | hk
    · have hkbot : k.1 = ⊥ := Subtype.ext hk
      rw [hkbot, ν.map_bot]
    · exfalso; have : (1 : Fin 4) ∈ Z := k.2 (by rw [hk]; trivial); simp [Z] at this
    · exfalso; have : (1 : Fin 4) ∈ Z := k.2 (by rw [hk]; simp); simp [Z] at this
    · exfalso; have : (3 : Fin 4) ∈ Z := k.2 (by rw [hk]; simp); simp [Z] at this
  · rw [eq_top_iff]
    refine le_iInf fun k ↦ ?_
    rcases k.1.2 with hk | hk | hk | hk
    · exfalso; have : (0 : Fin 4) ∈ (∅ : Set (Fin 4)) := hk ▸ k.2 (by simp [Z]); simp at this
    · dsimp [ν]
      rw [restrictMeasure_apply, finWeightMeasure_apply, Fin.sum_univ_four]
      simp [hk]
    · exfalso; have : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := hk ▸ k.2 (by simp [Z]); simp at this
    · exfalso; have : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := hk ▸ k.2 (by simp [Z]); simp at this
  · intro ε hε m
    have hsum : (1 - ε) + (1 + ε) = 2 := by
      calc (1 - ε) + (1 + ε) = (1 - ε + ε) + 1 := by ac_rfl
        _ = 1 + 1 := by rw [tsub_add_cancel_of_le hε]
        _ = 2 := one_add_one_eq_two
    rcases m.2 with hm | hm | hm | hm
    · have : m = ⊥ := Subtype.ext hm
      subst this; simp [ν.map_bot, (νfam ε hε).map_bot]
    · dsimp [ν, νfam]
      rw [restrictMeasure_apply, restrictMeasure_apply, finWeightMeasure_apply,
        finWeightMeasure_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [hm]
    · dsimp [ν, νfam]
      rw [restrictMeasure_apply, restrictMeasure_apply, finWeightMeasure_apply,
        finWeightMeasure_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      trans (2 : ℝ≥0∞)
      · simp [hm, hsum]
      · symm; simp [hm]; norm_num
    · dsimp [ν, νfam]
      rw [restrictMeasure_apply, restrictMeasure_apply, finWeightMeasure_apply,
        finWeightMeasure_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [hm]
  · intro ε hε
    have hsum : (1 - ε) + (1 + ε) = 2 := by
      calc (1 - ε) + (1 + ε) = (1 - ε + ε) + 1 := by ac_rfl
        _ = 1 + 1 := by rw [tsub_add_cancel_of_le hε]
        _ = 2 := one_add_one_eq_two
    dsimp [νfam]
    rw [restrictMeasure_apply, finWeightMeasure_apply, Fin.sum_univ_four]
    simpa [Z] using hsum
  · intro ε₁ h₁ ε₂ h₂ hne heq
    have h0 : νfam ε₁ h₁ ⟨{0}, by rw [exampleField4_adjoin_eq_top]; trivial⟩ =
        νfam ε₂ h₂ ⟨{0}, by rw [exampleField4_adjoin_eq_top]; trivial⟩ := by
      rw [heq]
    dsimp [νfam] at h0
    rw [restrictMeasure_apply, restrictMeasure_apply, finWeightMeasure_apply,
      finWeightMeasure_apply, Fin.sum_univ_four, Fin.sum_univ_four] at h0
    have h0' : 1 - ε₁ = 1 - ε₂ := by simpa using h0
    have h1_sub : (1 - ε₁).toReal = 1 - ε₁.toReal :=
      ENNReal.toReal_sub_of_le h₁ ENNReal.one_ne_top
    have h2_sub : (1 - ε₂).toReal = 1 - ε₂.toReal :=
      ENNReal.toReal_sub_of_le h₂ ENNReal.one_ne_top
    have hr := congrArg ENNReal.toReal h0'
    rw [h1_sub, h2_sub] at hr
    have hε_real : ε₁.toReal = ε₂.toReal := by linarith
    exact hne ((ENNReal.toReal_eq_toReal_iff'
      (ne_top_of_le_ne_top ENNReal.one_ne_top h₁)
      (ne_top_of_le_ne_top ENNReal.one_ne_top h₂)).mp hε_real)

end NonUnicityExamples

/-! ### §7 (ii)–(iii). Unicity of Canonical Extensions (Jarník) -/

section UnicityTheorems

variable {α : Type*} [BooleanAlgebra α]

private theorem eq_of_le_of_add_eq {a b c d : ℝ≥0∞}
    (hac : a ≤ c) (hbd : b ≤ d) (hsum : a + b = c + d) (htop : c + d ≠ ⊤) :
    a = c ∧ b = d := by
  have hc_ne : c ≠ ⊤ := fun h ↦ htop (by simp [h])
  have hd_ne : d ≠ ⊤ := fun h ↦ htop (by simp [h])
  have ha_ne : a ≠ ⊤ := ne_top_of_le_ne_top hc_ne hac
  have hb_ne : b ≠ ⊤ := ne_top_of_le_ne_top hd_ne hbd
  have ha_real := ENNReal.toReal_mono hc_ne hac
  have hb_real := ENNReal.toReal_mono hd_ne hbd
  have hsum_real := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add ha_ne hb_ne, ENNReal.toReal_add hc_ne hd_ne] at hsum_real
  constructor
  · exact (ENNReal.toReal_eq_toReal_iff' ha_ne hc_ne).mp (by linarith)
  · exact (ENNReal.toReal_eq_toReal_iff' hb_ne hd_ne).mp (by linarith)

/-- **§7 (ii) (Jarník)** (`main.tex:298-347`): If `μ_i(Z) < +∞`, then `μ̲` is the unique
extension of `μ` to `[M, Z]` satisfying `ν(Z) = μ_i(Z)`. -/
theorem unique_lowerCanonicalExtension {M : BooleanSubalgebra α} (μ : BooleanMeasure M) (Z : α)
    (hfin : innerMeasure μ Z < ⊤) {ν : BooleanMeasure (M.adjoin Z)}
    (hext : IsExtension (M.le_adjoin Z) μ ν) (hZ : ν ⟨Z, M.mem_adjoin_self Z⟩ = innerMeasure μ Z) :
    ν = lowerCanonicalExtension μ Z := by
  have hMZ : ∀ m : M, ν ⟨(m : α) ⊓ Z, (M.adjoin Z).inf_mem (M.le_adjoin Z m.2)
      (M.mem_adjoin_self Z)⟩ = innerMeasure μ ((m : α) ⊓ Z) := by
    intro m
    let mZ : M.adjoin Z :=
      ⟨(m : α) ⊓ Z, (M.adjoin Z).inf_mem (M.le_adjoin Z m.2) (M.mem_adjoin_self Z)⟩
    let mcZ : M.adjoin Z :=
      ⟨(mᶜ : M) ⊓ Z, (M.adjoin Z).inf_mem (M.le_adjoin Z (M.compl_mem m.2)) (M.mem_adjoin_self Z)⟩
    have hdisj : Disjoint mZ mcZ := by
      rw [disjoint_iff]
      apply Subtype.ext
      change ((m : α) ⊓ Z) ⊓ ((m : α)ᶜ ⊓ Z) = ⊥
      rw [inf_assoc, inf_left_comm Z (m : α)ᶜ Z, ← inf_assoc (m : α), inf_compl_self, bot_inf_eq]
    have hsup : mZ ⊔ mcZ = ⟨Z, M.mem_adjoin_self Z⟩ := by
      apply Subtype.ext
      change ((m : α) ⊓ Z) ⊔ ((m : α)ᶜ ⊓ Z) = Z
      rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
    have hν_sum : ν mZ + ν mcZ = innerMeasure μ Z := by
      rw [← ν.map_sup_disjoint hdisj, hsup, hZ]
    have hμ_sum : innerMeasure μ ((m : α) ⊓ Z) + innerMeasure μ ((mᶜ : M) ⊓ Z) =
        innerMeasure μ Z := by
      have hsplit : Z = ((m : α) ⊓ Z) ⊔ ((mᶜ : M) ⊓ Z) := by
        rw [← inf_sup_right]; change Z = ((m : α) ⊔ (m : α)ᶜ) ⊓ Z; simp
      conv_rhs => rw [hsplit]
      exact (innerMeasure_sup_of_disjoint_bound μ (A := (m : α) ⊓ Z) (B := (mᶜ : M) ⊓ Z)
        (m₀ := m) (n₀ := mᶜ) inf_le_left inf_le_left disjoint_compl_right).symm
    have hle1 := (innerMeasure_le_extension_le_outerMeasure (M.le_adjoin Z) hext mZ).1
    have hle2 := (innerMeasure_le_extension_le_outerMeasure (M.le_adjoin Z) hext mcZ).1
    have hsum_eq : innerMeasure μ ((m : α) ⊓ Z) + innerMeasure μ ((mᶜ : M) ⊓ Z) = ν mZ + ν mcZ :=
      hμ_sum.trans hν_sum.symm
    have hsum_ne : ν mZ + ν mcZ ≠ ⊤ := by
      rw [hν_sum]
      exact hfin.ne
    exact (eq_of_le_of_add_eq hle1 hle2 hsum_eq hsum_ne).1.symm
  have hNZc : ∀ n : M, ν ⟨(n : α) ⊓ Zᶜ, (M.adjoin Z).inf_mem (M.le_adjoin Z n.2)
      ((M.adjoin Z).compl_mem (M.mem_adjoin_self Z))⟩ = outerMeasure μ ((n : α) ⊓ Zᶜ) := by
    intro n
    let nZ : M.adjoin Z :=
      ⟨(n : α) ⊓ Z, (M.adjoin Z).inf_mem (M.le_adjoin Z n.2) (M.mem_adjoin_self Z)⟩
    let nZc : M.adjoin Z :=
      ⟨(n : α) ⊓ Zᶜ, (M.adjoin Z).inf_mem (M.le_adjoin Z n.2)
        ((M.adjoin Z).compl_mem (M.mem_adjoin_self Z))⟩
    have hdisj : Disjoint nZ nZc := by
      rw [disjoint_iff]
      apply Subtype.ext
      change ((n : α) ⊓ Z) ⊓ ((n : α) ⊓ Zᶜ) = ⊥
      rw [inf_assoc, inf_left_comm Z (n : α) Zᶜ, inf_compl_self, inf_bot_eq, inf_bot_eq]
    have hsup : nZ ⊔ nZc = BooleanSubalgebra.inclusion (M.le_adjoin Z) n := by
      apply Subtype.ext
      change ((n : α) ⊓ Z) ⊔ ((n : α) ⊓ Zᶜ) = (n : α)
      rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    have hν_sum : ν nZ + ν nZc = μ n := by
      rw [← ν.map_sup_disjoint hdisj, hsup, hext n]
    have hμ_sum : innerMeasure μ ((n : α) ⊓ Z) + outerMeasure μ ((n : α) ⊓ Zᶜ) = μ n := by
      refine innerMeasure_add_outerMeasure μ
        (disjoint_compl_right.mono inf_le_right inf_le_right) ?_
      rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    have hnZ_eq : ν nZ = innerMeasure μ ((n : α) ⊓ Z) := hMZ n
    have hnZ_ne : innerMeasure μ ((n : α) ⊓ Z) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin.ne (innerMeasure_mono μ inf_le_right)
    rw [hnZ_eq] at hν_sum
    rw [add_comm (innerMeasure μ ((n : α) ⊓ Z))] at hν_sum hμ_sum
    exact (ENNReal.add_left_inj hnZ_ne).mp (hν_sum.trans hμ_sum.symm)
  ext E
  rcases BooleanSubalgebra.mem_adjoin_iff.mp E.2 with ⟨m₁, hm₁, n₁, hn₁, hE_eq⟩
  let mZ : M.adjoin Z :=
    ⟨m₁ ⊓ Z, (M.adjoin Z).inf_mem (M.le_adjoin Z hm₁) (M.mem_adjoin_self Z)⟩
  let nZc : M.adjoin Z :=
    ⟨n₁ ⊓ Zᶜ, (M.adjoin Z).inf_mem (M.le_adjoin Z hn₁)
      ((M.adjoin Z).compl_mem (M.mem_adjoin_self Z))⟩
  have hdisj : Disjoint mZ nZc := by
    rw [disjoint_iff]
    apply Subtype.ext
    change (m₁ ⊓ Z) ⊓ (n₁ ⊓ Zᶜ) = ⊥
    rw [inf_assoc, inf_left_comm Z n₁ Zᶜ, inf_compl_self, inf_bot_eq, inf_bot_eq]
  have hE_sub : E = mZ ⊔ nZc := Subtype.ext hE_eq
  have hEZ : (E : α) ⊓ Z = m₁ ⊓ Z := by
    rw [hE_eq, inf_sup_right, inf_assoc n₁ Zᶜ Z, compl_inf_self, inf_bot_eq, sup_bot_eq,
      inf_assoc, inf_idem]
  have hEZc : (E : α) ⊓ Zᶜ = n₁ ⊓ Zᶜ := by
    rw [hE_eq, inf_sup_right, inf_assoc m₁ Z Zᶜ, inf_compl_self, inf_bot_eq, bot_sup_eq,
      inf_assoc, inf_idem]
  rw [lowerCanonicalExtension_apply, hEZ, hEZc, hE_sub, ν.map_sup_disjoint hdisj,
    hMZ ⟨m₁, hm₁⟩, hNZc ⟨n₁, hn₁⟩]

/-- **§7 (iii)** (`main.tex:351-355`): If `μ_e(Z) < +∞`, then `μ̄` is the unique
extension of `μ` to `[M, Z]` satisfying `ν(Z) = μ_e(Z)`. -/
theorem unique_upperCanonicalExtension {M : BooleanSubalgebra α} (μ : BooleanMeasure M) (Z : α)
    (hfin : outerMeasure μ Z < ⊤) {ν : BooleanMeasure (M.adjoin Z)}
    (hext : IsExtension (M.le_adjoin Z) μ ν) (hZ : ν ⟨Z, M.mem_adjoin_self Z⟩ = outerMeasure μ Z) :
    ν = upperCanonicalExtension μ Z := by
  have hMZ : ∀ m : M, ν ⟨(m : α) ⊓ Z, (M.adjoin Z).inf_mem (M.le_adjoin Z m.2)
      (M.mem_adjoin_self Z)⟩ = outerMeasure μ ((m : α) ⊓ Z) := by
    intro m
    let mZ : M.adjoin Z :=
      ⟨(m : α) ⊓ Z, (M.adjoin Z).inf_mem (M.le_adjoin Z m.2) (M.mem_adjoin_self Z)⟩
    let mcZ : M.adjoin Z :=
      ⟨(mᶜ : M) ⊓ Z, (M.adjoin Z).inf_mem (M.le_adjoin Z (M.compl_mem m.2)) (M.mem_adjoin_self Z)⟩
    have hdisj : Disjoint mZ mcZ := by
      rw [disjoint_iff]
      apply Subtype.ext
      change ((m : α) ⊓ Z) ⊓ ((m : α)ᶜ ⊓ Z) = ⊥
      rw [inf_assoc, inf_left_comm Z (m : α)ᶜ Z, ← inf_assoc (m : α), inf_compl_self, bot_inf_eq]
    have hsup : mZ ⊔ mcZ = ⟨Z, M.mem_adjoin_self Z⟩ := by
      apply Subtype.ext
      change ((m : α) ⊓ Z) ⊔ ((m : α)ᶜ ⊓ Z) = Z
      rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
    have hν_sum : ν mZ + ν mcZ = outerMeasure μ Z := by
      rw [← ν.map_sup_disjoint hdisj, hsup, hZ]
    have hμ_sum : outerMeasure μ ((m : α) ⊓ Z) + outerMeasure μ ((mᶜ : M) ⊓ Z) =
        outerMeasure μ Z := by
      have hsplit : Z = ((m : α) ⊓ Z) ⊔ ((mᶜ : M) ⊓ Z) := by
        rw [← inf_sup_right]; change Z = ((m : α) ⊔ (m : α)ᶜ) ⊓ Z; simp
      conv_rhs => rw [hsplit]
      exact (outerMeasure_sup_of_disjoint_bound μ (A := (m : α) ⊓ Z) (B := (mᶜ : M) ⊓ Z)
        (m₀ := m) (n₀ := mᶜ) inf_le_left inf_le_left disjoint_compl_right).symm
    have hle1 := (innerMeasure_le_extension_le_outerMeasure (M.le_adjoin Z) hext mZ).2
    have hle2 := (innerMeasure_le_extension_le_outerMeasure (M.le_adjoin Z) hext mcZ).2
    have hsum_eq : ν mZ + ν mcZ = outerMeasure μ ((m : α) ⊓ Z) + outerMeasure μ ((mᶜ : M) ⊓ Z) :=
      hν_sum.trans hμ_sum.symm
    have hsum_ne : outerMeasure μ ((m : α) ⊓ Z) + outerMeasure μ ((mᶜ : M) ⊓ Z) ≠ ⊤ := by
      rw [hμ_sum]
      exact hfin.ne
    exact (eq_of_le_of_add_eq hle1 hle2 hsum_eq hsum_ne).1
  have hNZc : ∀ n : M, ν ⟨(n : α) ⊓ Zᶜ, (M.adjoin Z).inf_mem (M.le_adjoin Z n.2)
      ((M.adjoin Z).compl_mem (M.mem_adjoin_self Z))⟩ = innerMeasure μ ((n : α) ⊓ Zᶜ) := by
    intro n
    let nZ : M.adjoin Z :=
      ⟨(n : α) ⊓ Z, (M.adjoin Z).inf_mem (M.le_adjoin Z n.2) (M.mem_adjoin_self Z)⟩
    let nZc : M.adjoin Z :=
      ⟨(n : α) ⊓ Zᶜ, (M.adjoin Z).inf_mem (M.le_adjoin Z n.2)
        ((M.adjoin Z).compl_mem (M.mem_adjoin_self Z))⟩
    have hdisj : Disjoint nZ nZc := by
      rw [disjoint_iff]
      apply Subtype.ext
      change ((n : α) ⊓ Z) ⊓ ((n : α) ⊓ Zᶜ) = ⊥
      rw [inf_assoc, inf_left_comm Z (n : α) Zᶜ, inf_compl_self, inf_bot_eq, inf_bot_eq]
    have hsup : nZ ⊔ nZc = BooleanSubalgebra.inclusion (M.le_adjoin Z) n := by
      apply Subtype.ext
      change ((n : α) ⊓ Z) ⊔ ((n : α) ⊓ Zᶜ) = (n : α)
      rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    have hν_sum : ν nZ + ν nZc = μ n := by
      rw [← ν.map_sup_disjoint hdisj, hsup, hext n]
    have hμ_sum : outerMeasure μ ((n : α) ⊓ Z) + innerMeasure μ ((n : α) ⊓ Zᶜ) = μ n := by
      rw [add_comm]
      refine innerMeasure_add_outerMeasure μ
        (disjoint_compl_left.mono inf_le_right inf_le_right) ?_
      rw [sup_comm, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    have hnZ_eq : ν nZ = outerMeasure μ ((n : α) ⊓ Z) := hMZ n
    have hnZ_ne : outerMeasure μ ((n : α) ⊓ Z) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin.ne (outerMeasure_mono μ inf_le_right)
    rw [hnZ_eq] at hν_sum
    rw [add_comm (outerMeasure μ ((n : α) ⊓ Z))] at hν_sum hμ_sum
    exact (ENNReal.add_left_inj hnZ_ne).mp (hν_sum.trans hμ_sum.symm)
  ext E
  rcases BooleanSubalgebra.mem_adjoin_iff.mp E.2 with ⟨m₁, hm₁, n₁, hn₁, hE_eq⟩
  let mZ : M.adjoin Z :=
    ⟨m₁ ⊓ Z, (M.adjoin Z).inf_mem (M.le_adjoin Z hm₁) (M.mem_adjoin_self Z)⟩
  let nZc : M.adjoin Z :=
    ⟨n₁ ⊓ Zᶜ, (M.adjoin Z).inf_mem (M.le_adjoin Z hn₁)
      ((M.adjoin Z).compl_mem (M.mem_adjoin_self Z))⟩
  have hdisj : Disjoint mZ nZc := by
    rw [disjoint_iff]
    apply Subtype.ext
    change (m₁ ⊓ Z) ⊓ (n₁ ⊓ Zᶜ) = ⊥
    rw [inf_assoc, inf_left_comm Z n₁ Zᶜ, inf_compl_self, inf_bot_eq, inf_bot_eq]
  have hE_sub : E = mZ ⊔ nZc := Subtype.ext hE_eq
  have hEZ : (E : α) ⊓ Z = m₁ ⊓ Z := by
    rw [hE_eq, inf_sup_right, inf_assoc n₁ Zᶜ Z, compl_inf_self, inf_bot_eq, sup_bot_eq,
      inf_assoc, inf_idem]
  have hEZc : (E : α) ⊓ Zᶜ = n₁ ⊓ Zᶜ := by
    rw [hE_eq, inf_sup_right, inf_assoc m₁ Z Zᶜ, inf_compl_self, inf_bot_eq, bot_sup_eq,
      inf_assoc, inf_idem]
  rw [upperCanonicalExtension_apply, hEZ, hEZc, hE_sub, ν.map_sup_disjoint hdisj,
    hMZ ⟨m₁, hm₁⟩, hNZc ⟨n₁, hn₁⟩]

end UnicityTheorems

/-! ### §7 (iv)–(v). Sharpness Counterexamples -/

section SharpnessCounterexamples

private def exampleField3 : BooleanSubalgebra (Set (Fin 3)) where
  carrier := {s : Set (Fin 3) | s = ∅ ∨ s = Set.univ ∨ s = {0, 1} ∨ s = {2}}
  supClosed' a ha b hb := by
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals simp only [Fin.isValue, Set.empty_union, Set.union_empty, Set.univ_union,
      Set.union_univ, Set.union_self, Set.mem_ofPred_eq]
    all_goals first
      | (left; trivial)
      | (right; left; trivial)
      | (right; right; left; trivial)
      | (right; right; right; trivial)
      | (right; left; ext x; fin_cases x <;> simp)
  infClosed' a ha b hb := by
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals simp only [Fin.isValue, Set.empty_inter, Set.inter_empty, Set.univ_inter,
      Set.inter_univ, Set.inter_self, Set.mem_ofPred_eq]
    all_goals first
      | (left; trivial)
      | (right; left; trivial)
      | (right; right; left; trivial)
      | (right; right; right; trivial)
      | (left; ext x; fin_cases x <;> simp)
  compl_mem' {a} ha := by
    rcases ha with rfl | rfl | rfl | rfl
    · right; left; simp
    · left; simp
    · right; right; right; ext x; fin_cases x <;> simp
    · right; right; left; ext x; fin_cases x <;> simp
  bot_mem' := Or.inl rfl

private theorem exampleField3_adjoin_eq_top :
    exampleField3.adjoin ({1, 2} : Set (Fin 3)) = ⊤ := by
  classical
  apply eq_top_iff.mpr
  intro s _
  have h0 : ({0} : Set (Fin 3)) ∈ exampleField3.adjoin {1, 2} := by
    rw [BooleanSubalgebra.mem_adjoin_iff]
    refine ⟨∅, exampleField3.bot_mem, {0, 1}, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    ext x; fin_cases x <;> simp
  have h1 : ({1} : Set (Fin 3)) ∈ exampleField3.adjoin {1, 2} := by
    rw [BooleanSubalgebra.mem_adjoin_iff]
    refine ⟨{0, 1}, Or.inr (Or.inr (Or.inl rfl)), ∅, exampleField3.bot_mem, ?_⟩
    ext x; fin_cases x <;> simp
  have h2 : ({2} : Set (Fin 3)) ∈ exampleField3.adjoin {1, 2} := by
    rw [BooleanSubalgebra.mem_adjoin_iff]
    refine ⟨{2}, Or.inr (Or.inr (Or.inr rfl)), ∅, exampleField3.bot_mem, ?_⟩
    ext x; fin_cases x <;> simp
  have hs_eq : s =
      (if (0 : Fin 3) ∈ s then {0} else ∅) ∪
      (if (1 : Fin 3) ∈ s then {1} else ∅) ∪
      (if (2 : Fin 3) ∈ s then {2} else ∅) := by
    ext x; fin_cases x <;> simp
  rw [hs_eq]
  refine (exampleField3.adjoin {1, 2}).sup_mem
    ((exampleField3.adjoin {1, 2}).sup_mem ?_ ?_) ?_
  · split_ifs <;> [exact h0; exact (exampleField3.adjoin {1, 2}).bot_mem]
  · split_ifs <;> [exact h1; exact (exampleField3.adjoin {1, 2}).bot_mem]
  · split_ifs <;> [exact h2; exact (exampleField3.adjoin {1, 2}).bot_mem]

/-- **§7 (iv) (Jarník)** (`main.tex:359-367`): The condition `μ_i(Z) < +∞` in §7 (ii) cannot
be omitted: on `I = {0, 1, 2}` with `M = {∅, I, {0, 1}, {2}}`, `Z = {1, 2}`, `μ({0, 1}) = 2`,
`μ({2}) = +∞`, we have `μ_i(Z) = +∞` and distinct extensions `ν₁ ≠ ν₂` with `ν₁(Z) = ν₂(Z) = +∞`. -/
theorem nonunique_lower_when_inner_top :
    ∃ (M : BooleanSubalgebra (Set (Fin 3))) (Z : Set (Fin 3)) (μ : BooleanMeasure M)
      (ν₁ ν₂ : BooleanMeasure (M.adjoin Z)),
      M.adjoin Z = ⊤ ∧
      innerMeasure μ Z = ⊤ ∧
      IsExtension (M.le_adjoin Z) μ ν₁ ∧ IsExtension (M.le_adjoin Z) μ ν₂ ∧
      ν₁ ⟨Z, M.mem_adjoin_self Z⟩ = innerMeasure μ Z ∧
      ν₂ ⟨Z, M.mem_adjoin_self Z⟩ = innerMeasure μ Z ∧
      ν₁ ≠ ν₂ := by
  classical
  let μ : BooleanMeasure exampleField3 :=
    restrictMeasure le_top (finWeightMeasure ![1, 1, ⊤])
  let Z : Set (Fin 3) := {1, 2}
  let ν₁ : BooleanMeasure (exampleField3.adjoin Z) :=
    restrictMeasure le_top (finWeightMeasure ![1, 1, ⊤])
  let ν₂ : BooleanMeasure (exampleField3.adjoin Z) :=
    restrictMeasure le_top (finWeightMeasure ![2, 0, ⊤])
  have hinner : innerMeasure μ Z = ⊤ := by
    rw [eq_top_iff]
    have h2 : (⟨{2}, Or.inr (Or.inr (Or.inr rfl))⟩ : exampleField3) ≤ Z := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact Or.inr rfl
    refine le_trans ?_ (apply_le_innerMeasure μ h2)
    dsimp [μ]
    rw [restrictMeasure_apply, finWeightMeasure_apply, Fin.sum_univ_three]
    simp
  refine ⟨exampleField3, Z, μ, ν₁, ν₂, exampleField3_adjoin_eq_top, hinner, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; rfl
  · intro m
    rcases m.2 with hm | hm | hm | hm
    · have : m = ⊥ := Subtype.ext hm; subst this; simp [μ.map_bot, ν₂.map_bot]
    · dsimp [μ, ν₂]
      rw [restrictMeasure_apply, restrictMeasure_apply, finWeightMeasure_apply,
        finWeightMeasure_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [hm]
    · dsimp [μ, ν₂]
      rw [restrictMeasure_apply, restrictMeasure_apply, finWeightMeasure_apply,
        finWeightMeasure_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      trans (2 : ℝ≥0∞)
      · simp [hm]
      · symm; simp [hm]; norm_num
    · dsimp [μ, ν₂]
      rw [restrictMeasure_apply, restrictMeasure_apply, finWeightMeasure_apply,
        finWeightMeasure_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [hm]
  · rw [hinner]
    dsimp [ν₁]
    rw [restrictMeasure_apply, finWeightMeasure_apply, Fin.sum_univ_three]
    simp [Z]
  · rw [hinner]
    dsimp [ν₂]
    rw [restrictMeasure_apply, finWeightMeasure_apply, Fin.sum_univ_three]
    simp [Z]
  · intro heq
    have h0 : ν₁ ⟨{0}, by rw [exampleField3_adjoin_eq_top]; trivial⟩ =
        ν₂ ⟨{0}, by rw [exampleField3_adjoin_eq_top]; trivial⟩ := by rw [heq]
    dsimp [ν₁, ν₂] at h0
    rw [restrictMeasure_apply, restrictMeasure_apply, finWeightMeasure_apply,
      finWeightMeasure_apply, Fin.sum_univ_three, Fin.sum_univ_three] at h0
    simp at h0

/-- **§7 (v)** (`main.tex:371-375`): The condition `μ_e(Z) < +∞` in §7 (iii) cannot be replaced
by `μ_i(Z) < +∞`: taking `I = ℤ_{>0}`, `M = P(I)`, `μ` the counting measure on `M^* ⊆ P(I^*)`,
we have `μ_i(I) = 0 < +∞` and `μ_e(I) = +∞`, yet distinct extensions `ν'` and `ν''` to
`[M^*, I]` satisfy `ν'(I) = +∞ = ν''(I)`. -/
theorem nonunique_upper_when_outer_top :
    ∃ (Mstar : BooleanSubalgebra (Set (SymCarrier posIntSet)))
      (Z : Set (SymCarrier posIntSet)) (μ : BooleanMeasure Mstar)
      (ν' ν'' : BooleanMeasure (Mstar.adjoin Z)),
      innerMeasure μ Z = 0 ∧ outerMeasure μ Z = ⊤ ∧
      IsExtension (Mstar.le_adjoin Z) μ ν' ∧ IsExtension (Mstar.le_adjoin Z) μ ν'' ∧
      ν' ⟨Z, Mstar.mem_adjoin_self Z⟩ = outerMeasure μ Z ∧
      ν'' ⟨Z, Mstar.mem_adjoin_self Z⟩ = outerMeasure μ Z ∧
      ν' ≠ ν'' := by
  let Mstar : BooleanSubalgebra (Set (SymCarrier posIntSet)) := symSubalgebra posIntSet ⊤
  let Z : Set (SymCarrier posIntSet) := posSubset posIntSet
  let cardMeas : BooleanMeasure (⊤ : BooleanSubalgebra (Set (SymCarrier posIntSet))) :=
    { toFun := fun E ↦ (E.1.encard : ℝ≥0∞)
      map_bot' := by simp
      map_sup_disjoint' := fun a b hab ↦ by
        have hab' : Disjoint (a : Set (SymCarrier posIntSet)) b :=
          disjoint_iff.mpr (congrArg Subtype.val hab.eq_bot)
        change ((a.1 ∪ b.1).encard : ℝ≥0∞) = (a.1.encard : ℝ≥0∞) + (b.1.encard : ℝ≥0∞)
        rw [Set.encard_union_eq hab', ENat.toENNReal_add] }
  let μ : BooleanMeasure Mstar := restrictMeasure le_top cardMeas
  let ν' : BooleanMeasure (Mstar.adjoin Z) := restrictMeasure le_top cardMeas
  let ν'' : BooleanMeasure (Mstar.adjoin Z) :=
    { toFun := fun E ↦ 2 * ((E.1 ∩ Z).encard : ℝ≥0∞)
      map_bot' := by simp
      map_sup_disjoint' := fun a b hab ↦ by
        have hab' : Disjoint (a : Set (SymCarrier posIntSet)) b :=
          disjoint_iff.mpr (congrArg Subtype.val hab.eq_bot)
        have hdisj_inter : Disjoint (a.1 ∩ Z) (b.1 ∩ Z) :=
          hab'.mono Set.inter_subset_left Set.inter_subset_left
        change 2 * (((a.1 ∪ b.1) ∩ Z).encard : ℝ≥0∞) =
          2 * ((a.1 ∩ Z).encard : ℝ≥0∞) + 2 * ((b.1 ∩ Z).encard : ℝ≥0∞)
        rw [Set.union_inter_distrib_right, Set.encard_union_eq hdisj_inter,
          ENat.toENNReal_add, mul_add] }
  have hinner : innerMeasure μ Z = 0 := by
    rw [← le_zero_iff]
    refine iSup_le fun k ↦ ?_
    have hk_empty : (k.1 : Set (SymCarrier posIntSet)) = ∅ :=
      (symSubalgebra_sandwich posIntSet posIntSet_pos ⊤ k.1.2 Mstar.top_mem k.2
        (Set.subset_univ _)).1
    have hkbot : k.1 = ⊥ := Subtype.ext hk_empty
    rw [hkbot, μ.map_bot]
  have hZ_inf : Z.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ (⟨(n + 1 : ℤ), by
        change (0 : ℤ) < |(n + 1 : ℤ)|
        rw [abs_of_pos (by omega)]
        omega⟩ : SymCarrier posIntSet)) ?_ ?_
    · intro a b hab
      have h' := congrArg Subtype.val hab
      dsimp at h'
      omega
    · intro n
      change (0 : ℤ) < (n + 1 : ℤ)
      omega
  have houter : outerMeasure μ Z = ⊤ := by
    rw [eq_top_iff]
    refine le_iInf fun k ↦ ?_
    have hk_univ : (k.1 : Set (SymCarrier posIntSet)) = Set.univ :=
      (symSubalgebra_sandwich posIntSet posIntSet_pos ⊤ Mstar.bot_mem k.1.2
        (Set.empty_subset _) k.2).2
    have huniv_inf : (Set.univ : Set (SymCarrier posIntSet)).Infinite :=
      hZ_inf.mono (Set.subset_univ Z)
    have hktop : k.1 = ⊤ := Subtype.ext hk_univ
    rw [hktop]
    dsimp [μ]
    rw [restrictMeasure_apply]
    change (⊤ : ℝ≥0∞) ≤ ((Set.univ : Set (SymCarrier posIntSet)).encard : ℝ≥0∞)
    simp [huniv_inf.encard_eq]
  refine ⟨Mstar, Z, μ, ν', ν'', hinner, houter, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; rfl
  · intro m
    rcases m.2 with ⟨A, _, hm_eq⟩
    change 2 * (((m : Set (SymCarrier posIntSet)) ∩ Z).encard : ℝ≥0∞) =
      ((m : Set (SymCarrier posIntSet)).encard : ℝ≥0∞)
    have hsplit : (m : Set (SymCarrier posIntSet)) =
        ((m : Set (SymCarrier posIntSet)) ∩ Z) ∪
        ((fun x : SymCarrier posIntSet ↦ (⟨-x.1, show |-x.1| ∈ posIntSet by
          rw [abs_neg]; exact x.2⟩ : SymCarrier posIntSet)) ''
          ((m : Set (SymCarrier posIntSet)) ∩ Z)) := by
      ext x
      have hx_ne : x.1 ≠ 0 := by
        intro h0
        have hx2 := x.2
        change |x.1| ∈ posIntSet at hx2
        rw [h0, abs_zero] at hx2
        exact (posIntSet_pos 0 hx2).false
      constructor
      · intro hx
        rcases lt_or_gt_of_ne hx_ne with hneg | hpos
        · right
          let y : SymCarrier posIntSet :=
            ⟨-x.1, by change |-x.1| ∈ posIntSet; rw [abs_neg]; exact x.2⟩
          refine ⟨y, ⟨?_, ?_⟩, ?_⟩
          · rw [hm_eq] at hx ⊢
            change absProj posIntSet y ∈ A
            have heq : absProj posIntSet y = absProj posIntSet x := absProj_neg posIntSet x
            rwa [heq]
          · change (0 : ℤ) < -x.1
            omega
          · ext; simp [y]
        · left
          exact ⟨hx, hpos⟩
      · rintro (⟨hx, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
        · exact hx
        · rw [hm_eq] at hy ⊢
          change absProj posIntSet ⟨-y.1, _⟩ ∈ A
          have heq : absProj posIntSet
              ⟨-y.1, by change |-y.1| ∈ posIntSet; rw [abs_neg]; exact y.2⟩ =
              absProj posIntSet y := absProj_neg posIntSet y _
          rwa [heq]
    have hdisj : Disjoint ((m : Set (SymCarrier posIntSet)) ∩ Z)
        ((fun x : SymCarrier posIntSet ↦ (⟨-x.1, show |-x.1| ∈ posIntSet by
          rw [abs_neg]; exact x.2⟩ : SymCarrier posIntSet)) ''
          ((m : Set (SymCarrier posIntSet)) ∩ Z)) := by
      rw [Set.disjoint_left]
      rintro x hxZ ⟨y, ⟨_, hyZ⟩, rfl⟩
      have hx_pos : (0 : ℤ) < -y.1 := hxZ.2
      have hy_pos : (0 : ℤ) < y.1 := hyZ
      omega
    have hinj : Function.Injective (fun x : SymCarrier posIntSet ↦
        (⟨-x.1, show |-x.1| ∈ posIntSet by rw [abs_neg]; exact x.2⟩ : SymCarrier posIntSet)) := by
      intro x y hxy
      ext
      have := congrArg Subtype.val hxy
      dsimp at this
      omega
    conv_rhs => rw [hsplit]
    rw [Set.encard_union_eq hdisj, hinj.encard_image, ← two_mul, ENat.toENNReal_mul]
    simp
  · rw [houter]
    change ((Z.encard : ℝ≥0∞)) = ⊤
    simp [hZ_inf.encard_eq]
  · rw [houter]
    change 2 * ((Z ∩ Z).encard : ℝ≥0∞) = ⊤
    simp [hZ_inf.encard_eq]
  · intro heq
    let negOne : SymCarrier posIntSet := ⟨-1, (mem_posIntSet _).mpr (by decide)⟩
    have hnegOne_mem : ({negOne} : Set (SymCarrier posIntSet)) ∈ Mstar.adjoin Z := by
      rw [BooleanSubalgebra.mem_adjoin_iff]
      let oneSet : Set posIntSet := {⟨1, (mem_posIntSet 1).mpr zero_lt_one⟩}
      refine ⟨∅, Mstar.bot_mem, symImage posIntSet oneSet, ⟨oneSet, trivial, rfl⟩, ?_⟩
      ext x
      constructor
      · intro hx
        rcases hx with rfl
        right
        refine ⟨?_, ?_⟩
        · change absProj posIntSet negOne ∈ oneSet
          change absProj posIntSet negOne = ⟨1, (mem_posIntSet 1).mpr zero_lt_one⟩
          ext
          rw [absProj_val]
          simp [negOne]
        · change ¬ (0 : ℤ) < -1
          omega
      · rintro (⟨h, _⟩ | ⟨hx_sym, hx_not⟩)
        · simp at h
        · change absProj posIntSet x ∈ oneSet at hx_sym
          have hx_abs : |x.1| = 1 := by
            have h1 : absProj posIntSet x = ⟨1, (mem_posIntSet 1).mpr zero_lt_one⟩ := hx_sym
            have h2 := congrArg (fun z : posIntSet ↦ (z : ℤ)) h1
            simpa only [absProj_val] using h2
          have hx_not_pos : ¬ (0 : ℤ) < x.1 := hx_not
          rcases abs_eq zero_le_one |>.mp hx_abs with h1 | h1 <;>
            exact Subtype.ext (by omega)
    have hval := congrArg (fun f : BooleanMeasure (Mstar.adjoin Z) ↦ f ⟨{negOne}, hnegOne_mem⟩) heq
    have h1 : ν' ⟨{negOne}, hnegOne_mem⟩ = 1 := by
      change ({negOne} : Set (SymCarrier posIntSet)).encard.toENNReal = 1
      simp
    have h0 : ν'' ⟨{negOne}, hnegOne_mem⟩ = 0 := by
      have hinter : ({negOne} : Set (SymCarrier posIntSet)) ∩ Z = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        rintro rfl
        change ¬ (0 : ℤ) < -1
        omega
      change 2 * ((({negOne} : Set (SymCarrier posIntSet)) ∩ Z).encard : ℝ≥0∞) = 0
      simp [hinter]
    rw [h1, h0] at hval
    exact one_ne_zero hval

end SharpnessCounterexamples

end Papers.los_marczewski_extensions_measure_1949
