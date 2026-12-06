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

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.BooleanSubalgebra
public import PaperLib.Order.BooleanAlgebra.Sikorski
public import PaperLib.Order.SigmaBoolean.Basic

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Order.Zorn
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Foundations and Canonical Extensions (Łoś–Marczewski 1949, §§0–5)

This module sets up the core structures, preliminary lemmas, canonical extensions, and one-step
extension theorems for J. Łoś and E. Marczewski, *"Extensions of measure"*
(Fund. Math. 36, 1949, pp. 267–276):

- **Measures and $\sigma$-measures on Boolean subalgebras**: `BooleanMeasure`, `IsExtension`,
  `IsTwoValued`, `IsFinite`, `SigmaSubalgebra`, and `IsSigmaMeasure`.
- **§1 Extension of fields**: `BooleanSubalgebra.adjoin`, `adjoin_compl` (1(i)),
  `adjoin_minimal` (1(ii)), and `exists_disjoint_adjoin_repr` (1(iii)).
- **§2 Interior and exterior measure**: `innerMeasure`, `outerMeasure`,
  `innerMeasure_add_outerMeasure` (2(i)), and `innerMeasure_sup_of_disjoint_bound` /
  `outerMeasure_sup_of_disjoint_bound` (2(ii)).
- **§3 Extension bounds**: `innerMeasure_le_extension_le_outerMeasure` (3(i) / `(*)`).
- **§4 Lemma** (`innerAdjoinMeasure`, `outerAdjoinMeasure`): `E ↦ μ_i(E ⊓ Z)` and
  `E ↦ μ_e(E ⊓ Z)` are measures on `[M, Z]`.
- **§4 Theorem 1** (`lowerCanonicalExtension`, `upperCanonicalExtension`, `theorem1`):
  `μ̲(E) = μ_i(E ⊓ Z) + μ_e(E ⊓ Zᶜ)` and `μ̄(E) = μ_e(E ⊓ Z) + μ_i(E ⊓ Zᶜ)` are extensions of `μ`
  to `[M, Z]` satisfying `μ̲(Z) = μ_i(Z)` and `μ̄(Z) = μ_e(Z)`.
- **§4 (i)–(iii)**: `exists_extension_closure_range_eq`, `exists_twoValued_finite_extension`, and
  `exists_prime_ideal_ge`.
- **§4 Theorem 2** (`theorem2`, `theorem2_convex_equiv`) and **§5 Theorem 3** (`theorem3`).
-/

public section

namespace Papers.los_marczewski_extensions_measure_1949

open scoped ENNReal

/-! ### §0. Measures, Extensions, and $\sigma$-Subalgebras -/

/-- A `[0, +∞]`-valued finitely additive measure on a field (Boolean subalgebra) `M` in a
Boolean algebra `α`. -/
structure BooleanMeasure {α : Type*} [BooleanAlgebra α] (M : BooleanSubalgebra α) where
  /-- The underlying set function on `M`. -/
  toFun : M → ℝ≥0∞
  /-- The bottom element has measure `0`. -/
  map_bot' : toFun ⊥ = 0
  /-- Finite additivity on disjoint elements of `M`. -/
  map_sup_disjoint' : ∀ a b : M, Disjoint a b → toFun (a ⊔ b) = toFun a + toFun b

attribute [nolint defsWithUnderscore] BooleanMeasure.toFun

namespace BooleanMeasure

section Basic

variable {α : Type*} [BooleanAlgebra α] {M : BooleanSubalgebra α}

@[nolint defsWithUnderscore] instance instFunLike : FunLike (BooleanMeasure M) M ℝ≥0∞ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {μ ν : BooleanMeasure M} (h : ∀ m : M, μ m = ν m) : μ = ν :=
  DFunLike.ext μ ν h

@[simp]
theorem map_bot (μ : BooleanMeasure M) : μ ⊥ = 0 :=
  μ.map_bot'

theorem map_sup_disjoint (μ : BooleanMeasure M) {a b : M} (h : Disjoint a b) :
    μ (a ⊔ b) = μ a + μ b :=
  μ.map_sup_disjoint' a b h

theorem map_inf_add_map_sdiff (μ : BooleanMeasure M) (a b : M) :
    μ (a ⊓ b) + μ (a \ b) = μ a := by
  rw [← μ.map_sup_disjoint disjoint_inf_sdiff]
  congr 1
  rw [sdiff_eq, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]

theorem map_sdiff_add_map_of_le (μ : BooleanMeasure M) {a b : M} (h : a ≤ b) :
    μ (b \ a) + μ a = μ b := by
  rw [← μ.map_sup_disjoint disjoint_sdiff_self_left, sdiff_sup_cancel h]

theorem mono (μ : BooleanMeasure M) {a b : M} (h : a ≤ b) : μ a ≤ μ b := by
  rw [← μ.map_sdiff_add_map_of_le h]
  exact le_add_self

theorem map_compl_add (μ : BooleanMeasure M) (a : M) : μ a + μ aᶜ = μ ⊤ := by
  rw [← μ.map_sup_disjoint disjoint_compl_right, sup_compl_eq_top]

theorem map_sdiff_of_le (μ : BooleanMeasure M) {a b : M} (h : a ≤ b) (ha : μ a ≠ ⊤) :
    μ (b \ a) = μ b - μ a :=
  ENNReal.eq_sub_of_add_eq ha (μ.map_sdiff_add_map_of_le h)

theorem map_biSup_finset (μ : BooleanMeasure M) {ι : Type*} (s : Finset ι) (f : ι → M)
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    μ (s.sup f) = ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hdisj
    have hdj : Disjoint (f i) (s.sup f) :=
      Finset.disjoint_sup_right.mpr fun j hj ↦ hdisj.2 j hj (fun hji ↦ hi (hji ▸ hj))
    rw [Finset.sup_insert, μ.map_sup_disjoint hdj, Finset.sum_insert hi, ih hdisj.1]

end Basic

end BooleanMeasure

/-- `ν` on `N` is an extension of `μ` on `M` (where `M ≤ N`) if `ν` agrees with `μ` on `M`. -/
@[nolint defsWithUnderscore, expose]
def IsExtension {α : Type*} [BooleanAlgebra α] {M N : BooleanSubalgebra α}
    (hMN : M ≤ N) (μ : BooleanMeasure M) (ν : BooleanMeasure N) : Prop :=
  ∀ m : M, ν (BooleanSubalgebra.inclusion hMN m) = μ m

/-- A measure `μ` is two-valued if its range consists of precisely two distinct values. -/
@[nolint defsWithUnderscore, expose]
def IsTwoValued {α : Type*} [BooleanAlgebra α] {M : BooleanSubalgebra α}
    (μ : BooleanMeasure M) : Prop :=
  ∃ c₁ c₂ : ℝ≥0∞, c₁ ≠ c₂ ∧ Set.range μ = {c₁, c₂}

/-- A measure `μ` is finite if it assumes no `+∞` value. -/
@[nolint defsWithUnderscore, expose]
def IsFinite {α : Type*} [BooleanAlgebra α] {M : BooleanSubalgebra α}
    (μ : BooleanMeasure M) : Prop :=
  ∀ m : M, μ m ≠ ⊤

theorem isFinite_iff_top_ne_top {α : Type*} [BooleanAlgebra α] {M : BooleanSubalgebra α}
    (μ : BooleanMeasure M) : IsFinite μ ↔ μ ⊤ ≠ ⊤ :=
  ⟨fun h ↦ h ⊤, fun h _ ↦ ne_top_of_le_ne_top h (μ.mono le_top)⟩

/-- A `σ`-field (sub-`σ`-algebra) in a `σ`-Boolean algebra `α`. -/
structure SigmaSubalgebra (α : Type*) [SigmaBooleanAlgebra α]
    extends BooleanSubalgebra α where
  /-- Closure under countable suprema. -/
  csup_mem' : ∀ s : ℕ → α, (∀ n, s n ∈ carrier) → SigmaBooleanAlgebra.csup s ∈ carrier

namespace SigmaSubalgebra

variable {α : Type*} [SigmaBooleanAlgebra α]

@[nolint defsWithUnderscore] instance instSetLike : SetLike (SigmaSubalgebra α) α where
  coe M := M.carrier
  coe_injective M N h := by
    cases M; cases N
    congr
    exact SetLike.coe_injective h

@[ext]
theorem ext {M N : SigmaSubalgebra α} (h : ∀ a, a ∈ M ↔ a ∈ N) : M = N :=
  SetLike.ext h

theorem mem_toBooleanSubalgebra {M : SigmaSubalgebra α} {a : α} :
    a ∈ M.toBooleanSubalgebra ↔ a ∈ M := Iff.rfl

theorem csup_mem (M : SigmaSubalgebra α) {s : ℕ → α} (hs : ∀ n, s n ∈ M) :
    SigmaBooleanAlgebra.csup s ∈ M :=
  M.csup_mem' s hs

theorem cinf_mem (M : SigmaSubalgebra α) {s : ℕ → α} (hs : ∀ n, s n ∈ M) :
    SigmaBooleanAlgebra.cinf s ∈ M := by
  rw [SigmaBooleanAlgebra.cinf_def]
  exact M.toBooleanSubalgebra.compl_mem (M.csup_mem fun n ↦ M.toBooleanSubalgebra.compl_mem (hs n))

/-- The largest `σ`-field in `α` (the whole `σ`-algebra `α`). -/
@[nolint defsWithUnderscore] def top : SigmaSubalgebra α where
  toBooleanSubalgebra := ⊤
  csup_mem' _ _ := trivial

end SigmaSubalgebra

/-- Countable additivity (`σ`-measure property) of a measure `μ` on a `σ`-field `M`. -/
@[nolint defsWithUnderscore, expose]
def IsSigmaMeasure {α : Type*} [SigmaBooleanAlgebra α] {M : SigmaSubalgebra α}
    (μ : BooleanMeasure M.toBooleanSubalgebra) : Prop :=
  ∀ s : ℕ → M.toBooleanSubalgebra, Pairwise (Function.onFun Disjoint s) →
    μ ⟨SigmaBooleanAlgebra.csup (fun n ↦ (s n : α)), M.csup_mem (fun n ↦ (s n).2)⟩ =
      ∑' n, μ (s n)

/-! ### §1. Extension of Fields -/

section FieldExtension

variable {α : Type*} [BooleanAlgebra α]

/-- **§1 (i)** (`main.tex:57`): `[M, Z'] = [M, Z]`.
(Note: `main.tex:57` omits the prime due to a print/OCR artifact.) -/
theorem adjoin_compl (M : BooleanSubalgebra α) (Z : α) :
    M.adjoin Zᶜ = M.adjoin Z := by
  refine SetLike.ext fun E ↦ ?_
  simp only [BooleanSubalgebra.mem_adjoin_iff, compl_compl]
  constructor
  · rintro ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    exact ⟨m₂, hm₂, m₁, hm₁, sup_comm _ _⟩
  · rintro ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    exact ⟨m₂, hm₂, m₁, hm₁, sup_comm _ _⟩

/-- **§1 (ii)** (`main.tex:59`): `[M, Z]` is the smallest field in `α` including `M` and `{Z}`. -/
theorem adjoin_minimal (M : BooleanSubalgebra α) (Z : α) :
    M ≤ M.adjoin Z ∧ Z ∈ M.adjoin Z ∧
      ∀ N : BooleanSubalgebra α, M ≤ N → Z ∈ N → M.adjoin Z ≤ N :=
  ⟨M.le_adjoin Z, M.mem_adjoin_self Z, fun _ hMN hZN ↦
    BooleanSubalgebra.closure_le.mpr (Set.insert_subset hZN hMN)⟩

/-- **§1 (iii)** (`main.tex:61-65`): Disjoint elements in `[M, Z]` admit representations with
pairwise disjoint `M`-coefficients. -/
theorem exists_disjoint_adjoin_repr {M : BooleanSubalgebra α} {Z E₁ E₂ : α}
    (hE₁ : E₁ ∈ M.adjoin Z) (hE₂ : E₂ ∈ M.adjoin Z) (hdisj : Disjoint E₁ E₂) :
    ∃ M₁ ∈ M, ∃ M₂ ∈ M, ∃ N₁ ∈ M, ∃ N₂ ∈ M,
      E₁ = (M₁ ⊓ Z) ⊔ (N₁ ⊓ Zᶜ) ∧
      E₂ = (M₂ ⊓ Z) ⊔ (N₂ ⊓ Zᶜ) ∧
      Disjoint M₁ M₂ ∧ Disjoint N₁ N₂ := by
  rcases BooleanSubalgebra.mem_adjoin_iff.mp hE₁ with ⟨A₁, hA₁, B₁, hB₁, rfl⟩
  rcases BooleanSubalgebra.mem_adjoin_iff.mp hE₂ with ⟨A₂, hA₂, B₂, hB₂, rfl⟩
  have hZ : Disjoint (A₁ ⊓ Z) (A₂ ⊓ Z) :=
    hdisj.mono le_sup_left le_sup_left
  have hZc : Disjoint (B₁ ⊓ Zᶜ) (B₂ ⊓ Zᶜ) :=
    hdisj.mono le_sup_right le_sup_right
  refine ⟨A₁, hA₁, A₂ \ A₁, M.sdiff_mem hA₂ hA₁, B₁, hB₁, B₂ \ B₁, M.sdiff_mem hB₂ hB₁,
    rfl, ?_, disjoint_sdiff_self_right, disjoint_sdiff_self_right⟩
  have hA : (A₂ \ A₁) ⊓ Z = A₂ ⊓ Z := by
    apply le_antisymm (inf_le_inf_right Z sdiff_le)
    rw [sdiff_eq, inf_right_comm, le_inf_iff]
    refine ⟨le_rfl, le_compl_iff_disjoint_right.mpr ?_⟩
    rw [disjoint_iff]
    calc (A₂ ⊓ Z) ⊓ A₁ = A₁ ⊓ (A₂ ⊓ (Z ⊓ Z)) := by rw [inf_idem, inf_comm]
      _ = (A₁ ⊓ Z) ⊓ (A₂ ⊓ Z) := by ac_rfl
      _ = ⊥ := hZ.eq_bot
  have hB : (B₂ \ B₁) ⊓ Zᶜ = B₂ ⊓ Zᶜ := by
    apply le_antisymm (inf_le_inf_right Zᶜ sdiff_le)
    rw [sdiff_eq, inf_right_comm, le_inf_iff]
    refine ⟨le_rfl, le_compl_iff_disjoint_right.mpr ?_⟩
    rw [disjoint_iff]
    calc (B₂ ⊓ Zᶜ) ⊓ B₁ = B₁ ⊓ (B₂ ⊓ (Zᶜ ⊓ Zᶜ)) := by rw [inf_idem, inf_comm]
      _ = (B₁ ⊓ Zᶜ) ⊓ (B₂ ⊓ Zᶜ) := by ac_rfl
      _ = ⊥ := hZc.eq_bot
  rw [hA, hB]

end FieldExtension

/-! ### §2. Interior and Exterior Measure -/

section InnerOuterMeasure

variable {α : Type*} [BooleanAlgebra α] {M : BooleanSubalgebra α}

/-- Interior measure `μ_i(E) = sup {μ(m) | m ∈ M, m ≤ E}`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def innerMeasure (μ : BooleanMeasure M) (E : α) : ℝ≥0∞ :=
  ⨆ m : {m : M // (m : α) ≤ E}, μ m.1

/-- Exterior measure `μ_e(E) = inf {μ(m) | m ∈ M, E ≤ m}`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def outerMeasure (μ : BooleanMeasure M) (E : α) : ℝ≥0∞ :=
  ⨅ m : {m : M // E ≤ (m : α)}, μ m.1

theorem innerMeasure_eq_sSup (μ : BooleanMeasure M) (E : α) :
    innerMeasure μ E = sSup ((fun m : M ↦ μ m) '' {m : M | (m : α) ≤ E}) := by
  rw [innerMeasure, sSup_image, iSup_subtype']
  rfl

theorem outerMeasure_eq_sInf (μ : BooleanMeasure M) (E : α) :
    outerMeasure μ E = sInf ((fun m : M ↦ μ m) '' {m : M | E ≤ (m : α)}) := by
  rw [outerMeasure, sInf_image, iInf_subtype']
  rfl

theorem apply_le_innerMeasure (μ : BooleanMeasure M) {E : α} {m : M} (hm : (m : α) ≤ E) :
    μ m ≤ innerMeasure μ E :=
  le_iSup (fun x : {x : M // (x : α) ≤ E} ↦ μ x.1) ⟨m, hm⟩

theorem outerMeasure_le_apply (μ : BooleanMeasure M) {E : α} {m : M} (hm : E ≤ (m : α)) :
    outerMeasure μ E ≤ μ m :=
  iInf_le (fun x : {x : M // E ≤ (x : α)} ↦ μ x.1) ⟨m, hm⟩

theorem innerMeasure_le_outerMeasure (μ : BooleanMeasure M) (E : α) :
    innerMeasure μ E ≤ outerMeasure μ E :=
  iSup_le fun m ↦ le_iInf fun n ↦ μ.mono (Subtype.coe_le_coe.mp (m.2.trans n.2))

theorem innerMeasure_mono (μ : BooleanMeasure M) {A B : α} (h : A ≤ B) :
    innerMeasure μ A ≤ innerMeasure μ B :=
  iSup_le fun m ↦ apply_le_innerMeasure μ (m.2.trans h)

theorem outerMeasure_mono (μ : BooleanMeasure M) {A B : α} (h : A ≤ B) :
    outerMeasure μ A ≤ outerMeasure μ B :=
  le_iInf fun n ↦ outerMeasure_le_apply μ (h.trans n.2)

@[simp]
theorem innerMeasure_coe (μ : BooleanMeasure M) (m : M) :
    innerMeasure μ (m : α) = μ m :=
  le_antisymm (iSup_le fun k ↦ μ.mono (Subtype.coe_le_coe.mp k.2))
    (apply_le_innerMeasure μ le_rfl)

@[simp]
theorem outerMeasure_coe (μ : BooleanMeasure M) (m : M) :
    outerMeasure μ (m : α) = μ m :=
  le_antisymm (outerMeasure_le_apply μ le_rfl)
    (le_iInf fun k ↦ μ.mono (Subtype.coe_le_coe.mp k.2))

@[simp]
theorem innerMeasure_bot (μ : BooleanMeasure M) : innerMeasure μ (⊥ : α) = 0 := by
  simpa using innerMeasure_coe μ ⊥

@[simp]
theorem outerMeasure_bot (μ : BooleanMeasure M) : outerMeasure μ (⊥ : α) = 0 := by
  simpa using outerMeasure_coe μ ⊥

/-- **§2 (i)** (`main.tex:75-78`): If `A ⊓ B = ⊥` and `A ⊔ B ∈ M`, then
`μ_i(A) + μ_e(B) = μ(A ⊔ B)`. -/
theorem innerMeasure_add_outerMeasure (μ : BooleanMeasure M) {A B : α}
    (hdisj : Disjoint A B) {m : M} (hm : (m : α) = A ⊔ B) :
    innerMeasure μ A + outerMeasure μ B = μ m := by
  apply le_antisymm
  · have h_nonempty : Nonempty {k : M // (k : α) ≤ A} := ⟨⟨⊥, bot_le⟩⟩
    rw [innerMeasure, ENNReal.iSup_add]
    refine iSup_le fun k ↦ ?_
    have hB : B ≤ ((m \ k.1 : M) : α) := by
      change B ≤ (m : α) \ (k.1 : α)
      rw [hm, sdiff_eq, le_inf_iff]
      exact ⟨le_sup_right, le_compl_iff_disjoint_right.mpr (hdisj.symm.mono_right k.2)⟩
    calc μ k.1 + outerMeasure μ B
        ≤ μ k.1 + μ (m \ k.1) := add_le_add_right (outerMeasure_le_apply μ hB) _
      _ = μ (m \ k.1) + μ k.1 := add_comm _ _
      _ = μ m := μ.map_sdiff_add_map_of_le (Subtype.coe_le_coe.mp (k.2.trans (hm ▸ le_sup_left)))
  · have h_nonempty : Nonempty {n : M // B ≤ (n : α)} := ⟨⟨⊤, le_top⟩⟩
    rw [outerMeasure, ENNReal.add_iInf]
    refine le_iInf fun n ↦ ?_
    let n₁ : M := n.1 ⊓ m
    have hn₁_le : μ n₁ ≤ μ n.1 := μ.mono inf_le_left
    have hB_n₁ : B ≤ (n₁ : α) := le_inf n.2 (hm ▸ le_sup_right)
    have hm_n₁ : ((m \ n₁ : M) : α) ≤ A := by
      change (m : α) \ (n₁ : α) ≤ A
      rw [sdiff_le_iff, hm]
      exact sup_le le_sup_right (hB_n₁.trans le_sup_left)
    calc μ m = μ (m \ n₁) + μ n₁ := (μ.map_sdiff_add_map_of_le inf_le_right).symm
      _ ≤ innerMeasure μ A + μ n.1 :=
        add_le_add (apply_le_innerMeasure μ hm_n₁) hn₁_le

/-- **§2 (ii), interior part** (`main.tex:80-83`): If `A ≤ M₀`, `B ≤ N₀` with `M₀, N₀ ∈ M` and
`Disjoint M₀ N₀`, then `μ_i(A ⊔ B) = μ_i(A) + μ_i(B)`. -/
theorem innerMeasure_sup_of_disjoint_bound (μ : BooleanMeasure M) {A B : α}
    {m₀ n₀ : M} (hA : A ≤ (m₀ : α)) (hB : B ≤ (n₀ : α)) (hdisj : Disjoint m₀ n₀) :
    innerMeasure μ (A ⊔ B) = innerMeasure μ A + innerMeasure μ B := by
  have hdisj' : Disjoint (m₀ : α) (n₀ : α) :=
    disjoint_iff.mpr (congrArg Subtype.val hdisj.eq_bot)
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    have hk_le : (k.1 : α) ≤ (m₀ : α) ⊔ (n₀ : α) :=
      k.2.trans (sup_le (hA.trans le_sup_left) (hB.trans le_sup_right))
    have hkm : ((k.1 ⊓ m₀ : M) : α) ≤ A := by
      calc ((k.1 ⊓ m₀ : M) : α) = (k.1 : α) ⊓ (m₀ : α) := rfl
        _ ≤ (A ⊔ B) ⊓ (m₀ : α) := inf_le_inf_right _ k.2
        _ = (A ⊓ (m₀ : α)) ⊔ (B ⊓ (m₀ : α)) := inf_sup_right _ _ _
        _ = A ⊓ (m₀ : α) := by
          rw [disjoint_iff.mp (hdisj'.symm.mono hB le_rfl), sup_bot_eq]
        _ ≤ A := inf_le_left
    have hkn : ((k.1 ⊓ n₀ : M) : α) ≤ B := by
      calc ((k.1 ⊓ n₀ : M) : α) = (k.1 : α) ⊓ (n₀ : α) := rfl
        _ ≤ (A ⊔ B) ⊓ (n₀ : α) := inf_le_inf_right _ k.2
        _ = (A ⊓ (n₀ : α)) ⊔ (B ⊓ (n₀ : α)) := inf_sup_right _ _ _
        _ = B ⊓ (n₀ : α) := by
          rw [disjoint_iff.mp (hdisj'.mono hA le_rfl), bot_sup_eq]
        _ ≤ B := inf_le_left
    have hk_eq : k.1 = (k.1 ⊓ m₀) ⊔ (k.1 ⊓ n₀) := by
      apply Subtype.ext
      change (k.1 : α) = ((k.1 : α) ⊓ (m₀ : α)) ⊔ ((k.1 : α) ⊓ (n₀ : α))
      rw [← inf_sup_left, inf_eq_left.mpr hk_le]
    have hkm_kn : Disjoint (k.1 ⊓ m₀) (k.1 ⊓ n₀) :=
      hdisj.mono inf_le_right inf_le_right
    calc μ k.1 = μ ((k.1 ⊓ m₀) ⊔ (k.1 ⊓ n₀)) := congrArg μ hk_eq
      _ = μ (k.1 ⊓ m₀) + μ (k.1 ⊓ n₀) := μ.map_sup_disjoint hkm_kn
      _ ≤ innerMeasure μ A + innerMeasure μ B :=
        add_le_add (apply_le_innerMeasure μ hkm) (apply_le_innerMeasure μ hkn)
  · have h_neA : Nonempty {k : M // (k : α) ≤ A} := ⟨⟨⊥, bot_le⟩⟩
    have h_neB : Nonempty {l : M // (l : α) ≤ B} := ⟨⟨⊥, bot_le⟩⟩
    rw [innerMeasure, innerMeasure, ENNReal.iSup_add]
    refine iSup_le fun k ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun l ↦ ?_
    have hkl : Disjoint k.1 l.1 :=
      hdisj.mono (Subtype.coe_le_coe.mp (k.2.trans hA)) (Subtype.coe_le_coe.mp (l.2.trans hB))
    calc μ k.1 + μ l.1 = μ (k.1 ⊔ l.1) := (μ.map_sup_disjoint hkl).symm
      _ ≤ innerMeasure μ (A ⊔ B) :=
        apply_le_innerMeasure μ (sup_le (k.2.trans le_sup_left) (l.2.trans le_sup_right))

/-- **§2 (ii), exterior part** (`main.tex:80-83`): If `A ≤ M₀`, `B ≤ N₀` with `M₀, N₀ ∈ M` and
`Disjoint M₀ N₀`, then `μ_e(A ⊔ B) = μ_e(A) + μ_e(B)`. -/
theorem outerMeasure_sup_of_disjoint_bound (μ : BooleanMeasure M) {A B : α}
    {m₀ n₀ : M} (hA : A ≤ (m₀ : α)) (hB : B ≤ (n₀ : α)) (hdisj : Disjoint m₀ n₀) :
    outerMeasure μ (A ⊔ B) = outerMeasure μ A + outerMeasure μ B := by
  apply le_antisymm
  · have h_neA : Nonempty {k : M // A ≤ (k : α)} := ⟨⟨⊤, le_top⟩⟩
    have h_neB : Nonempty {l : M // B ≤ (l : α)} := ⟨⟨⊤, le_top⟩⟩
    have h_rhs : outerMeasure μ A + outerMeasure μ B =
        ⨅ k : {k : M // A ≤ (k : α)}, ⨅ l : {l : M // B ≤ (l : α)}, (μ k.1 + μ l.1) := by
      rw [outerMeasure, outerMeasure, ENNReal.iInf_add]
      simp_rw [ENNReal.add_iInf]
    rw [h_rhs]
    refine le_iInf fun k ↦ le_iInf fun l ↦ ?_
    have hkm_ln : Disjoint (k.1 ⊓ m₀) (l.1 ⊓ n₀) :=
      hdisj.mono inf_le_right inf_le_right
    have hAB_le : A ⊔ B ≤ (((k.1 ⊓ m₀) ⊔ (l.1 ⊓ n₀) : M) : α) :=
      sup_le (le_trans (le_inf k.2 hA) le_sup_left) (le_trans (le_inf l.2 hB) le_sup_right)
    calc outerMeasure μ (A ⊔ B)
        ≤ μ ((k.1 ⊓ m₀) ⊔ (l.1 ⊓ n₀)) := outerMeasure_le_apply μ hAB_le
      _ = μ (k.1 ⊓ m₀) + μ (l.1 ⊓ n₀) := μ.map_sup_disjoint hkm_ln
      _ ≤ μ k.1 + μ l.1 := add_le_add (μ.mono inf_le_left) (μ.mono inf_le_left)
  · refine le_iInf fun k ↦ ?_
    have hA_le : A ≤ ((k.1 ⊓ m₀ : M) : α) := le_inf (le_sup_left.trans k.2) hA
    have hB_le : B ≤ ((k.1 ⊓ n₀ : M) : α) := le_inf (le_sup_right.trans k.2) hB
    have hkm_kn : Disjoint (k.1 ⊓ m₀) (k.1 ⊓ n₀) :=
      hdisj.mono inf_le_right inf_le_right
    have hsup_le : (k.1 ⊓ m₀) ⊔ (k.1 ⊓ n₀) ≤ k.1 := sup_le inf_le_left inf_le_left
    calc outerMeasure μ A + outerMeasure μ B
        ≤ μ (k.1 ⊓ m₀) + μ (k.1 ⊓ n₀) :=
          add_le_add (outerMeasure_le_apply μ hA_le) (outerMeasure_le_apply μ hB_le)
      _ = μ ((k.1 ⊓ m₀) ⊔ (k.1 ⊓ n₀)) := (μ.map_sup_disjoint hkm_kn).symm
      _ ≤ μ k.1 := μ.mono hsup_le

end InnerOuterMeasure

/-! ### §3. Problem of Extensions of Measure -/

section ExtensionBounds

variable {α : Type*} [BooleanAlgebra α]

/-- **§3 (i) `(*)`** (`main.tex:87-90`): Every extension `ν` of `μ` to a larger field `N ≥ M`
satisfies `μ_i(n) ≤ ν(n) ≤ μ_e(n)` for all `n ∈ N`. -/
theorem innerMeasure_le_extension_le_outerMeasure {M N : BooleanSubalgebra α}
    (hMN : M ≤ N) {μ : BooleanMeasure M} {ν : BooleanMeasure N}
    (hν : IsExtension hMN μ ν) (n : N) :
    innerMeasure μ (n : α) ≤ ν n ∧ ν n ≤ outerMeasure μ (n : α) := by
  refine ⟨iSup_le fun m ↦ ?_, le_iInf fun m ↦ ?_⟩
  · rw [← hν m.1]
    exact ν.mono (Subtype.coe_le_coe.mp m.2)
  · rw [← hν m.1]
    exact ν.mono (Subtype.coe_le_coe.mp m.2)

end ExtensionBounds

open scoped Topology

/-! ### Operations on `BooleanMeasure` -/

namespace BooleanMeasure

variable {α : Type*} [BooleanAlgebra α] {M : BooleanSubalgebra α}

/-- Pointwise sum of two measures on `M`. -/
@[nolint defsWithUnderscore, expose] def add (μ₁ μ₂ : BooleanMeasure M) : BooleanMeasure M where
  toFun m := μ₁ m + μ₂ m
  map_bot' := by simp
  map_sup_disjoint' a b hab := by
    simp only [μ₁.map_sup_disjoint hab, μ₂.map_sup_disjoint hab]
    ac_rfl

@[nolint defsWithUnderscore] instance instAdd : Add (BooleanMeasure M) where
  add := add

@[simp]
theorem add_apply (μ₁ μ₂ : BooleanMeasure M) (m : M) : (μ₁ + μ₂) m = μ₁ m + μ₂ m := rfl

/-- Scalar multiple of a measure by `c : ℝ≥0∞`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def smul (c : ℝ≥0∞) (μ : BooleanMeasure M) : BooleanMeasure M where
  toFun m := c * μ m
  map_bot' := by simp
  map_sup_disjoint' a b hab := by
    simp only [μ.map_sup_disjoint hab, mul_add]

@[nolint defsWithUnderscore] noncomputable instance instSMul : SMul ℝ≥0∞ (BooleanMeasure M) where
  smul := smul

@[simp]
theorem smul_apply (c : ℝ≥0∞) (μ : BooleanMeasure M) (m : M) : (c • μ) m = c * μ m := rfl

/-- Transport a `BooleanMeasure` along an equality of `BooleanSubalgebra`s. -/
@[nolint defsWithUnderscore, expose]
def castSubalgebra {M N : BooleanSubalgebra α} (h : M = N) (μ : BooleanMeasure M) :
    BooleanMeasure N where
  toFun n := μ ⟨n.1, h ▸ n.2⟩
  map_bot' := μ.map_bot
  map_sup_disjoint' a b hab := by
    have hbot : (a : α) ⊓ (b : α) = ⊥ := congrArg Subtype.val hab.eq_bot
    have hab' : Disjoint (⟨(a : α), h ▸ a.2⟩ : M) ⟨(b : α), h ▸ b.2⟩ :=
      disjoint_iff.mpr (Subtype.ext hbot)
    exact μ.map_sup_disjoint hab'

@[simp]
theorem castSubalgebra_apply {M N : BooleanSubalgebra α} (h : M = N) (μ : BooleanMeasure M)
    (n : N) : castSubalgebra h μ n = μ ⟨n.1, h ▸ n.2⟩ := rfl

end BooleanMeasure

/-! ### §4. Canonical Extensions -/

section CanonicalExtensions

variable {α : Type*} [BooleanAlgebra α]

/-- **§4 Lemma (interior part)** (`main.tex:103-129`): `ν_*(E) = μ_i(E ⊓ Z)` is a measure on
`[M, Z]`. -/
@[nolint defsWithUnderscore, expose] noncomputable def innerAdjoinMeasure {M : BooleanSubalgebra α}
    (μ : BooleanMeasure M) (Z : α) : BooleanMeasure (M.adjoin Z) where
  toFun E := innerMeasure μ ((E : α) ⊓ Z)
  map_bot' := by simp
  map_sup_disjoint' E₁ E₂ hdisj := by
    have hdisj' : Disjoint (E₁ : α) (E₂ : α) :=
      disjoint_iff.mpr (congrArg Subtype.val hdisj.eq_bot)
    rcases exists_disjoint_adjoin_repr E₁.2 E₂.2 hdisj' with
      ⟨M₁, hM₁, M₂, hM₂, N₁, _, N₂, _, hE₁, hE₂, hMdisj, _⟩
    have hEZ₁ : (E₁ : α) ⊓ Z = M₁ ⊓ Z := by
      rw [hE₁, inf_sup_right, inf_assoc M₁ Z Z, inf_idem,
        inf_assoc N₁ Zᶜ Z, compl_inf_self, inf_bot_eq, sup_bot_eq]
    have hEZ₂ : (E₂ : α) ⊓ Z = M₂ ⊓ Z := by
      rw [hE₂, inf_sup_right, inf_assoc M₂ Z Z, inf_idem,
        inf_assoc N₂ Zᶜ Z, compl_inf_self, inf_bot_eq, sup_bot_eq]
    have hsup : ((E₁ ⊔ E₂ : M.adjoin Z) : α) ⊓ Z = (M₁ ⊓ Z) ⊔ (M₂ ⊓ Z) := by
      change ((E₁ : α) ⊔ (E₂ : α)) ⊓ Z = (M₁ ⊓ Z) ⊔ (M₂ ⊓ Z)
      rw [inf_sup_right, hEZ₁, hEZ₂]
    have hMdisj' : Disjoint (⟨M₁, hM₁⟩ : M) ⟨M₂, hM₂⟩ := by
      rw [disjoint_iff]
      exact Subtype.ext hMdisj.eq_bot
    rw [hsup, hEZ₁, hEZ₂]
    exact innerMeasure_sup_of_disjoint_bound μ (m₀ := ⟨M₁, hM₁⟩) (n₀ := ⟨M₂, hM₂⟩)
      inf_le_left inf_le_left hMdisj'

@[simp]
theorem innerAdjoinMeasure_apply {M : BooleanSubalgebra α} (μ : BooleanMeasure M) (Z : α)
    (E : M.adjoin Z) : innerAdjoinMeasure μ Z E = innerMeasure μ ((E : α) ⊓ Z) := rfl

/-- **§4 Lemma (exterior part)** (`main.tex:103-129`): `ν^*(E) = μ_e(E ⊓ Z)` is a measure on
`[M, Z]`. -/
@[nolint defsWithUnderscore, expose] noncomputable def outerAdjoinMeasure {M : BooleanSubalgebra α}
    (μ : BooleanMeasure M) (Z : α) : BooleanMeasure (M.adjoin Z) where
  toFun E := outerMeasure μ ((E : α) ⊓ Z)
  map_bot' := by simp
  map_sup_disjoint' E₁ E₂ hdisj := by
    have hdisj' : Disjoint (E₁ : α) (E₂ : α) :=
      disjoint_iff.mpr (congrArg Subtype.val hdisj.eq_bot)
    rcases exists_disjoint_adjoin_repr E₁.2 E₂.2 hdisj' with
      ⟨M₁, hM₁, M₂, hM₂, N₁, _, N₂, _, hE₁, hE₂, hMdisj, _⟩
    have hEZ₁ : (E₁ : α) ⊓ Z = M₁ ⊓ Z := by
      rw [hE₁, inf_sup_right, inf_assoc M₁ Z Z, inf_idem,
        inf_assoc N₁ Zᶜ Z, compl_inf_self, inf_bot_eq, sup_bot_eq]
    have hEZ₂ : (E₂ : α) ⊓ Z = M₂ ⊓ Z := by
      rw [hE₂, inf_sup_right, inf_assoc M₂ Z Z, inf_idem,
        inf_assoc N₂ Zᶜ Z, compl_inf_self, inf_bot_eq, sup_bot_eq]
    have hsup : ((E₁ ⊔ E₂ : M.adjoin Z) : α) ⊓ Z = (M₁ ⊓ Z) ⊔ (M₂ ⊓ Z) := by
      change ((E₁ : α) ⊔ (E₂ : α)) ⊓ Z = (M₁ ⊓ Z) ⊔ (M₂ ⊓ Z)
      rw [inf_sup_right, hEZ₁, hEZ₂]
    have hMdisj' : Disjoint (⟨M₁, hM₁⟩ : M) ⟨M₂, hM₂⟩ := by
      rw [disjoint_iff]
      exact Subtype.ext hMdisj.eq_bot
    rw [hsup, hEZ₁, hEZ₂]
    exact outerMeasure_sup_of_disjoint_bound μ (m₀ := ⟨M₁, hM₁⟩) (n₀ := ⟨M₂, hM₂⟩)
      inf_le_left inf_le_left hMdisj'

@[simp]
theorem outerAdjoinMeasure_apply {M : BooleanSubalgebra α} (μ : BooleanMeasure M) (Z : α)
    (E : M.adjoin Z) : outerAdjoinMeasure μ Z E = outerMeasure μ ((E : α) ⊓ Z) := rfl

/-- **§4 (1)** (`main.tex:134`): Lower canonical extension
`μ̲(E) = μ_i(E ⊓ Z) + μ_e(E ⊓ Zᶜ)` on `[M, Z]`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def lowerCanonicalExtension {M : BooleanSubalgebra α}
    (μ : BooleanMeasure M) (Z : α) : BooleanMeasure (M.adjoin Z) :=
  innerAdjoinMeasure μ Z + BooleanMeasure.castSubalgebra (adjoin_compl M Z)
    (outerAdjoinMeasure μ Zᶜ)

@[simp]
theorem lowerCanonicalExtension_apply {M : BooleanSubalgebra α} (μ : BooleanMeasure M)
    (Z : α) (E : M.adjoin Z) :
    lowerCanonicalExtension μ Z E = innerMeasure μ ((E : α) ⊓ Z) + outerMeasure μ ((E : α) ⊓ Zᶜ) :=
  rfl

/-- **§4 (2)** (`main.tex:135`): Upper canonical extension
`μ̄(E) = μ_e(E ⊓ Z) + μ_i(E ⊓ Zᶜ)` on `[M, Z]`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def upperCanonicalExtension {M : BooleanSubalgebra α}
    (μ : BooleanMeasure M) (Z : α) : BooleanMeasure (M.adjoin Z) :=
  outerAdjoinMeasure μ Z + BooleanMeasure.castSubalgebra (adjoin_compl M Z)
    (innerAdjoinMeasure μ Zᶜ)

@[simp]
theorem upperCanonicalExtension_apply {M : BooleanSubalgebra α} (μ : BooleanMeasure M)
    (Z : α) (E : M.adjoin Z) :
    upperCanonicalExtension μ Z E = outerMeasure μ ((E : α) ⊓ Z) + innerMeasure μ ((E : α) ⊓ Zᶜ) :=
  rfl

/-- **§4 Theorem 1** (`main.tex:132-146`): `μ̲` and `μ̄` are extensions of `μ` to `[M, Z]`
satisfying `(1')` `μ̲(Z) = μ_i(Z)` and `(2')` `μ̄(Z) = μ_e(Z)`. -/
theorem theorem1 {M : BooleanSubalgebra α} (μ : BooleanMeasure M) (Z : α) :
    IsExtension (M.le_adjoin Z) μ (lowerCanonicalExtension μ Z) ∧
    IsExtension (M.le_adjoin Z) μ (upperCanonicalExtension μ Z) ∧
    lowerCanonicalExtension μ Z ⟨Z, M.mem_adjoin_self Z⟩ = innerMeasure μ Z ∧
    upperCanonicalExtension μ Z ⟨Z, M.mem_adjoin_self Z⟩ = outerMeasure μ Z := by
  have hsplit : ∀ m : α, m = (m ⊓ Z) ⊔ (m ⊓ Zᶜ) := fun m ↦ by
    rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    change innerMeasure μ ((m : α) ⊓ Z) + outerMeasure μ ((m : α) ⊓ Zᶜ) = μ m
    exact innerMeasure_add_outerMeasure μ
      (disjoint_compl_right.mono inf_le_right inf_le_right) (hsplit m)
  · intro m
    change outerMeasure μ ((m : α) ⊓ Z) + innerMeasure μ ((m : α) ⊓ Zᶜ) = μ m
    rw [add_comm]
    exact innerMeasure_add_outerMeasure μ
      (disjoint_compl_left.mono inf_le_right inf_le_right) (by rw [sup_comm]; exact hsplit m)
  · simp [lowerCanonicalExtension_apply]
  · simp [upperCanonicalExtension_apply]

/-- Key approximation lemma for §4 (i): every value assumed by `lowerCanonicalExtension μ Z`
lies in the topological closure of `Set.range μ` in `[0, +∞]`. -/
private theorem range_lowerCanonicalExtension_subset_closure {M : BooleanSubalgebra α}
    (μ : BooleanMeasure M) (Z : α) :
    Set.range (lowerCanonicalExtension μ Z) ⊆ closure (Set.range μ) := by
  rintro _ ⟨E, rfl⟩
  rw [lowerCanonicalExtension_apply]
  set a := innerMeasure μ ((E : α) ⊓ Z)
  set b := outerMeasure μ ((E : α) ⊓ Zᶜ)
  by_cases htop : a + b = ⊤
  · rw [htop]
    rw [ENNReal.add_eq_top] at htop
    rcases htop with ha | hb
    · have hseq : ∀ n : ℕ, ∃ m : M, (n : ℝ≥0∞) < μ m := by
        intro n
        have hlt : (n : ℝ≥0∞) < innerMeasure μ ((E : α) ⊓ Z) := by
          change (n : ℝ≥0∞) < a
          rw [ha]
          exact ENNReal.natCast_lt_top n
        rcases lt_iSup_iff.mp hlt with ⟨m, hm⟩
        exact ⟨m.1, hm⟩
      choose m hm using hseq
      refine mem_closure_of_tendsto
        (tendsto_nhds_top_mono ENNReal.tendsto_nat_nhds_top
          (Filter.Eventually.of_forall fun n ↦ (hm n).le))
        (Filter.Eventually.of_forall fun n ↦ ⟨m n, rfl⟩)
    · have htop_m : μ ⊤ = ⊤ := by
        apply top_le_iff.mp
        rw [← hb]
        exact outerMeasure_le_apply μ (le_top : (E : α) ⊓ Zᶜ ≤ ((⊤ : M) : α))
      exact subset_closure ⟨⊤, htop_m⟩
  · have ha_ne : a ≠ ⊤ := fun h ↦ htop (by simp [h])
    have hb_ne : b ≠ ⊤ := fun h ↦ htop (by simp [h])
    have happrox : ∀ n : ℕ, ∃ y ∈ Set.range μ, y ≠ ⊤ ∧
        a + b ≤ y + ((n : ℝ≥0∞) + 1)⁻¹ ∧
        y ≤ a + b + ((n : ℝ≥0∞) + 1)⁻¹ := by
      intro n
      let ε₀ : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹
      have hε₀_pos : 0 < ε₀ := ENNReal.inv_pos.mpr
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
      have hε₀_ne : ε₀ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
      let δ : ℝ≥0∞ := ε₀ / 2
      have hδ_pos : 0 < δ := ENNReal.div_pos hε₀_pos.ne' ENNReal.ofNat_ne_top
      have hδ_ne : δ ≠ ⊤ := ENNReal.div_ne_top hε₀_ne two_ne_zero
      have hm_ex : ∃ m : {m : M // (m : α) ≤ (E : α) ⊓ Z}, a ≤ μ m.1 + δ ∧ μ m.1 ≤ a := by
        by_cases ha_le : a ≤ δ
        · exact ⟨⟨⊥, bot_le⟩, by simpa using ha_le, by simp⟩
        · have hlt : a - δ < innerMeasure μ ((E : α) ⊓ Z) := by
            change a - δ < a
            exact ENNReal.sub_lt_self ha_ne (ne_of_gt (lt_of_le_of_lt zero_le
              (not_le.mp ha_le))) hδ_pos.ne'
          rcases lt_iSup_iff.mp hlt with ⟨m, hm⟩
          exact ⟨m, le_trans le_tsub_add (add_le_add hm.le le_rfl), apply_le_innerMeasure μ m.2⟩
      have hn_ex : ∃ k : {k : M // (E : α) ⊓ Zᶜ ≤ (k : α)}, μ k.1 < b + δ := by
        have hlt : outerMeasure μ ((E : α) ⊓ Zᶜ) < b + δ := by
          change b < b + δ
          exact ENNReal.lt_add_right hb_ne hδ_pos.ne'
        exact iInf_lt_iff.mp hlt
      rcases hm_ex with ⟨m, hm_ge, hm_le⟩
      rcases hn_ex with ⟨k, hk_lt⟩
      let k' : M := k.1 \ m.1
      have hdisj_mk : Disjoint m.1 k' := disjoint_sdiff_self_right
      have hk'_bound : (E : α) ⊓ Zᶜ ≤ (k' : α) := by
        change (E : α) ⊓ Zᶜ ≤ (k.1 : α) \ (m.1 : α)
        rw [sdiff_eq, le_inf_iff]
        refine ⟨k.2, le_compl_iff_disjoint_right.mpr ?_⟩
        exact (disjoint_compl_right.mono inf_le_right inf_le_right).symm.mono_right m.2
      have hb_le_k' : b ≤ μ k' := outerMeasure_le_apply μ hk'_bound
      have hk'_lt : μ k' < b + δ := lt_of_le_of_lt (μ.mono sdiff_le) hk_lt
      have h2δ : δ + δ = ε₀ := ENNReal.add_halves ε₀
      refine ⟨μ (m.1 ⊔ k'), ⟨m.1 ⊔ k', rfl⟩, ?_, ?_, ?_⟩
      · rw [μ.map_sup_disjoint hdisj_mk]
        exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ha_ne hm_le,
          ne_top_of_lt (lt_of_lt_of_le hk'_lt
            (ENNReal.add_lt_top.mpr ⟨hb_ne.lt_top, hδ_ne.lt_top⟩).le)⟩
      · rw [μ.map_sup_disjoint hdisj_mk]
        change a + b ≤ μ m.1 + μ k' + ε₀
        rw [← h2δ]
        calc a + b ≤ (μ m.1 + δ) + μ k' := add_le_add hm_ge hb_le_k'
          _ = μ m.1 + μ k' + δ := by ac_rfl
          _ ≤ μ m.1 + μ k' + (δ + δ) := add_le_add le_rfl le_self_add
      · rw [μ.map_sup_disjoint hdisj_mk]
        change μ m.1 + μ k' ≤ a + b + ε₀
        rw [← h2δ]
        calc μ m.1 + μ k' ≤ a + (b + δ) := add_le_add hm_le hk'_lt.le
          _ = a + b + δ := by ac_rfl
          _ ≤ a + b + (δ + δ) := add_le_add le_rfl le_self_add
    choose y hy_mem hy_ne hy_ge hy_le using happrox
    have htend : Filter.Tendsto y Filter.atTop (𝓝 (a + b)) := by
      have hreal : Filter.Tendsto (fun n ↦ (y n).toReal) Filter.atTop (𝓝 (a + b).toReal) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hne_inv : ((n : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
        have hcoe : (((n : ℝ≥0∞) + 1)⁻¹).toReal = (1 : ℝ) / (n + 1) := by
          rw [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top]
          simp [one_div]
        have h1 : (y n).toReal ≤ (a + b).toReal + (1 : ℝ) / (n + 1) := by
          have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop, hne_inv⟩) (hy_le n)
          rw [ENNReal.toReal_add htop hne_inv, hcoe] at this
          exact this
        have h2 : (a + b).toReal ≤ (y n).toReal + (1 : ℝ) / (n + 1) := by
          have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hy_ne n, hne_inv⟩) (hy_ge n)
          rw [ENNReal.toReal_add (hy_ne n) hne_inv, hcoe] at this
          exact this
        have hinv : (1 : ℝ) / (n + 1) ≤ (1 : ℝ) / (N + 1) := by gcongr
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      have hEq : (fun n ↦ ENNReal.ofReal (y n).toReal) = y := by
        ext n
        exact ENNReal.ofReal_toReal (hy_ne n)
      rw [Function.comp_def, hEq, ENNReal.ofReal_toReal htop] at hofReal
      exact hofReal
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hy_mem)

/-- Extension pairs for the Zorn argument in §4 (i). -/
private structure ExtPair {M : BooleanSubalgebra α} (μ : BooleanMeasure M) where
  sub : BooleanSubalgebra α
  meas : BooleanMeasure sub
  hle : M ≤ sub
  hext : IsExtension hle μ meas
  hclosure : closure (Set.range meas) = closure (Set.range μ)

private instance {M : BooleanSubalgebra α} (μ : BooleanMeasure M) :
    PartialOrder (ExtPair μ) where
  le p q := ∃ h : p.sub ≤ q.sub, IsExtension h p.meas q.meas
  le_refl _ := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans _ _ _ := by
    rintro ⟨h₁, he₁⟩ ⟨h₂, he₂⟩
    refine ⟨h₁.trans h₂, fun m ↦ ?_⟩
    exact (he₂ (BooleanSubalgebra.inclusion h₁ m)).trans (he₁ m)
  le_antisymm p q := by
    rintro ⟨h₁, he₁⟩ ⟨h₂, he₂⟩
    have hsub : p.sub = q.sub := le_antisymm h₁ h₂
    cases p with
    | mk sub₁ meas₁ hle₁ hext₁ hcl₁ =>
      cases q with
      | mk sub₂ meas₂ hle₂ hext₂ hcl₂ =>
        dsimp at hsub
        subst hsub
        congr
        exact BooleanMeasure.ext fun m ↦ (he₁ m).symm

/-- **§4 (i)** (`main.tex:155`): For each measure `μ` in a field `M` in `α`, there is an
extension `ν` to `α` (`⊤ : BooleanSubalgebra α`) such that the closures of the sets of all
values of `μ` and `ν` are equal. -/
theorem exists_extension_closure_range_eq {M : BooleanSubalgebra α} (μ : BooleanMeasure M) :
    ∃ ν : BooleanMeasure (⊤ : BooleanSubalgebra α),
      IsExtension (le_top : M ≤ ⊤) μ ν ∧
      closure (Set.range ν) = closure (Set.range μ) := by
  have hzorn : ∃ m : ExtPair μ, IsMax m := by
    refine zorn_le (α := ExtPair μ) fun c hc ↦ ?_
    rcases c.eq_empty_or_nonempty with rfl | hc_ne
    · refine ⟨⟨M, μ, le_rfl, fun _ ↦ rfl, rfl⟩, fun a ha ↦ False.elim ha⟩
    · let S : BooleanSubalgebra α :=
        { carrier := ⋃ p ∈ c, (p.sub : Set α)
          supClosed' := fun x hx y hy ↦ by
            rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
            rcases Set.mem_iUnion₂.mp hy with ⟨q, hq, hyq⟩
            rcases hc.total hp hq with ⟨hpq, _⟩ | ⟨hqp, _⟩
            · exact Set.mem_biUnion hq (q.sub.sup_mem (hpq hxp) hyq)
            · exact Set.mem_biUnion hp (p.sub.sup_mem hxp (hqp hyq))
          infClosed' := fun x hx y hy ↦ by
            rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
            rcases Set.mem_iUnion₂.mp hy with ⟨q, hq, hyq⟩
            rcases hc.total hp hq with ⟨hpq, _⟩ | ⟨hqp, _⟩
            · exact Set.mem_biUnion hq (q.sub.inf_mem (hpq hxp) hyq)
            · exact Set.mem_biUnion hp (p.sub.inf_mem hxp (hqp hyq))
          compl_mem' := by
            rintro x hx
            rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
            exact Set.mem_biUnion hp (p.sub.compl_mem hxp)
          bot_mem' := by
            rcases hc_ne with ⟨p, hp⟩
            exact Set.mem_biUnion hp p.sub.bot_mem }
      have hM_le_S : M ≤ S := by
        intro x hx
        rcases hc_ne with ⟨p, hp⟩
        exact Set.mem_biUnion hp (p.hle hx)
      have hwell : ∀ (p q : ExtPair μ), p ∈ c → q ∈ c → ∀ (x : α) (hx₁ : x ∈ p.sub)
          (hx₂ : x ∈ q.sub), p.meas ⟨x, hx₁⟩ = q.meas ⟨x, hx₂⟩ := by
        intro p q hp hq x hx₁ hx₂
        rcases hc.total hp hq with ⟨hpq, he⟩ | ⟨hqp, he⟩
        · exact (he ⟨x, hx₁⟩).symm
        · exact he ⟨x, hx₂⟩
      let ν_toFun (x : S) : ℝ≥0∞ :=
        let p := (Set.mem_iUnion₂.mp x.2).choose
        let hx : (x : α) ∈ p.sub := (Set.mem_iUnion₂.mp x.2).choose_spec.2
        p.meas ⟨x, hx⟩
      have hν_eq : ∀ p ∈ c, ∀ (x : α) (hx : x ∈ p.sub) (hxS : x ∈ S),
          ν_toFun ⟨x, hxS⟩ = p.meas ⟨x, hx⟩ := by
        intro p hp x hx hxS
        dsimp [ν_toFun]
        exact hwell _ p (Set.mem_iUnion₂.mp hxS).choose_spec.1 hp x
          (Set.mem_iUnion₂.mp hxS).choose_spec.2 hx
      let ν : BooleanMeasure S :=
        { toFun := ν_toFun
          map_bot' := by
            rcases hc_ne with ⟨p, hp⟩
            change ν_toFun ⟨⊥, S.bot_mem⟩ = 0
            rw [hν_eq p hp ⊥ p.sub.bot_mem S.bot_mem]
            exact p.meas.map_bot
          map_sup_disjoint' := by
            intro a b hab
            rcases Set.mem_iUnion₂.mp a.2 with ⟨p, hp, hap⟩
            rcases Set.mem_iUnion₂.mp b.2 with ⟨q, hq, hbq⟩
            rcases hc.total hp hq with ⟨hpq, _⟩ | ⟨hqp, _⟩
            · have haq : (a : α) ∈ q.sub := hpq hap
              rw [hν_eq q hq (a : α) haq a.2, hν_eq q hq (b : α) hbq b.2,
                hν_eq q hq ((a ⊔ b : S) : α) (q.sub.sup_mem haq hbq) (a ⊔ b).2]
              change q.meas (⟨(a : α), haq⟩ ⊔ ⟨(b : α), hbq⟩) =
                q.meas ⟨(a : α), haq⟩ + q.meas ⟨(b : α), hbq⟩
              refine q.meas.map_sup_disjoint ?_
              have hbot : (a : α) ⊓ (b : α) = ⊥ := congrArg Subtype.val hab.eq_bot
              exact disjoint_iff.mpr (Subtype.ext hbot)
            · have hbp : (b : α) ∈ p.sub := hqp hbq
              rw [hν_eq p hp (a : α) hap a.2, hν_eq p hp (b : α) hbp b.2,
                hν_eq p hp ((a ⊔ b : S) : α) (p.sub.sup_mem hap hbp) (a ⊔ b).2]
              change p.meas (⟨(a : α), hap⟩ ⊔ ⟨(b : α), hbp⟩) =
                p.meas ⟨(a : α), hap⟩ + p.meas ⟨(b : α), hbp⟩
              refine p.meas.map_sup_disjoint ?_
              have hbot : (a : α) ⊓ (b : α) = ⊥ := congrArg Subtype.val hab.eq_bot
              exact disjoint_iff.mpr (Subtype.ext hbot) }
      have hext_S : IsExtension hM_le_S μ ν := by
        intro m
        rcases hc_ne with ⟨p, hp⟩
        change ν_toFun ⟨(m : α), hM_le_S m.2⟩ = μ m
        rw [hν_eq p hp (m : α) (p.hle m.2) (hM_le_S m.2)]
        exact p.hext m
      have hcl_S : closure (Set.range ν) = closure (Set.range μ) := by
        apply le_antisymm
        · refine closure_minimal ?_ isClosed_closure
          rintro _ ⟨x, rfl⟩
          rcases Set.mem_iUnion₂.mp x.2 with ⟨p, hp, hxp⟩
          change ν_toFun x ∈ closure (Set.range μ)
          rw [hν_eq p hp (x : α) hxp x.2, ← p.hclosure]
          exact subset_closure ⟨⟨x, hxp⟩, rfl⟩
        · refine closure_mono ?_
          rintro _ ⟨m, rfl⟩
          exact ⟨BooleanSubalgebra.inclusion hM_le_S m, hext_S m⟩
      refine ⟨⟨S, ν, hM_le_S, hext_S, hcl_S⟩, fun p hp ↦ ?_⟩
      refine ⟨fun x hx ↦ Set.mem_biUnion hp hx, fun m ↦ ?_⟩
      exact hν_eq p hp (m : α) m.2 (Set.mem_biUnion hp m.2)
  rcases hzorn with ⟨m, hm_max⟩
  have hm_top : m.sub = ⊤ := by
    by_contra hne
    have hnot : ∃ Z : α, Z ∉ m.sub := by
      by_contra hall
      push Not at hall
      exact hne (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall x⟩)
    rcases hnot with ⟨Z, hZ⟩
    let ν' := lowerCanonicalExtension m.meas Z
    have h1 := (theorem1 m.meas Z).1
    have hcl' : closure (Set.range ν') = closure (Set.range μ) := by
      apply le_antisymm
      · refine closure_minimal ?_ isClosed_closure
        exact (range_lowerCanonicalExtension_subset_closure m.meas Z).trans m.hclosure.le
      · rw [← m.hclosure]
        refine closure_mono ?_
        rintro _ ⟨k, rfl⟩
        exact ⟨BooleanSubalgebra.inclusion (m.sub.le_adjoin Z) k, h1 k⟩
    let m' : ExtPair μ :=
      ⟨m.sub.adjoin Z, ν', m.hle.trans (m.sub.le_adjoin Z), fun k ↦ by
        change ν' (BooleanSubalgebra.inclusion (m.sub.le_adjoin Z)
          (BooleanSubalgebra.inclusion m.hle k)) = μ k
        exact (h1 _).trans (m.hext k), hcl'⟩
    have hm_le : m ≤ m' := ⟨m.sub.le_adjoin Z, h1⟩
    have hm_eq : m = m' := hm_max.eq_of_le hm_le
    have hZ_in : Z ∈ m.sub := by
      have : Z ∈ m'.sub := m.sub.mem_adjoin_self Z
      rwa [← hm_eq] at this
    exact hZ hZ_in
  refine ⟨BooleanMeasure.castSubalgebra hm_top m.meas, fun k ↦ ?_, ?_⟩
  · change m.meas ⟨(k : α), hm_top ▸ trivial⟩ = μ k
    have hsub : (⟨(k : α), hm_top ▸ trivial⟩ : m.sub) = BooleanSubalgebra.inclusion m.hle k := rfl
    rw [hsub]
    exact m.hext k
  · rw [← m.hclosure]
    congr 1
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx_sub : (x : α) ∈ m.sub := by rw [hm_top]; exact x.2
      exact ⟨⟨x.1, hx_sub⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      have hx_top : (x : α) ∈ (⊤ : BooleanSubalgebra α) := trivial
      refine ⟨⟨x.1, hx_top⟩, ?_⟩
      change m.meas ⟨x.1, _⟩ = m.meas x
      rfl

/-- **§4 (ii)** (`main.tex:159`): For each two-valued finite measure `μ` in a field `M` in `α`,
there is a two-valued finite extension `ν` to `α`. -/
theorem exists_twoValued_finite_extension {M : BooleanSubalgebra α} (μ : BooleanMeasure M)
    (htwo : IsTwoValued μ) (hfin : IsFinite μ) :
    ∃ ν : BooleanMeasure (⊤ : BooleanSubalgebra α),
      IsExtension (le_top : M ≤ ⊤) μ ν ∧ IsTwoValued ν ∧ IsFinite ν := by
  rcases htwo with ⟨c₁, c₂, hcne, hrange⟩
  rcases exists_extension_closure_range_eq μ with ⟨ν, hext, hcl⟩
  have hclosed : IsClosed (Set.range μ) := by
    rw [hrange]
    exact (Set.toFinite {c₁, c₂}).isClosed
  have hrange_ν : Set.range ν = {c₁, c₂} := by
    apply subset_antisymm
    · intro y hy
      have : y ∈ closure (Set.range ν) := subset_closure hy
      rwa [hcl, hclosed.closure_eq, hrange] at this
    · rw [← hrange]
      rintro _ ⟨m, rfl⟩
      exact ⟨BooleanSubalgebra.inclusion le_top m, hext m⟩
  refine ⟨ν, hext, ⟨c₁, c₂, hcne, hrange_ν⟩, fun x ↦ ?_⟩
  have hx : ν x ∈ Set.range μ := by
    have : ν x ∈ ({c₁, c₂} : Set ℝ≥0∞) := by
      rw [← hrange_ν]
      exact ⟨x, rfl⟩
    rwa [← hrange] at this
  rcases hx with ⟨m, hm⟩
  exact hm ▸ hfin m

/-- **§4 (iii)** (`main.tex:163`): For each proper ideal `I` in `α`, there is a prime ideal `P`
in `α` which includes `I` (`I ≤ P`). Deduced from §4 (ii) as in the paper. -/
theorem exists_prime_ideal_ge (I : Order.Ideal α) (hI : I.IsProper) :
    ∃ P : Order.Ideal α, P.IsPrime ∧ I ≤ P := by
  classical
  let M : BooleanSubalgebra α :=
    { carrier := {x : α | x ∈ I ∨ xᶜ ∈ I}
      supClosed' := fun x hx y hy ↦ by
        rcases hx with hx | hxc
        · rcases hy with hy | hyc
          · exact Or.inl (I.sup_mem hx hy)
          · exact Or.inr (I.lower (by simp) hyc)
        · exact Or.inr (I.lower (by simp) hxc)
      infClosed' := fun x hx y hy ↦ by
        rcases hx with hx | hxc
        · exact Or.inl (I.lower inf_le_left hx)
        · rcases hy with hy | hyc
          · exact Or.inl (I.lower inf_le_right hy)
          · exact Or.inr (by simpa [compl_inf] using I.sup_mem hxc hyc)
      compl_mem' := fun {x} hx ↦ hx.elim (fun h ↦ Or.inr (by simpa using h)) Or.inl
      bot_mem' := Or.inl I.bot_mem }
  have htop_not : (⊤ : α) ∉ I :=
    fun h ↦ hI.ne_univ (Set.eq_univ_iff_forall.mpr fun _ ↦ I.lower le_top h)
  let f : M → ℝ≥0∞ := fun x ↦ if (x : α) ∈ I then 0 else 1
  let μ : BooleanMeasure M :=
    { toFun := f
      map_bot' := by simp [f, I.bot_mem]
      map_sup_disjoint' := fun a b hab ↦ by
        have hab' : Disjoint (a : α) (b : α) :=
          disjoint_iff.mpr (congrArg Subtype.val hab.eq_bot)
        by_cases ha : (a : α) ∈ I <;> by_cases hb : (b : α) ∈ I
        · simp [f, ha, hb, I.sup_mem ha hb]
        · have hnot : (a : α) ⊔ (b : α) ∉ I := fun h ↦ hb (I.lower le_sup_right h)
          simp [f, ha, hb, hnot]
        · have hnot : (a : α) ⊔ (b : α) ∉ I := fun h ↦ ha (I.lower le_sup_left h)
          simp [f, ha, hb, hnot]
        · exfalso
          have hbc : (b : α)ᶜ ∈ I := b.2.resolve_left hb
          have ha_le : (a : α) ≤ (b : α)ᶜ := hab'.le_compl_right
          exact ha (I.lower ha_le hbc) }
  have hμ_app : ∀ x : M, μ x = f x := fun _ ↦ rfl
  have htwo : IsTwoValued μ := by
    refine ⟨0, 1, zero_ne_one, ?_⟩
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [hμ_app]
      by_cases hx : (x : α) ∈ I <;> simp [f, hx]
    · rintro (rfl | rfl)
      · exact ⟨⊥, by simp [hμ_app, f]⟩
      · exact ⟨⊤, by simp [hμ_app, f, htop_not]⟩
  have hfin : IsFinite μ := by
    intro m
    rw [hμ_app]
    by_cases hm : (m : α) ∈ I <;> simp [f, hm]
  rcases exists_twoValued_finite_extension μ htwo hfin with ⟨ν, hext, htwo_ν, _⟩
  have hν_top : ν ⊤ = 1 := by
    have h := hext ⊤
    rw [hμ_app] at h
    simpa [f, htop_not] using h
  have hν_val : ∀ x : (⊤ : BooleanSubalgebra α), ν x = 0 ∨ ν x = 1 := by
    rcases htwo_ν with ⟨c₁, c₂, _, hrange⟩
    have h0 : (0 : ℝ≥0∞) ∈ ({c₁, c₂} : Set ℝ≥0∞) := hrange ▸ ⟨⊥, ν.map_bot⟩
    have h1 : (1 : ℝ≥0∞) ∈ ({c₁, c₂} : Set ℝ≥0∞) := hν_top ▸ hrange ▸ ⟨⊤, rfl⟩
    intro x
    have hx : ν x ∈ ({c₁, c₂} : Set ℝ≥0∞) := hrange ▸ ⟨x, rfl⟩
    rcases h0 with rfl | rfl
    · rcases h1 with h1' | rfl
      · exfalso; exact zero_ne_one h1'.symm
      · exact hx
    · rcases h1 with rfl | h1'
      · exact hx.elim Or.inr Or.inl
      · exfalso; exact zero_ne_one (Eq.symm h1')
  let P : Order.Ideal α :=
    { carrier := {x : α | ν ⟨x, trivial⟩ = 0}
      lower' := fun {x y} hxy hy ↦
        le_antisymm ((ν.mono (Subtype.coe_le_coe.mp hxy)).trans hy.le) bot_le
      nonempty' := ⟨⊥, ν.map_bot⟩
      directed' := fun x hx y hy ↦ ⟨x ⊔ y, by
        change ν (⟨x, trivial⟩ ⊔ ⟨y, trivial⟩) = 0
        have hle : ν (⟨x, trivial⟩ ⊔ ⟨y, trivial⟩) ≤ ν ⟨x, trivial⟩ + ν ⟨y, trivial⟩ := by
          have : (⟨x, trivial⟩ ⊔ ⟨y, trivial⟩ : (⊤ : BooleanSubalgebra α)) =
              ⟨x, trivial⟩ ⊔ (⟨y, trivial⟩ \ ⟨x, trivial⟩) := by
            apply Subtype.ext
            simp
          rw [this, ν.map_sup_disjoint disjoint_sdiff_self_right]
          exact add_le_add le_rfl (ν.mono sdiff_le)
        rw [hx, hy, add_zero] at hle
        exact le_antisymm hle bot_le, le_sup_left, le_sup_right⟩ }
  have hP_proper : P.IsProper := by
    rw [Order.Ideal.isProper_iff]
    intro huniv
    have h0 : (⊤ : α) ∈ P := by
      rw [← SetLike.mem_coe, huniv]
      trivial
    exact one_ne_zero (hν_top.symm.trans h0)
  have hP_prime : P.IsPrime := by
    have : P.IsProper := hP_proper
    rw [Order.Ideal.isPrime_iff_mem_or_compl_mem]
    intro x
    have hsum : ν ⟨x, trivial⟩ + ν ⟨xᶜ, trivial⟩ = 1 := by
      rw [← hν_top]
      exact ν.map_compl_add ⟨x, trivial⟩
    rcases hν_val ⟨x, trivial⟩ with hx0 | hx1
    · exact Or.inl hx0
    · right
      change ν ⟨xᶜ, trivial⟩ = 0
      rw [hx1] at hsum
      exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa using hsum)
  refine ⟨P, hP_prime, fun x hx ↦ ?_⟩
  change ν ⟨x, trivial⟩ = 0
  have hxM : x ∈ M := Or.inl hx
  have h := hext ⟨x, hxM⟩
  rw [hμ_app] at h
  simpa [f, hx] using h

/-- Equivalence of `(3)` and `(4)` in **§4 Theorem 2** (`main.tex:169-175`) under `μ_e(Z) < +∞`. -/
theorem theorem2_convex_equiv {M : BooleanSubalgebra α} (μ : BooleanMeasure M) (Z : α)
    (hfin : outerMeasure μ Z < ⊤) (ξ : ℝ≥0∞) :
    (innerMeasure μ Z ≤ ξ ∧ ξ ≤ outerMeasure μ Z) ↔
      ∃ ϑ : ℝ≥0∞, ϑ ≤ 1 ∧ ξ = (1 - ϑ) * innerMeasure μ Z + ϑ * outerMeasure μ Z := by
  set a := innerMeasure μ Z
  set b := outerMeasure μ Z
  have hab : a ≤ b := innerMeasure_le_outerMeasure μ Z
  have hb_ne : b ≠ ⊤ := hfin.ne
  have ha_ne : a ≠ ⊤ := ne_top_of_le_ne_top hb_ne hab
  constructor
  · rintro ⟨haξ, hξb⟩
    have hξ_ne : ξ ≠ ⊤ := ne_top_of_le_ne_top hb_ne hξb
    by_cases hEq : a = b
    · refine ⟨0, zero_le_one, ?_⟩
      simp [le_antisymm (hEq ▸ hξb) haξ, hEq]
    · have hlt : a < b := lt_of_le_of_ne hab hEq
      let ϑ : ℝ≥0∞ := (ξ - a) / (b - a)
      have hϑ_le : ϑ ≤ 1 := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl (tsub_pos_of_lt hlt).ne')
          (Or.inl (ENNReal.sub_ne_top hb_ne))]
        simpa using tsub_le_tsub_right hξb a
      refine ⟨ϑ, hϑ_le, ?_⟩
      have h1 : (1 - ϑ).toReal = 1 - ϑ.toReal :=
        ENNReal.toReal_sub_of_le hϑ_le ENNReal.one_ne_top
      have hϑ_ne : ϑ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hϑ_le
      have hϑ_real : ϑ.toReal = (ξ.toReal - a.toReal) / (b.toReal - a.toReal) := by
        dsimp [ϑ]
        rw [ENNReal.toReal_div, ENNReal.toReal_sub_of_le haξ hξ_ne,
          ENNReal.toReal_sub_of_le hab hb_ne]
      have hba_pos : 0 < b.toReal - a.toReal := by
        have := ENNReal.toReal_strict_mono hb_ne hlt
        linarith
      have hrhs_ne : (1 - ϑ) * a + ϑ * b ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) ha_ne,
          ENNReal.mul_ne_top hϑ_ne hb_ne⟩
      apply (ENNReal.toReal_eq_toReal_iff' hξ_ne hrhs_ne).mp
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) ha_ne)
        (ENNReal.mul_ne_top hϑ_ne hb_ne), ENNReal.toReal_mul, ENNReal.toReal_mul, h1, hϑ_real]
      field_simp [hba_pos.ne']
      ring
  · rintro ⟨ϑ, hϑ, rfl⟩
    have hsum : (1 - ϑ) + ϑ = 1 := tsub_add_cancel_of_le hϑ
    constructor
    · calc a = (1 - ϑ + ϑ) * a := by rw [hsum, one_mul]
        _ = (1 - ϑ) * a + ϑ * a := add_mul _ _ _
        _ ≤ (1 - ϑ) * a + ϑ * b := by gcongr
    · calc (1 - ϑ) * a + ϑ * b ≤ (1 - ϑ) * b + ϑ * b := by gcongr
        _ = (1 - ϑ + ϑ) * b := (add_mul _ _ _).symm
        _ = b := by rw [hsum, one_mul]

/-- Canonical convex combination measure `(1 - ϑ) • μ̲ + ϑ • μ̄` on `[M, Z]` (`main.tex:178`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def canonicalMixture {M : BooleanSubalgebra α} (μ : BooleanMeasure M)
    (Z : α) (ϑ : ℝ≥0∞) : BooleanMeasure (M.adjoin Z) :=
  (1 - ϑ) • lowerCanonicalExtension μ Z + ϑ • upperCanonicalExtension μ Z

@[simp]
theorem canonicalMixture_apply {M : BooleanSubalgebra α} (μ : BooleanMeasure M) (Z : α)
    (ϑ : ℝ≥0∞) (E : M.adjoin Z) :
    canonicalMixture μ Z ϑ E =
      (1 - ϑ) * lowerCanonicalExtension μ Z E + ϑ * upperCanonicalExtension μ Z E := rfl

/-- **§4 Theorem 2** (`main.tex:168-184`): Under `μ_e(Z) < +∞`, for any `ξ` satisfying
`μ_i(Z) ≤ ξ ≤ μ_e(Z)` (equivalently `ξ = (1 - ϑ) μ_i(Z) + ϑ μ_e(Z)` with `0 ≤ ϑ ≤ 1`),
`m = (1 - ϑ) μ̲ + ϑ μ̄` is a canonical extension of `μ` to `[M, Z]` with `m(Z) = ξ`. -/
theorem theorem2 {M : BooleanSubalgebra α} (μ : BooleanMeasure M) (Z : α)
    (hfin : outerMeasure μ Z < ⊤) {ξ : ℝ≥0∞}
    (hξ : innerMeasure μ Z ≤ ξ ∧ ξ ≤ outerMeasure μ Z) :
    ∃ ϑ : ℝ≥0∞, ϑ ≤ 1 ∧
      IsExtension (M.le_adjoin Z) μ (canonicalMixture μ Z ϑ) ∧
      canonicalMixture μ Z ϑ ⟨Z, M.mem_adjoin_self Z⟩ = ξ := by
  rcases (theorem2_convex_equiv μ Z hfin ξ).mp hξ with ⟨ϑ, hϑ, hξ_eq⟩
  refine ⟨ϑ, hϑ, fun m ↦ ?_, ?_⟩
  · have h1 := (theorem1 μ Z).1 m
    have h2 := (theorem1 μ Z).2.1 m
    rw [canonicalMixture_apply, h1, h2, ← add_mul, tsub_add_cancel_of_le hϑ, one_mul]
  · have h1 := (theorem1 μ Z).2.2.1
    have h2 := (theorem1 μ Z).2.2.2
    rw [canonicalMixture_apply, h1, h2, ← hξ_eq]

end CanonicalExtensions

/-! ### §5. Case of Infinite Measure -/

section InfiniteCase

variable {α : Type*} [BooleanAlgebra α]

/-- **§5 Theorem 3** (`main.tex:190-233`): Let `μ` be a measure in `M` and `Z ∈ α` with
`μ_e(Z) = +∞`. Then for every `ξ ≥ μ_i(Z)` there exists an extension `ν` of `μ` to `[M, Z]`
such that `ν(Z) = ξ`. -/
theorem theorem3 {M : BooleanSubalgebra α} (μ : BooleanMeasure M) (Z : α)
    (hinf : outerMeasure μ Z = ⊤) {ξ : ℝ≥0∞} (hξ : innerMeasure μ Z ≤ ξ) :
    ∃ ν : BooleanMeasure (M.adjoin Z),
      IsExtension (M.le_adjoin Z) μ ν ∧ ν ⟨Z, M.mem_adjoin_self Z⟩ = ξ := by
  classical
  by_cases hξtop : ξ = ⊤
  · refine ⟨upperCanonicalExtension μ Z, (theorem1 μ Z).2.1, ?_⟩
    rw [(theorem1 μ Z).2.2.2, hinf, hξtop]
  · let I : Order.Ideal M :=
      { carrier := {k : M | ∃ m n : M, k = m ⊔ n ∧ μ m ≠ ⊤ ∧ (n : α) ⊓ Z = ⊥}
        lower' := fun {k₁ k₂} (hk : k₂ ≤ k₁) ⟨m, n, hk₁, hm_fin, hnZ⟩ ↦ by
          refine ⟨k₂ ⊓ m, k₂ ⊓ n, ?_, ?_, ?_⟩
          · rw [← inf_sup_left, ← hk₁, inf_eq_left.mpr hk]
          · exact ne_top_of_le_ne_top hm_fin (μ.mono inf_le_right)
          · calc ((k₂ ⊓ n : M) : α) ⊓ Z = (k₂ : α) ⊓ ((n : α) ⊓ Z) := inf_assoc _ _ _
              _ = ⊥ := by rw [hnZ, inf_bot_eq]
        nonempty' := ⟨⊥, ⊥, ⊥, by simp, by simp, by simp⟩
        directed' := fun k₁ ⟨m₁, n₁, hk₁, hm₁, hn₁⟩ k₂ ⟨m₂, n₂, hk₂, hm₂, hn₂⟩ ↦ by
          refine ⟨k₁ ⊔ k₂, ⟨m₁ ⊔ m₂, n₁ ⊔ n₂, ?_, ?_, ?_⟩, le_sup_left, le_sup_right⟩
          · rw [hk₁, hk₂]; ac_rfl
          · have hle : μ (m₁ ⊔ m₂) ≤ μ m₁ + μ m₂ := by
              have : m₁ ⊔ m₂ = m₁ ⊔ (m₂ \ m₁) := (sup_sdiff_self_right m₁ m₂).symm
              rw [this, μ.map_sup_disjoint disjoint_sdiff_self_right]
              exact add_le_add le_rfl (μ.mono sdiff_le)
            exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hm₁, hm₂⟩) hle
          · change ((n₁ : α) ⊔ (n₂ : α)) ⊓ Z = ⊥
            rw [inf_sup_right, hn₁, hn₂, bot_sup_eq] }
    have hI_proper : I.IsProper := by
      rw [Order.Ideal.isProper_iff]
      intro huniv
      have htop : (⊤ : M) ∈ I := by
        rw [← SetLike.mem_coe, huniv]
        trivial
      rcases htop with ⟨m, n, htop_eq, hm_fin, hnZ⟩
      have hZ_le : Z ≤ (m : α) := by
        calc Z = (⊤ : α) ⊓ Z := (top_inf_eq Z).symm
          _ = (((m ⊔ n : M) : α)) ⊓ Z := by rw [← htop_eq]; rfl
          _ = ((m : α) ⊔ (n : α)) ⊓ Z := rfl
          _ = ((m : α) ⊓ Z) ⊔ ((n : α) ⊓ Z) := inf_sup_right _ _ _
          _ = (m : α) ⊓ Z := by rw [hnZ, sup_bot_eq]
          _ ≤ (m : α) := inf_le_left
      have hle := outerMeasure_le_apply μ hZ_le
      rw [hinf, top_le_iff] at hle
      exact hm_fin hle
    rcases exists_prime_ideal_ge I hI_proper with ⟨P, hP_prime, hIP⟩
    have : P.IsProper := hP_prime.toIsProper
    let f : M → ℝ≥0∞ := fun k ↦ if k ∈ P then 0 else 1
    let m₀ : BooleanMeasure M :=
      { toFun := f
        map_bot' := by simp [f, P.bot_mem]
        map_sup_disjoint' := fun a b hab ↦ by
          by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
          · simp [f, ha, hb, P.sup_mem ha hb]
          · have hnot : a ⊔ b ∉ P := fun h ↦ hb (P.lower le_sup_right h)
            simp [f, ha, hb, hnot]
          · have hnot : a ⊔ b ∉ P := fun h ↦ ha (P.lower le_sup_left h)
            simp [f, ha, hb, hnot]
          · exfalso
            have hbc : bᶜ ∈ P :=
              (Order.Ideal.isPrime_iff_mem_or_compl_mem.mp hP_prime).resolve_left hb
            exact ha (P.lower hab.le_compl_right hbc) }
    have hm₀_app : ∀ k : M, m₀ k = f k := fun _ ↦ rfl
    have hm₀_fin : ∀ k : M, μ k ≠ ⊤ → m₀ k = 0 := by
      intro k hk
      have hkI : k ∈ I := ⟨k, ⊥, (sup_bot_eq k).symm, hk, by simp⟩
      simp [hm₀_app, f, hIP hkI]
    have hm₀_disj : ∀ k : M, (k : α) ⊓ Z = ⊥ → m₀ k = 0 := by
      intro k hk
      have hkI : k ∈ I := ⟨⊥, k, (bot_sup_eq k).symm, by simp, hk⟩
      simp [hm₀_app, f, hIP hkI]
    have hm₀_top : m₀ ⊤ = 1 := by
      have htop : (⊤ : M) ∉ P := fun h ↦
        hP_prime.toIsProper.ne_univ (Set.eq_univ_iff_forall.mpr fun _ ↦ P.lower le_top h)
      simp [hm₀_app, f, htop]
    have hm₀_outer : outerMeasure m₀ Z = 1 := by
      apply le_antisymm
      · exact (outerMeasure_le_apply m₀ (le_top : Z ≤ ((⊤ : M) : α))).trans_eq hm₀_top
      · refine le_iInf fun k ↦ ?_
        have hdisj : ((k.1ᶜ : M) : α) ⊓ Z = ⊥ := by
          change (k.1 : α)ᶜ ⊓ Z = ⊥
          rw [inf_comm, ← disjoint_iff]
          exact disjoint_compl_right.mono_left k.2
        have hkc : m₀ k.1ᶜ = 0 := hm₀_disj k.1ᶜ hdisj
        have hsum := m₀.map_compl_add k.1
        rw [hkc, add_zero, hm₀_top] at hsum
        exact hsum.ge
    let η : ℝ≥0∞ := ξ - innerMeasure μ Z
    let ν : BooleanMeasure (M.adjoin Z) :=
      lowerCanonicalExtension μ Z + η • upperCanonicalExtension m₀ Z
    refine ⟨ν, fun k ↦ ?_, ?_⟩
    · have h1 := (theorem1 μ Z).1 k
      have h2 := (theorem1 m₀ Z).2.1 k
      change lowerCanonicalExtension μ Z (BooleanSubalgebra.inclusion (M.le_adjoin Z) k) +
        η * upperCanonicalExtension m₀ Z (BooleanSubalgebra.inclusion (M.le_adjoin Z) k) = μ k
      rw [h1, h2]
      by_cases hk : μ k = ⊤
      · simp [hk]
      · rw [hm₀_fin k hk, mul_zero, add_zero]
    · change lowerCanonicalExtension μ Z ⟨Z, M.mem_adjoin_self Z⟩ +
        η * upperCanonicalExtension m₀ Z ⟨Z, M.mem_adjoin_self Z⟩ = ξ
      rw [(theorem1 μ Z).2.2.1, (theorem1 m₀ Z).2.2.2, hm₀_outer, mul_one]
      exact add_tsub_cancel_of_le hξ

end InfiniteCase

end Papers.los_marczewski_extensions_measure_1949
