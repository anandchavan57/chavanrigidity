/-
Formalization of A. Chavan, "Rigidity of Kobayashi isometries of a class of 2-dimensional
Lempert manifolds", Arch. Math. 127 (2026), 71–81.  Lemma 6.
-/
import ChavanRigidity.Lemma5
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Bounded

/-!
# Lemma 6: three complex lines force (anti)complex linearity

**Lemma 6.** Let `D₁, D₂ ⊂ ℂ²` be bounded balanced domains with Minkowski functionals
`μ₁, μ₂`, and let `T : ℂ² → ℂ²` be `ℝ`-linear with `μ₁(X) = μ₂(T X)` for all `X` and
`T(L₁,₁ ∪ L₁,₂ ∪ L₁,₃) = L₂,₁ ∪ L₂,₂ ∪ L₂,₃`, where the `Lᵢ,ⱼ` are three different complex
lines for each `i`. Then `T` is `ℂ`-linear or anti-`ℂ`-linear.

We first prove a more general, coordinate-free statement (`lemma6_abstract`):
* the space only needs to be a complex vector space of dimension 2;
* `μ₁, μ₂` only need to be complex homogeneous (`μ(c x) = |c| μ(x)`) with `μ₁ > 0` off `0`;
* it suffices that `T` maps each of three distinct complex lines into a finite union of complex
  lines (no condition on the target lines).

The proof follows the paper:
1. a real subspace inside a finite union of subspaces lies in one of them, so `T` maps each
   line `L₁,ⱼ` into a complex line;
2. by Lemma 5 and homogeneity of `μ`, `T` is `ℂ`-linear or anti-`ℂ`-linear on each line;
3. if the types on `L₁,₁` and `L₁,₂` differ, the third line gives a contradiction.
   (The paper does this in coordinates; there `b₂` should read `b₁` in the last display.)
-/

open Complex ComplexConjugate Module

namespace ChavanRigidity

section Union

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- A real subspace contained in a finite union of real subspaces is contained in one of them. -/
theorem exists_le_of_subset_iUnion_submodule {ι : Type*} [Finite ι] (P : Submodule ℝ W)
    (Q : ι → Submodule ℝ W) (h : (P : Set W) ⊆ ⋃ i, (Q i : Set W)) : ∃ i, P ≤ Q i := by
  by_contra hcon
  push Not at hcon
  have hne : ∀ i, (Q i).comap P.subtype ≠ ⊤ := by
    intro i htop
    apply hcon i
    intro x hx
    have hmem : (⟨x, hx⟩ : P) ∈ (Q i).comap P.subtype := by
      rw [htop]; exact Submodule.mem_top
    simpa using hmem
  obtain ⟨x, hx⟩ :=
    Submodule.exists_forall_notMem_of_forall_ne_top (fun i => (Q i).comap P.subtype) hne
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h x.2)
  exact hx i (by simpa using hi)

end Union

section Lines

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Two different complex lines meet only at `0`. -/
theorem inf_eq_bot_of_ne {L L' : Submodule ℂ V} (hL : finrank ℂ L = 1) (hL' : finrank ℂ L' = 1)
    (hne : L ≠ L') : L ⊓ L' = ⊥ := by
  by_contra h
  have hpos : 0 < finrank ℂ ↥(L ⊓ L') := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    exact h
  have h1 : L ⊓ L' = L := Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [hL]; exact hpos)
  have h2 : L ⊓ L' = L' := Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [hL']; exact hpos)
  exact hne (h1.symm.trans h2)

/-- Two different complex lines span a complex plane. -/
theorem sup_eq_top_of_ne (hV : finrank ℂ V = 2) {L L' : Submodule ℂ V}
    (hL : finrank ℂ L = 1) (hL' : finrank ℂ L' = 1) (hne : L ≠ L') : L ⊔ L' = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq L L'
  rw [inf_eq_bot_of_ne hL hL' hne, finrank_bot, hL, hL'] at h
  rw [hV]
  omega

omit [FiniteDimensional ℂ V] in
theorem ne_bot_of_finrank_eq_one {L : Submodule ℂ V} (hL : finrank ℂ L = 1) : L ≠ ⊥ := by
  intro h
  rw [h, finrank_bot] at hL
  exact zero_ne_one hL

end Lines

section Main

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Complex homogeneity `μ(c x) = |c| μ(x)` (e.g. Minkowski functionals of balanced domains,
or the Kobayashi metric at a point). -/
def IsCHomogeneous (μ : V → ℝ) : Prop := ∀ (c : ℂ) (x : V), μ (c • x) = ‖c‖ * μ x

theorem IsCHomogeneous.map_zero {μ : V → ℝ} (hμ : IsCHomogeneous μ) : μ 0 = 0 := by
  simpa using hμ 0 0

variable [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- **Step 2 of Lemma 6** (uses Lemma 5): if a `μ`-preserving `ℝ`-linear map sends the complex
line `ℂ x₁` into the complex line `ℂ T(x₁)`, then it is `ℂ`-linear or anti-`ℂ`-linear on
`ℂ x₁`. -/
theorem isCOrAntiCLinearOn_range_smul {μ₁ : V → ℝ} {μ₂ : W → ℝ} (hμ₁ : IsCHomogeneous μ₁)
    (hμ₂ : IsCHomogeneous μ₂) {T : V →ₗ[ℝ] W} (hT : ∀ x, μ₂ (T x) = μ₁ x) {x₁ : V}
    (hx₁ : 0 < μ₁ x₁) (hline : ∀ c : ℂ, ∃ d : ℂ, T (c • x₁) = d • T x₁) :
    IsCOrAntiCLinearOn T (Set.range fun c : ℂ => c • x₁) := by
  have hTx₁ : T x₁ ≠ 0 := by
    intro h
    have := hT x₁
    rw [h, hμ₂.map_zero] at this
    linarith
  choose d hd using hline
  have hd_unique : ∀ c e : ℂ, T (c • x₁) = e • T x₁ → d c = e := fun c e he =>
    smul_left_injective ℂ hTx₁ ((hd c).symm.trans he)
  -- `d` is `ℝ`-linear.
  let A : ℂ →ₗ[ℝ] ℂ :=
    { toFun := d
      map_add' := fun c c' => hd_unique _ _ (by rw [add_smul, map_add, hd, hd, add_smul])
      map_smul' := fun r c => by
        simp only [RingHom.id_apply]
        exact hd_unique _ _ (by
          rw [smul_assoc r c x₁, map_smul T r (c • x₁), hd, smul_assoc r (d c) (T x₁)]) }
  have hAd : ∀ c, A c = d c := fun c => rfl
  -- `|d(c)| = |c|`.
  have hA : ∀ c, ‖A c‖ = 1 * ‖c‖ := by
    intro c
    have h1 := hT (c • x₁)
    rw [hd c, hμ₂ (d c) (T x₁), hT x₁, hμ₁ c x₁] at h1
    rw [one_mul, hAd]
    exact mul_right_cancel₀ hx₁.ne' h1
  rcases eq_mul_or_eq_mul_conj_of_norm_eq one_pos hA with h | h
  · left
    rintro _ ⟨c, rfl⟩
    have e1 : d (I * c) = I * d c := by
      rw [← hAd, ← hAd, h (I * c), h c]; ring
    rw [smul_smul, hd, hd, smul_smul, e1]
  · right
    rintro _ ⟨c, rfl⟩
    have e1 : d (I * c) = -(I * d c) := by
      rw [← hAd, ← hAd, h (I * c), h c, map_mul, Complex.conj_I]; ring
    rw [smul_smul, hd, hd, smul_smul, e1, neg_smul]

omit [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ ℂ W] in
/-- **Step 3 of Lemma 6**, the mixed case: `T` cannot be `ℂ`-linear on `L₁` and
anti-`ℂ`-linear on `L₂` if it is `ℂ`-linear or anti-`ℂ`-linear on a third line `L₃`. -/
theorem false_of_mixed {T : V →ₗ[ℝ] W} (hT : Function.Injective T)
    {L₁ L₂ L₃ : Submodule ℂ V} (h13 : L₁ ⊓ L₃ = ⊥) (h23 : L₂ ⊓ L₃ = ⊥)
    (h1 : ∀ x ∈ L₁, T (I • x) = I • T x) (h2 : ∀ y ∈ L₂, T (I • y) = -(I • T y))
    (hT₃ : IsCOrAntiCLinearOn T L₃) {u x y : V} (hu : u ∈ L₃) (hu0 : u ≠ 0)
    (hx : x ∈ L₁) (hy : y ∈ L₂) (hxy : x + y = u) : False := by
  have hIu : T (I • u) = I • T x + -(I • T y) := by
    rw [← hxy, smul_add, map_add, h1 x hx, h2 y hy]
  have hTu : T u = T x + T y := by rw [← hxy, map_add]
  have two_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  rcases hT₃ with h3 | h3
  · -- then `T y = 0`, so `u = x ∈ L₁ ∩ L₃`.
    have e := h3 u hu
    rw [hIu, hTu, smul_add] at e
    have key : (2 : ℂ) • (I • T y) = 0 := by
      rw [two_smul]
      have e' := sub_eq_zero.mpr e
      rw [← neg_eq_zero, ← e']
      abel
    have hTy : T y = 0 := by
      rcases smul_eq_zero.mp key with h | h
      · exact absurd h two_ne
      · exact (smul_eq_zero.mp h).resolve_left I_ne_zero
    have hy0 : y = 0 := hT (by rw [hTy, map_zero])
    rw [hy0, add_zero] at hxy
    have : u ∈ L₁ ⊓ L₃ := ⟨hxy ▸ hx, hu⟩
    rw [h13] at this
    exact hu0 this
  · -- then `T x = 0`, so `u = y ∈ L₂ ∩ L₃`.
    have e := h3 u hu
    rw [hIu, hTu, smul_add] at e
    have key : (2 : ℂ) • (I • T x) = 0 := by
      rw [two_smul]
      have e' := sub_eq_zero.mpr e
      rw [← e']
      abel
    have hTx : T x = 0 := by
      rcases smul_eq_zero.mp key with h | h
      · exact absurd h two_ne
      · exact (smul_eq_zero.mp h).resolve_left I_ne_zero
    have hx0 : x = 0 := hT (by rw [hTx, map_zero])
    rw [hx0, zero_add] at hxy
    have : u ∈ L₂ ⊓ L₃ := ⟨hxy ▸ hy, hu⟩
    rw [h23] at this
    exact hu0 this

omit [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ ℂ W] in
/-- **Step 3 of Lemma 6**: an injective `ℝ`-linear map which is `ℂ`-linear or
anti-`ℂ`-linear on each of three complex subspaces `L₁, L₂, L₃` with `L₁ + L₂ = V`,
`L₃ ≠ 0`, `L₁ ∩ L₃ = L₂ ∩ L₃ = 0` is `ℂ`-linear or anti-`ℂ`-linear. -/
theorem isCLinear_or_isAntiCLinear_of_three_lines {T : V →ₗ[ℝ] W}
    (hT : Function.Injective T) {L₁ L₂ L₃ : Submodule ℂ V} (h12 : L₁ ⊔ L₂ = ⊤)
    (h13 : L₁ ⊓ L₃ = ⊥) (h23 : L₂ ⊓ L₃ = ⊥) (h3 : L₃ ≠ ⊥)
    (hT₁ : IsCOrAntiCLinearOn T L₁) (hT₂ : IsCOrAntiCLinearOn T L₂)
    (hT₃ : IsCOrAntiCLinearOn T L₃) : IsCLinear T ∨ IsAntiCLinear T := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  have hdec : ∀ z, ∃ x ∈ L₁, ∃ y ∈ L₂, x + y = z := fun z =>
    Submodule.mem_sup.mp (by rw [h12]; exact Submodule.mem_top)
  rcases hT₁ with h1 | h1 <;> rcases hT₂ with h2 | h2
  · left
    intro z
    obtain ⟨x, hx, y, hy, rfl⟩ := hdec z
    rw [smul_add, map_add, map_add, h1 x hx, h2 y hy, smul_add]
  · exfalso
    obtain ⟨x, hx, y, hy, hxy⟩ := hdec u
    exact false_of_mixed hT h13 h23 h1 h2 hT₃ hu hu0 hx hy hxy
  · exfalso
    obtain ⟨x, hx, y, hy, hxy⟩ := hdec u
    exact false_of_mixed hT h23 h13 h2 h1 hT₃ hu hu0 hy hx (by rw [add_comm]; exact hxy)
  · right
    intro z
    obtain ⟨x, hx, y, hy, rfl⟩ := hdec z
    rw [smul_add, map_add, map_add, h1 x hx, h2 y hy, smul_add, neg_add]

/-- **Lemma 6, general form.** Let `V` be a 2-dimensional complex vector space, `μ₁, μ₂`
complex homogeneous with `μ₁ > 0` off the origin, and `T` an `ℝ`-linear map with
`μ₂ ∘ T = μ₁`. If `T` maps three different complex lines `L 0, L 1, L 2` into a finite union
of complex lines `M j`, then `T` is `ℂ`-linear or anti-`ℂ`-linear. -/
theorem lemma6_abstract (hV : finrank ℂ V = 2) {μ₁ : V → ℝ} {μ₂ : W → ℝ}
    (hμ₁ : IsCHomogeneous μ₁) (hμ₂ : IsCHomogeneous μ₂) (hμ₁pos : ∀ x, x ≠ 0 → 0 < μ₁ x)
    {T : V →ₗ[ℝ] W} (hT : ∀ x, μ₂ (T x) = μ₁ x)
    {L : Fin 3 → Submodule ℂ V} (hL : ∀ i, finrank ℂ (L i) = 1) (hLinj : Function.Injective L)
    {κ : Type*} [Finite κ] {M : κ → Submodule ℂ W} (hM : ∀ j, finrank ℂ (M j) = 1)
    (hTL : ∀ i, ∀ x ∈ L i, T x ∈ ⋃ j, (M j : Set W)) :
    IsCLinear T ∨ IsAntiCLinear T := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    have := hT x
    rw [hx, hμ₂.map_zero] at this
    linarith [hμ₁pos x hx0]
  -- Each line is mapped into a single complex line, on which `T` is (anti)linear.
  have hline : ∀ i, IsCOrAntiCLinearOn T (L i) := by
    intro i
    obtain ⟨j, hj⟩ := exists_le_of_subset_iUnion_submodule
      (((L i).restrictScalars ℝ).map T) (fun j => (M j).restrictScalars ℝ) (by
        rintro _ ⟨x, hx, rfl⟩
        simpa using hTL i x hx)
    have hjx : ∀ x ∈ L i, T x ∈ M j := fun x hx => hj ⟨x, hx, rfl⟩
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp (hL i)
    set x₁ : V := (v : V) with hx₁
    have hx₁0 : x₁ ≠ 0 := fun h => hv0 (Subtype.ext h)
    have hsub : (L i : Set V) ⊆ Set.range fun c : ℂ => c • x₁ := by
      intro x hx
      obtain ⟨c, hc⟩ := hv ⟨x, hx⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    have hTx₁0 : T x₁ ≠ 0 := fun h => hx₁0 (hTinj (by rw [h, map_zero]))
    have hTx₁M : T x₁ ∈ M j := hjx x₁ v.2
    have hlin : ∀ c : ℂ, ∃ d : ℂ, T (c • x₁) = d • T x₁ := by
      intro c
      have hmem : T (c • x₁) ∈ M j := hjx _ ((L i).smul_mem c v.2)
      obtain ⟨d, hd⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨T x₁, hTx₁M⟩ : M j)
        (fun h => hTx₁0 (congrArg Subtype.val h))).mp (hM j) ⟨_, hmem⟩
      exact ⟨d, (congrArg Subtype.val hd).symm⟩
    exact (isCOrAntiCLinearOn_range_smul hμ₁ hμ₂ hT (hμ₁pos x₁ hx₁0) hlin).mono hsub
  exact isCLinear_or_isAntiCLinear_of_three_lines hTinj
    (sup_eq_top_of_ne hV (hL 0) (hL 1) (hLinj.ne (by decide)))
    (inf_eq_bot_of_ne (hL 0) (hL 2) (hLinj.ne (by decide)))
    (inf_eq_bot_of_ne (hL 1) (hL 2) (hLinj.ne (by decide)))
    (ne_bot_of_finrank_eq_one (hL 2)) (hline 0) (hline 1) (hline 2)

end Main

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Filter Topology

/-- The paper calls a domain `D` balanced if `λ z ∈ D` whenever `z ∈ D` and `|λ| < 1`.
For open sets this agrees with Mathlib's `Balanced ℂ D` (which allows `|λ| ≤ 1`). -/
theorem balanced_of_isOpen {D : Set E} (hD : IsOpen D)
    (h : ∀ z ∈ D, ∀ c : ℂ, ‖c‖ < 1 → c • z ∈ D) : Balanced ℂ D := by
  intro a ha
  rintro _ ⟨z, hz, rfl⟩
  have hc : Continuous fun t : ℝ => (t : ℂ) • z := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 1, (t : ℂ) • z ∈ D :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hz)
  obtain ⟨t, htD, ht1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht1
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have key : a • z = (a / t) • ((t : ℂ) • z) := by
    rw [smul_smul, div_mul_cancel₀ _ htne]
  show a • z ∈ D
  rw [key]
  refine h _ htD _ ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_lt_one ht0]
  exact lt_of_le_of_lt ha ht1

/-- The Minkowski functional of a balanced set is complex homogeneous. -/
theorem isCHomogeneous_gauge {D : Set E} (hD : Balanced ℂ D) : IsCHomogeneous (gauge D) :=
  fun c x => gauge_smul hD c x

/-- The Minkowski functional of a bounded balanced domain is positive off the origin. -/
theorem gauge_pos_of_domain {D : Set E} (hD : IsOpen D) (hne : D.Nonempty) (hbal : Balanced ℂ D)
    (hbdd : Bornology.IsBounded D) {x : E} (hx : x ≠ 0) : 0 < gauge D x := by
  have h0 : (0 : E) ∈ D := hbal.zero_mem hne
  have habs : Absorbent ℝ D := absorbent_nhds_zero (hD.mem_nhds h0)
  have hvn : Bornology.IsVonNBounded ℝ D := (NormedSpace.isVonNBounded_iff ℝ).mpr hbdd
  exact (gauge_pos habs hvn).mpr hx

/-- **Lemma 6** of the paper (for any 2-dimensional complex normed space in place of `ℂ²`).
The assumptions that `D₂` is a bounded domain and that the target lines are different are
not needed and are kept only to match the statement in the paper. -/
theorem lemma6 (hE : finrank ℂ E = 2) {D₁ D₂ : Set E}
    (hD₁ : IsOpen D₁) (_hD₂ : IsOpen D₂) (hD₁ne : D₁.Nonempty) (_hD₂ne : D₂.Nonempty)
    (hD₁bal : Balanced ℂ D₁) (hD₂bal : Balanced ℂ D₂)
    (hD₁bdd : Bornology.IsBounded D₁) (_hD₂bdd : Bornology.IsBounded D₂)
    {T : E →ₗ[ℝ] E} (hT : ∀ X, gauge D₁ X = gauge D₂ (T X))
    {L₁ L₂ : Fin 3 → Submodule ℂ E} (hL₁ : ∀ i, finrank ℂ (L₁ i) = 1)
    (hL₂ : ∀ i, finrank ℂ (L₂ i) = 1) (hL₁inj : Function.Injective L₁)
    (_hL₂inj : Function.Injective L₂)
    (hTL : T '' (⋃ i, (L₁ i : Set E)) = ⋃ i, (L₂ i : Set E)) :
    IsCLinear T ∨ IsAntiCLinear T := by
  refine lemma6_abstract hE (isCHomogeneous_gauge hD₁bal) (isCHomogeneous_gauge hD₂bal)
    (fun x hx => gauge_pos_of_domain hD₁ hD₁ne hD₁bal hD₁bdd hx) (fun x => (hT x).symm)
    hL₁ hL₁inj hL₂ ?_
  intro i x hx
  rw [← hTL]
  exact ⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩, rfl⟩

end Gauge

end ChavanRigidity
