/-
Formalization of A. Chavan, "Rigidity of Kobayashi isometries of a class of 2-dimensional
Lempert manifolds", Arch. Math. 127 (2026), 71–81.  Lemma 7 and the pointwise step of
Theorem 2.
-/
import ChavanRigidity.Lemma6

/-!
# Faces of the indicatrix (Lemma 7) and the pointwise step of Theorem 2

For a Lempert manifold whose Carathéodory universal set `{F₁, …, F_k}` is finite, the
Kobayashi metric at `p` is `κ(p; X) = maxᵢ |Lᵢ(X)|` with `Lᵢ = Fᵢ'(p)/(1 - |Fᵢ(p)|²)`
(formula (*) of the paper). Here we study functions `ν = maxᵢ |ℓᵢ|` for finitely many
`ℂ`-linear functionals `ℓᵢ` (`maxNorm`).

## Faces

The paper uses (affine and linear) faces of the closed indicatrix `{ν ≤ 1}`. We encode the
linear faces through *flat directions*: `v` is a flat direction of `ν` at a boundary point `q`
(`ν q = 1`) if the boundary `{ν = 1}` contains a segment `q + t v`, `|t| < ε`.
The linear face at `q` (in the sense of the paper) is the set of flat directions at `q`.

* `lemma7`: if exactly one `ℓᵢ` is active at `q` (`|ℓᵢ(q)| = 1 > |ℓⱼ(q)|`, `j ≠ i`), the
  flat directions at `q` are exactly `ker ℓᵢ` (Lemma 7 of the paper).
* `flatDirections_maxNorm_subset`: in general every flat direction lies in `ker ℓᵢ` for
  some nonzero `ℓᵢ` (which the paper uses implicitly).
* `flatDirections_image`: flat directions are preserved by `ℝ`-linear isometries
  ("`F'(p)` maps linear faces to linear faces").

## The pointwise step of Theorem 2

`isCLinear_or_isAntiCLinear_of_maxNorm`: if `ν_ℓ` has (at least) three irredundant
functionals and `T` is an `ℝ`-linear isometry `(V, ν_ℓ) → (W, ν_m)` between 2-dimensional
complex spaces, then `T` is `ℂ`-linear or anti-`ℂ`-linear.
-/

open Complex Module Filter Topology

namespace ChavanRigidity

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

section FlatDefs

/-- Flat directions of the boundary `{ν = 1}` at `q`: directions `v` such that the segment
`q + t v`, `|t| < ε`, stays in `{ν = 1}`. -/
def flatDirectionsAt {E : Type*} [AddCommGroup E] [Module ℝ E] (ν : E → ℝ) (q : E) : Set E :=
  {v | ∃ ε > 0, ∀ t : ℝ, |t| < ε → ν (q + t • v) = 1}

/-- All flat directions of the boundary `{ν = 1}` (the union of the linear faces). -/
def flatDirections {E : Type*} [AddCommGroup E] [Module ℝ E] (ν : E → ℝ) : Set E :=
  {v | ∃ q, ν q = 1 ∧ v ∈ flatDirectionsAt ν q}

/-- `ℝ`-linear isometries map flat directions to flat directions. -/
theorem flatDirections_image {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {ν₁ : E → ℝ} {ν₂ : F → ℝ} {T : E →ₗ[ℝ] F}
    (hT : ∀ X, ν₂ (T X) = ν₁ X) {v : E} (hv : v ∈ flatDirections ν₁) :
    T v ∈ flatDirections ν₂ := by
  obtain ⟨q, hq, ε, hε, h⟩ := hv
  exact ⟨T q, by rw [hT, hq], ε, hε, fun t ht => by rw [← map_smul, ← map_add, hT, h t ht]⟩


end FlatDefs

section MaxNorm

variable {ι : Type*}

/-- `ν_ℓ(X) = maxᵢ |ℓᵢ(X)|`. -/
noncomputable def maxNorm (ℓ : ι → V →ₗ[ℂ] ℂ) (X : V) : ℝ := ⨆ i, ‖ℓ i X‖

/-- A functional `ℓᵢ` is irredundant in the family `ℓ` if it is the only active one at some
point: `|ℓᵢ(q)| = 1` and `|ℓⱼ(q)| < 1` for `j ≠ i`. This is what the minimality of the number
`k` of functionals defining the indicatrix (Lemma 7 of the paper) provides. -/
def IsIrredundant (ℓ : ι → V →ₗ[ℂ] ℂ) (i : ι) : Prop :=
  ∃ q, ‖ℓ i q‖ = 1 ∧ ∀ j ≠ i, ‖ℓ j q‖ < 1

/-- A functional which is strictly larger (in modulus) than all others in some direction is
irredundant. -/
theorem isIrredundant_of_strict {ℓ : ι → V →ₗ[ℂ] ℂ} {i : ι} {X : V} (hpos : 0 < ‖ℓ i X‖)
    (hX : ∀ j ≠ i, ‖ℓ j X‖ < ‖ℓ i X‖) : IsIrredundant ℓ i := by
  have hn : ‖((‖ℓ i X‖⁻¹ : ℝ) : ℂ)‖ = ‖ℓ i X‖⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  refine ⟨((‖ℓ i X‖⁻¹ : ℝ) : ℂ) • X, ?_, fun j hj => ?_⟩
  · rw [map_smul, smul_eq_mul, norm_mul, hn, inv_mul_cancel₀ hpos.ne']
  · rw [map_smul, smul_eq_mul, norm_mul, hn, inv_mul_lt_iff₀ hpos, mul_one]
    exact hX j hj

theorem maxNorm_nonneg (ℓ : ι → V →ₗ[ℂ] ℂ) (X : V) : 0 ≤ maxNorm ℓ X :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem maxNorm_le (ℓ : ι → V →ₗ[ℂ] ℂ) {X : V} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖ℓ i X‖ ≤ r) : maxNorm ℓ X ≤ r :=
  Real.iSup_le h hr

theorem maxNorm_of_isEmpty [IsEmpty ι] (ℓ : ι → V →ₗ[ℂ] ℂ) (X : V) : maxNorm ℓ X = 0 :=
  Real.iSup_of_isEmpty _

theorem maxNorm_smul (ℓ : ι → V →ₗ[ℂ] ℂ) (c : ℂ) (X : V) :
    maxNorm ℓ (c • X) = ‖c‖ * maxNorm ℓ X := by
  simp only [maxNorm, map_smul, smul_eq_mul, norm_mul]
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]

theorem isCHomogeneous_maxNorm (ℓ : ι → V →ₗ[ℂ] ℂ) : IsCHomogeneous (maxNorm ℓ) :=
  maxNorm_smul ℓ

variable [Finite ι]

theorem norm_le_maxNorm (ℓ : ι → V →ₗ[ℂ] ℂ) (X : V) (i : ι) : ‖ℓ i X‖ ≤ maxNorm ℓ X :=
  le_ciSup (f := fun i => ‖ℓ i X‖) (Set.finite_range _).bddAbove i

theorem exists_norm_eq_maxNorm [Nonempty ι] (ℓ : ι → V →ₗ[ℂ] ℂ) (X : V) :
    ∃ i, ‖ℓ i X‖ = maxNorm ℓ X :=
  exists_eq_ciSup_of_finite

theorem maxNorm_eq_one_of_isIrredundant_witness (ℓ : ι → V →ₗ[ℂ] ℂ) {i : ι} {q : V}
    (hi : ‖ℓ i q‖ = 1) (hj : ∀ j ≠ i, ‖ℓ j q‖ < 1) : maxNorm ℓ q = 1 := by
  apply le_antisymm (maxNorm_le ℓ zero_le_one fun j => ?_)
    (hi.symm.le.trans (norm_le_maxNorm ℓ q i))
  by_cases hji : j = i
  · rw [hji, hi]
  · exact (hj j hji).le

end MaxNorm

section Flat

variable [Module ℝ V] [IsScalarTower ℝ ℂ V]

theorem clm_real_smul (f : V →ₗ[ℂ] ℂ) (t : ℝ) (v : V) : f (t • v) = (t : ℂ) * f v := by
  rw [← ofReal_smul_eq, map_smul, smul_eq_mul]

/-- The elementary computation in the proof of Lemma 7: if `|a| = 1` and `|a + t b| ≤ 1` for
all small real `t`, then `b = 0`. -/
theorem eq_zero_of_forall_norm_add_le {a b : ℂ} (ha : ‖a‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ, |t| < ε → ‖a + t * b‖ ≤ 1) : b = 0 := by
  set δ := ε / 2 with hδ_def
  have hδ : 0 < δ := half_pos hε
  have h1 := h δ (by rw [abs_of_pos hδ]; linarith)
  have h2 := h (-δ) (by rw [abs_neg, abs_of_pos hδ]; linarith)
  have ha2 : a.re * a.re + a.im * a.im = 1 := by
    have : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq, ha]; norm_num
    simpa [Complex.normSq_apply] using this
  have sq_le : ∀ z : ℂ, ‖z‖ ≤ 1 → z.re * z.re + z.im * z.im ≤ 1 := by
    intro z hz
    have : Complex.normSq z ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    simpa [Complex.normSq_apply] using this
  have e1 := sq_le _ h1
  have e2 := sq_le _ h2
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im, zero_mul, sub_zero,
    add_zero, neg_zero] at e1 e2
  have hb : δ * δ * (b.re * b.re + b.im * b.im) ≤ δ * δ * 0 := by nlinarith
  have hb' := le_of_mul_le_mul_left hb (mul_pos hδ hδ)
  have hre : b.re = 0 := by nlinarith [mul_self_nonneg b.re, mul_self_nonneg b.im]
  have him : b.im = 0 := by nlinarith [mul_self_nonneg b.re, mul_self_nonneg b.im]
  exact Complex.ext hre him

variable {ι : Type*} [Finite ι]

/-- **Lemma 7.** If exactly one functional `ℓᵢ` is active at the boundary point `q`, then the
face through `q` is `q + ker ℓᵢ`, i.e. the flat directions at `q` are exactly `ker ℓᵢ`. -/
theorem lemma7 (ℓ : ι → V →ₗ[ℂ] ℂ) {q : V} {i : ι} (hi : ‖ℓ i q‖ = 1)
    (hj : ∀ j ≠ i, ‖ℓ j q‖ < 1) :
    flatDirectionsAt (maxNorm ℓ) q = (LinearMap.ker (ℓ i) : Set V) := by
  ext v
  constructor
  · rintro ⟨ε, hε, hv⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    apply eq_zero_of_forall_norm_add_le hi hε
    intro t ht
    have := norm_le_maxNorm ℓ (q + t • v) i
    rwa [hv t ht, map_add, clm_real_smul] at this
  · intro hv
    have hv' : ℓ i v = 0 := LinearMap.mem_ker.mp (SetLike.mem_coe.mp hv)
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, j ≠ i → ‖ℓ j (q + t • v)‖ < 1 := by
      rw [eventually_all]
      intro j
      by_cases hji : j = i
      · exact Eventually.of_forall fun t h => absurd hji h
      · have hcont : Continuous fun t : ℝ => ‖ℓ j (q + t • v)‖ := by
          simp only [map_add, clm_real_smul]
          fun_prop
        have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), ‖ℓ j (q + t • v)‖ < 1 :=
          hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hj j hji)
        exact hlt.mono fun t ht _ => ht
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨ε, hε, fun t ht => ?_⟩
    have hstrict := hball (show dist t 0 < ε by simpa [Real.dist_eq] using ht)
    have hiq : ‖ℓ i (q + t • v)‖ = 1 := by
      rw [map_add, clm_real_smul, hv', mul_zero, add_zero, hi]
    apply le_antisymm
    · apply maxNorm_le ℓ zero_le_one
      intro j
      by_cases hji : j = i
      · rw [hji, hiq]
      · exact (hstrict j hji).le
    · exact hiq.symm.le.trans (norm_le_maxNorm ℓ (q + t • v) i)

/-- Every flat direction of `{maxᵢ |ℓᵢ| = 1}` lies in the kernel of a nonzero `ℓᵢ`
(namely one active at the base point). -/
theorem flatDirections_maxNorm_subset (ℓ : ι → V →ₗ[ℂ] ℂ) :
    flatDirections (maxNorm ℓ) ⊆ ⋃ j : {j // ℓ j ≠ 0}, (LinearMap.ker (ℓ j.1) : Set V) := by
  rintro v ⟨q, hq, ε, hε, hv⟩
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := h
    rw [maxNorm_of_isEmpty] at hq
    norm_num at hq
  obtain ⟨i, hi⟩ := exists_norm_eq_maxNorm ℓ q
  rw [hq] at hi
  have hi0 : ℓ i ≠ 0 := by
    intro h
    rw [h, LinearMap.zero_apply, norm_zero] at hi
    norm_num at hi
  refine Set.mem_iUnion.mpr ⟨⟨i, hi0⟩, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  apply eq_zero_of_forall_norm_add_le hi hε
  intro t ht
  have := norm_le_maxNorm ℓ (q + t • v) i
  rwa [hv t ht, map_add, clm_real_smul] at this

/-- The kernel of an irredundant functional consists of flat directions. -/
theorem ker_subset_flatDirections {ℓ : ι → V →ₗ[ℂ] ℂ} {i : ι} (hi : IsIrredundant ℓ i) :
    (LinearMap.ker (ℓ i) : Set V) ⊆ flatDirections (maxNorm ℓ) := by
  obtain ⟨q, hq1, hq⟩ := hi
  intro v hv
  refine ⟨q, maxNorm_eq_one_of_isIrredundant_witness ℓ hq1 hq, ?_⟩
  rw [lemma7 ℓ hq1 hq]
  exact hv

end Flat

section Pointwise

variable {ι : Type*}

theorem ne_zero_of_isIrredundant {ℓ : ι → V →ₗ[ℂ] ℂ} {i : ι} (hi : IsIrredundant ℓ i) :
    ℓ i ≠ 0 := by
  obtain ⟨q, hq, -⟩ := hi
  intro h
  rw [h, LinearMap.zero_apply, norm_zero] at hq
  exact zero_ne_one hq

/-- Two different irredundant functionals have different kernels. -/
theorem ker_ne_ker_of_isIrredundant {ℓ : ι → V →ₗ[ℂ] ℂ} {i j : ι} (hij : i ≠ j)
    (hi : IsIrredundant ℓ i) (hj : IsIrredundant ℓ j) :
    LinearMap.ker (ℓ i) ≠ LinearMap.ker (ℓ j) := by
  intro hker
  obtain ⟨q₁, h1, h1'⟩ := hi
  obtain ⟨q₂, h2, h2'⟩ := hj
  have hX : ℓ i q₂ • q₁ - ℓ i q₁ • q₂ ∈ LinearMap.ker (ℓ i) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
      sub_self]
  rw [hker, LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    sub_eq_zero] at hX
  have hn := congrArg norm hX
  rw [norm_mul, norm_mul, h1, h2, one_mul] at hn
  have ha : ‖ℓ i q₂‖ < 1 := h2' i hij
  have hb : ‖ℓ j q₁‖ < 1 := h1' j hij.symm
  nlinarith [norm_nonneg (ℓ i q₂), norm_nonneg (ℓ j q₁)]

/-- The kernel of a nonzero functional on a complex plane is a complex line. -/
theorem finrank_ker_eq_one (hV : finrank ℂ V = 2) {f : V →ₗ[ℂ] ℂ} (hf : f ≠ 0) :
    finrank ℂ (LinearMap.ker f) = 1 := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have h := LinearMap.finrank_range_add_finrank_ker f
  have hr : LinearMap.range f = ⊤ := by
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hf (LinearMap.ext h')
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨(c / f x) • x, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]⟩
  rw [hr, finrank_top, Module.finrank_self, hV] at h
  omega

variable [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- **Pointwise step of Theorem 2.** Let `V, W` be complex planes, `ℓ` and `m` finite families
of `ℂ`-linear functionals such that `ℓ` contains three different irredundant members. If an
`ℝ`-linear map `T` satisfies `maxⱼ |mⱼ(T X)| = maxᵢ |ℓᵢ(X)|` for all `X` (i.e. `T` is an
isometry of the Kobayashi norms, as `F'(p)` is), then `T` is `ℂ`-linear or anti-`ℂ`-linear. -/
theorem isCLinear_or_isAntiCLinear_of_maxNorm (hV : finrank ℂ V = 2) (hW : finrank ℂ W = 2)
    {κ : Type*} [Finite ι] [Finite κ] (ℓ : ι → V →ₗ[ℂ] ℂ) (m : κ → W →ₗ[ℂ] ℂ)
    {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hi₁ : IsIrredundant ℓ i₁) (hi₂ : IsIrredundant ℓ i₂) (hi₃ : IsIrredundant ℓ i₃)
    {T : V →ₗ[ℝ] W} (hT : ∀ X, maxNorm m (T X) = maxNorm ℓ X) :
    IsCLinear T ∨ IsAntiCLinear T := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  set L : Fin 3 → Submodule ℂ V :=
    ![LinearMap.ker (ℓ i₁), LinearMap.ker (ℓ i₂), LinearMap.ker (ℓ i₃)] with hL_def
  have hirr : ∀ k : Fin 3, ∃ i, IsIrredundant ℓ i ∧ L k = LinearMap.ker (ℓ i) := by
    intro k
    fin_cases k
    exacts [⟨i₁, hi₁, rfl⟩, ⟨i₂, hi₂, rfl⟩, ⟨i₃, hi₃, rfl⟩]
  have hL : ∀ k, finrank ℂ (L k) = 1 := by
    intro k
    obtain ⟨i, hi, hk⟩ := hirr k
    rw [hk]
    exact finrank_ker_eq_one hV (ne_zero_of_isIrredundant hi)
  have hne12 := ker_ne_ker_of_isIrredundant h12 hi₁ hi₂
  have hne13 := ker_ne_ker_of_isIrredundant h13 hi₁ hi₃
  have hne23 := ker_ne_ker_of_isIrredundant h23 hi₂ hi₃
  have hLinj : Function.Injective L := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso; revert hab; simp [hL_def, hne12, hne13, hne23, hne12.symm, hne13.symm,
          hne23.symm])
  -- `ν_ℓ` is positive off the origin.
  have hpos : ∀ x, x ≠ 0 → 0 < maxNorm ℓ x := by
    intro x hx
    by_contra h
    push Not at h
    have h0 : ∀ i, ℓ i x = 0 := fun i =>
      norm_eq_zero.mp (le_antisymm ((norm_le_maxNorm ℓ x i).trans h) (norm_nonneg _))
    have hmem : x ∈ L 0 ⊓ L 1 :=
      Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr (h0 i₁), LinearMap.mem_ker.mpr (h0 i₂)⟩
    rw [inf_eq_bot_of_ne (hL 0) (hL 1) (hLinj.ne (by decide))] at hmem
    exact hx (Submodule.mem_bot ℂ |>.mp hmem)
  refine lemma6_abstract hV (isCHomogeneous_maxNorm ℓ) (isCHomogeneous_maxNorm m) hpos hT
    hL hLinj (M := fun j : {j // m j ≠ 0} => LinearMap.ker (m j.1))
    (fun j => finrank_ker_eq_one hW j.2) ?_
  intro k x hx
  obtain ⟨i, hi, hk⟩ := hirr k
  rw [hk] at hx
  exact flatDirections_maxNorm_subset m (flatDirections_image hT (ker_subset_flatDirections hi hx))

end Pointwise

end ChavanRigidity
