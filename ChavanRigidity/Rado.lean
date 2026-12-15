/-
Formalization of A. Chavan, "Rigidity of Kobayashi isometries of a class of 2-dimensional
Lempert manifolds", Arch. Math. 127 (2026), 71–81.  Theorem 8 (Radó), Lemma 9, Corollary 10.
-/
import ChavanRigidity.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# From pointwise to global (anti)holomorphy: Lemma 9 and Corollary 10

**Corollary 10.** Let `f : D → ℂᵐ` be `C¹` on a domain `D ⊂ ℂⁿ` such that at every point the
real derivative `f'(p)` is `ℂ`-linear or anti-`ℂ`-linear. Then `f` is holomorphic or
antiholomorphic on `D`. (Lemma 9 is the case `m = 1`.)

## Radó's theorem

The paper uses Radó's theorem (Theorem 8, [Gunning, Ch. Q, Cor. 6]) in several variables.
Radó's theorem is not in Mathlib, and neither is the theory of holomorphic functions of several
variables needed to run the paper's argument (e.g. that holomorphic maps on open subsets of
`ℂⁿ` have holomorphic derivatives). We therefore:

* take the classical **one-variable, scalar** Radó theorem as an explicit hypothesis
  `RadoTheorem` (a `Prop`; every theorem using it takes `hR : RadoTheorem` as an argument);
* prove the paper's argument in one variable (`lemma9_one_var`), using Mathlib's one-variable
  Cauchy theory (holomorphic ⇒ analytic) and the identity theorem;
* deduce the several-variable statement (`corollary10`) by restricting `f` to complex lines.

We also prove a slightly stronger version (`corollary10_of_dense`): it is enough that `f'(p)` is
`ℂ`-linear or anti-`ℂ`-linear for `p` in a dense subset of `D`.

Antiholomorphic maps between general complex spaces are encoded by asking that the real
derivative is anti-`ℂ`-linear everywhere (for maps into `ℂᵐ` this is holomorphy of `f̄`).
-/

open Complex Topology Filter Set

namespace ChavanRigidity

/-- **Radó's theorem** in one complex variable: a continuous function on an open set `U ⊆ ℂ`
which is holomorphic off its zero set is holomorphic on `U`.
This classical result ([Gunning, Ch. Q, Cor. 6], Theorem 8 in the paper for `n = m = 1`)
is not yet in Mathlib; it is used as an explicit hypothesis. -/
def RadoTheorem : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → ContinuousOn f U →
    DifferentiableOn ℂ f (U \ f ⁻¹' {0}) → DifferentiableOn ℂ f U

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Radó's theorem for maps into a finite-dimensional space follows from the scalar case,
applied to the coordinates. -/
theorem RadoTheorem.vector [FiniteDimensional ℂ F] (hR : RadoTheorem) {U : Set ℂ} {f : ℂ → F}
    (hU : IsOpen U) (hc : ContinuousOn f U) (hd : DifferentiableOn ℂ f (U \ f ⁻¹' {0})) :
    DifferentiableOn ℂ f U := by
  let e := (Module.finBasis ℂ F).equivFunL
  have key : DifferentiableOn ℂ (fun t => e (f t)) U := by
    rw [differentiableOn_pi]
    intro k
    apply hR U _ hU
    · exact ((continuous_apply k).comp e.continuous).comp_continuousOn hc
    · have hsub : U \ (fun t => e (f t) k) ⁻¹' {0} ⊆ U \ f ⁻¹' {0} := by
        rintro t ⟨htU, ht⟩
        refine ⟨htU, fun hft => ht ?_⟩
        simp only [mem_preimage, mem_singleton_iff] at hft ⊢
        rw [hft, map_zero, Pi.zero_apply]
      have hd' : DifferentiableOn ℂ (fun t => e (f t)) (U \ f ⁻¹' {0}) :=
        e.differentiable.comp_differentiableOn hd
      exact (differentiableOn_pi.mp hd' k).mono hsub
  exact (e.symm.differentiable.comp_differentiableOn key).congr fun t _ => by simp

section Witness

/-- `w ↦ T(i w) + i T(w)`; its kernel is the set of directions in which `T` is anti-linear. -/
def antiDefect (T : E →L[ℝ] F) : E →ₗ[ℝ] F where
  toFun w := T (I • w) + I • T w
  map_add' a b := by rw [smul_add, map_add, map_add, smul_add]; abel
  map_smul' r a := by
    rw [RingHom.id_apply, I_smul_real_smul r a, _root_.map_smul T r (I • a),
      _root_.map_smul T r a, I_smul_real_smul r (T a), smul_add]

theorem antiDefect_apply (T : E →L[ℝ] F) (w : E) : antiDefect T w = T (I • w) + I • T w := rfl

theorem isAntiCLinear_iff_antiDefect (T : E →L[ℝ] F) :
    IsAntiCLinear T ↔ LinearMap.ker (antiDefect T) = ⊤ := by
  rw [LinearMap.ker_eq_top]
  constructor
  · intro h
    ext w
    rw [antiDefect_apply, h w, neg_add_cancel, LinearMap.zero_apply]
  · intro h w
    have := LinearMap.congr_fun h w
    rw [antiDefect_apply, LinearMap.zero_apply] at this
    exact eq_neg_of_add_eq_zero_left this

/-- If `f'` is everywhere `ℂ`-linear or anti-`ℂ`-linear on the open set `D`, then either it is
`ℂ`-linear everywhere, or it is anti-`ℂ`-linear on a nonempty open subset. -/
theorem forall_isCLinear_or_exists_open_anti {D : Set E} (hD : IsOpen D) {f : E → F}
    (hf : ContDiffOn ℝ 1 f D)
    (h : ∀ p ∈ D, IsCLinear (fderiv ℝ f p) ∨ IsAntiCLinear (fderiv ℝ f p)) :
    (∀ p ∈ D, IsCLinear (fderiv ℝ f p)) ∨
      ∃ U, IsOpen U ∧ U.Nonempty ∧ U ⊆ D ∧ ∀ p ∈ U, IsAntiCLinear (fderiv ℝ f p) := by
  by_cases hall : ∀ p ∈ D, IsCLinear (fderiv ℝ f p)
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨p, hpD, hp⟩ := hall
  simp only [IsCLinear, not_forall] at hp
  obtain ⟨w, hw⟩ := hp
  have hcontD : ContinuousOn (fderiv ℝ f) D := hf.continuousOn_fderiv_of_isOpen hD le_rfl
  set g : E → F := fun s => fderiv ℝ f s (I • w) - I • fderiv ℝ f s w
  have hg : ContinuousOn g D :=
    (hcontD.clm_apply continuousOn_const).sub ((hcontD.clm_apply continuousOn_const).const_smul I)
  refine ⟨D ∩ g ⁻¹' {0}ᶜ, hg.isOpen_inter_preimage hD isOpen_compl_singleton,
    ⟨p, hpD, fun h0 => hw (sub_eq_zero.mp h0)⟩, inter_subset_left, fun s hs => ?_⟩
  exact (h s hs.1).resolve_left fun hl => hs.2 (sub_eq_zero.mpr (hl w))

end Witness

section OneVariable

/-- `2 ∂φ/∂t = φ'(t)(1) - i φ'(t)(i)`. -/
noncomputable def dz (φ : ℂ → F) (t : ℂ) : F := fderiv ℝ φ t 1 - I • fderiv ℝ φ t I

theorem isAntiCLinear_iff_dz_eq_zero (φ : ℂ → F) (t : ℂ) :
    IsAntiCLinear (fderiv ℝ φ t) ↔ dz φ t = 0 := by
  have := isAntiCLinear_iff_of_complex (fderiv ℝ φ t : ℂ →ₗ[ℝ] F)
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [this, dz]
  constructor
  · intro h
    rw [h, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, sub_self]
  · intro h
    rw [sub_eq_zero.mp h, smul_smul, I_mul_I, neg_one_smul, neg_neg]

theorem dz_eq_of_isCLinear {φ : ℂ → F} {t : ℂ} (h : IsCLinear (fderiv ℝ φ t)) :
    dz φ t = (2 : ℂ) • fderiv ℝ φ t 1 := by
  have := (isCLinear_iff_of_complex (fderiv ℝ φ t : ℂ →ₗ[ℝ] F)).mp h
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [dz, this, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]

variable [FiniteDimensional ℂ F]

/-- The heart of Lemma 9: under its assumptions, `∂φ/∂t` is holomorphic (hence analytic) on
`Ω`, by Radó's theorem. -/
theorem analyticOnNhd_dz (hR : RadoTheorem) {Ω : Set ℂ} (hΩ : IsOpen Ω) {φ : ℂ → F}
    (hφ : ContDiffOn ℝ 1 φ Ω)
    (h : ∀ t ∈ Ω, IsCLinear (fderiv ℝ φ t) ∨ IsAntiCLinear (fderiv ℝ φ t)) :
    AnalyticOnNhd ℂ (dz φ) Ω := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hcontD : ContinuousOn (fderiv ℝ φ) Ω := hφ.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hcont : ContinuousOn (dz φ) Ω :=
    (hcontD.clm_apply continuousOn_const).sub ((hcontD.clm_apply continuousOn_const).const_smul I)
  -- Off the zero set of `dz φ`, `φ` is holomorphic, with derivative `φ'(t)(1) = dz φ t / 2`.
  set U := Ω \ dz φ ⁻¹' {0} with hU_def
  have hUo : IsOpen U := hcont.isOpen_inter_preimage hΩ isOpen_compl_singleton
  have hlinU : ∀ t ∈ U, IsCLinear (fderiv ℝ φ t) := fun t ht =>
    (h t ht.1).resolve_right fun ha => ht.2 ((isAntiCLinear_iff_dz_eq_zero φ t).mp ha)
  have hdiffR : ∀ t ∈ Ω, DifferentiableAt ℝ φ t := fun t ht =>
    (hφ.differentiableOn one_ne_zero t ht).differentiableAt (hΩ.mem_nhds ht)
  have hderiv : ∀ t ∈ U, HasDerivAt φ (fderiv ℝ φ t 1) t := fun t ht =>
    (hasFDerivAt_complex_of_isCLinear (hdiffR t ht.1) (hlinU t ht)).hasDerivAt
  have hφU : DifferentiableOn ℂ φ U := fun t ht =>
    (hderiv t ht).differentiableAt.differentiableWithinAt
  have hdU : DifferentiableOn ℂ (deriv φ) U := (hφU.analyticOnNhd hUo).deriv.differentiableOn
  have hdzU : DifferentiableOn ℂ (dz φ) U := by
    refine (hdU.const_smul (2 : ℂ)).congr fun t ht => ?_
    show dz φ t = (2 : ℂ) • deriv φ t
    rw [dz_eq_of_isCLinear (hlinU t ht), (hderiv t ht).deriv]
  -- Radó's theorem.
  exact (hR.vector hΩ hcont hdzU).analyticOnNhd hΩ

/-- **Lemma 9, one variable, refined form.** If moreover `φ'` is anti-`ℂ`-linear on a nonempty
open subset, then `φ'` is anti-`ℂ`-linear on all of `Ω` (identity theorem for `∂φ/∂t`). -/
theorem lemma9_one_var_of_open_anti (hR : RadoTheorem) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {φ : ℂ → F} (hφ : ContDiffOn ℝ 1 φ Ω)
    (h : ∀ t ∈ Ω, IsCLinear (fderiv ℝ φ t) ∨ IsAntiCLinear (fderiv ℝ φ t))
    {U₀ : Set ℂ} (hU₀ : IsOpen U₀) (hU₀ne : U₀.Nonempty) (hU₀Ω : U₀ ⊆ Ω)
    (hanti : ∀ t ∈ U₀, IsAntiCLinear (fderiv ℝ φ t)) :
    ∀ t ∈ Ω, IsAntiCLinear (fderiv ℝ φ t) := by
  obtain ⟨z₀, hz₀⟩ := hU₀ne
  have hzero : dz φ =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hU₀.mem_nhds hz₀] with t ht
    exact (isAntiCLinear_iff_dz_eq_zero φ t).mp (hanti t ht)
  have hEq := (analyticOnNhd_dz hR hΩ hφ h).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hΩc (hU₀Ω hz₀) hzero
  intro t ht
  exact (isAntiCLinear_iff_dz_eq_zero φ t).mpr (hEq ht)

/-- **Lemma 9 in one variable** (with values in any finite-dimensional complex space). -/
theorem lemma9_one_var (hR : RadoTheorem) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {φ : ℂ → F} (hφ : ContDiffOn ℝ 1 φ Ω)
    (h : ∀ t ∈ Ω, IsCLinear (fderiv ℝ φ t) ∨ IsAntiCLinear (fderiv ℝ φ t)) :
    (∀ t ∈ Ω, IsCLinear (fderiv ℝ φ t)) ∨ (∀ t ∈ Ω, IsAntiCLinear (fderiv ℝ φ t)) := by
  rcases forall_isCLinear_or_exists_open_anti hΩ hφ h with hl | ⟨U₀, h1, h2, h3, h4⟩
  · exact Or.inl hl
  · exact Or.inr (lemma9_one_var_of_open_anti hR hΩ hΩc hφ h h1 h2 h3 h4)

end OneVariable

section SeveralVariables

variable [FiniteDimensional ℂ F]

/-- Restriction to a complex line: if `f'` is anti-`ℂ`-linear near `q`, then `f'(x)` is
anti-linear in the direction `x - q`, provided the segment from `q` to `x` lies in a convex open
subset `B` of `D`. -/
theorem anti_dir_of_line (hR : RadoTheorem) {D : Set E} (hD : IsOpen D) {f : E → F}
    (hf : ContDiffOn ℝ 1 f D)
    (h : ∀ p ∈ D, IsCLinear (fderiv ℝ f p) ∨ IsAntiCLinear (fderiv ℝ f p))
    {B : Set E} (hBo : IsOpen B) (hBc : Convex ℝ B) (hBD : B ⊆ D)
    {S : Set E} (hSo : IsOpen S) (hSa : ∀ p ∈ S, IsAntiCLinear (fderiv ℝ f p))
    {q x : E} (hqS : q ∈ S) (hqB : q ∈ B) (hxB : x ∈ B) :
    fderiv ℝ f x (I • (x - q)) = -(I • fderiv ℝ f x (x - q)) := by
  set w := x - q with hw
  set γ : ℂ → E := fun t => q + t • w with hγ
  have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  set Ω := γ ⁻¹' B with hΩ_def
  have hΩo : IsOpen Ω := hBo.preimage hγc
  have hΩconv : Convex ℝ Ω := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have hmem : a • (q + t₁ • w) + b • (q + t₂ • w) ∈ B := hBc ht₁ ht₂ ha hb hab
    show q + (a • t₁ + b • t₂) • w ∈ B
    have heq : a • (q + t₁ • w) + b • (q + t₂ • w) = q + (a • t₁ + b • t₂) • w := by
      rw [smul_add, smul_add, add_smul, smul_assoc, smul_assoc]
      have : a • q + b • q = q := by rw [← add_smul, hab, one_smul]
      conv_rhs => rw [← this]
      abel
    rwa [heq] at hmem
  have hγ0 : γ 0 = q := by simp [hγ]
  have hγ1 : γ 1 = x := by simp [hγ, hw]
  have h0Ω : (0 : ℂ) ∈ Ω := by show γ 0 ∈ B; rw [hγ0]; exact hqB
  have h1Ω : (1 : ℂ) ∈ Ω := by show γ 1 ∈ B; rw [hγ1]; exact hxB
  -- the derivative of `γ`
  set γ' : ℂ →L[ℝ] E := ((ContinuousLinearMap.id ℂ ℂ).smulRight w).restrictScalars ℝ with hγ'
  have hγ'apply : ∀ s, γ' s = s • w := fun s => by simp [hγ']
  have hγd : ∀ t, HasFDerivAt γ γ' t := fun t =>
    (((hasFDerivAt_id t).smul_const w).const_add q).restrictScalars ℝ
  have hfd : ∀ t ∈ Ω, HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) := fun t ht =>
    ((hf.differentiableOn one_ne_zero _ (hBD ht)).differentiableAt
      (hD.mem_nhds (hBD ht))).hasFDerivAt
  have hφd : ∀ t ∈ Ω, ∀ s, fderiv ℝ (f ∘ γ) t s = fderiv ℝ f (γ t) (s • w) := by
    intro t ht s
    rw [((hfd t ht).comp t (hγd t)).fderiv, ContinuousLinearMap.comp_apply, hγ'apply]
  have hγsmooth : ContDiff ℝ 1 γ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφC1 : ContDiffOn ℝ 1 (f ∘ γ) Ω :=
    (hf.mono hBD).comp hγsmooth.contDiffOn (fun t ht => ht)
  have hφlin : ∀ t ∈ Ω, IsCLinear (fderiv ℝ (f ∘ γ) t) ∨ IsAntiCLinear (fderiv ℝ (f ∘ γ) t) := by
    intro t ht
    rcases h (γ t) (hBD ht) with hl | ha
    · left
      intro s
      rw [hφd t ht, hφd t ht, smul_eq_mul, mul_smul, hl (s • w)]
    · right
      intro s
      rw [hφd t ht, hφd t ht, smul_eq_mul, mul_smul, ha (s • w)]
  -- `φ'` is anti-linear near `0`.
  have hU₀o : IsOpen (Ω ∩ γ ⁻¹' S) := hΩo.inter (hSo.preimage hγc)
  have hanti0 : ∀ t ∈ Ω ∩ γ ⁻¹' S, IsAntiCLinear (fderiv ℝ (f ∘ γ) t) := by
    rintro t ⟨htΩ, htS⟩ s
    rw [hφd t htΩ, hφd t htΩ, smul_eq_mul, mul_smul, hSa _ htS (s • w)]
  have hall := lemma9_one_var_of_open_anti hR hΩo hΩconv.isPreconnected hφC1 hφlin hU₀o
    ⟨0, h0Ω, show γ 0 ∈ S by rw [hγ0]; exact hqS⟩ inter_subset_left hanti0
  have h1 := hall 1 h1Ω 1
  rw [hφd 1 h1Ω, hφd 1 h1Ω, smul_eq_mul, mul_one, one_smul, hγ1] at h1
  exact h1

/-- **Corollary 10.** Let `D` be a domain in a complex normed space `E` and `f : D → F`
(`F` finite-dimensional) a `C¹` map whose real derivative is `ℂ`-linear or anti-`ℂ`-linear at
every point. Then `f'` is `ℂ`-linear at every point, or anti-`ℂ`-linear at every point. -/
theorem corollary10 (hR : RadoTheorem) {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {f : E → F} (hf : ContDiffOn ℝ 1 f D)
    (h : ∀ p ∈ D, IsCLinear (fderiv ℝ f p) ∨ IsAntiCLinear (fderiv ℝ f p)) :
    (∀ p ∈ D, IsCLinear (fderiv ℝ f p)) ∨ (∀ p ∈ D, IsAntiCLinear (fderiv ℝ f p)) := by
  rcases forall_isCLinear_or_exists_open_anti hD hf h with hl | ⟨U₀, hU₀o, hU₀ne, hU₀D, hU₀a⟩
  · exact Or.inl hl
  right
  -- `S` = interior of the set of points where `f'` is anti-linear.
  set S : Set E := {p | ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ D ∧ ∀ q ∈ U, IsAntiCLinear (fderiv ℝ f q)}
    with hS_def
  have hSo : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨U, hUo, hpU, hUD, hUa⟩
    exact ⟨U, fun q hq => ⟨U, hUo, hq, hUD, hUa⟩, hUo, hpU⟩
  have hSa : ∀ p ∈ S, IsAntiCLinear (fderiv ℝ f p) := fun p ⟨_, _, hpU, _, hUa⟩ => hUa p hpU
  have hSne : (D ∩ S).Nonempty := by
    obtain ⟨p, hp⟩ := hU₀ne
    exact ⟨p, hU₀D hp, U₀, hU₀o, hp, hU₀D, hU₀a⟩
  -- `S` is relatively closed in `D`.
  have hclosed : closure S ∩ D ⊆ S := by
    rintro p ⟨hpcl, hpD⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD p hpD
    have hr2 : 0 < r / 2 := half_pos hr
    have hsub : Metric.ball p (r / 2) ⊆ Metric.ball p r := Metric.ball_subset_ball (by linarith)
    refine ⟨Metric.ball p (r / 2), Metric.isOpen_ball, Metric.mem_ball_self hr2,
      hsub.trans hball, ?_⟩
    intro x hx
    obtain ⟨q₀, hq₀S, hq₀p⟩ := Metric.mem_closure_iff.mp hpcl (r / 2) hr2
    set O := S ∩ Metric.ball p (r / 2) with hO
    have hOo : IsOpen O := hSo.inter Metric.isOpen_ball
    -- `K` = directions in which `f'(x)` is anti-linear: a real subspace containing `x - O`.
    set K := LinearMap.ker (antiDefect (fderiv ℝ f x)) with hK
    have hKO : (fun q => x - q) '' O ⊆ (K : Set E) := by
      rintro _ ⟨q, ⟨hqS, hqb⟩, rfl⟩
      have := anti_dir_of_line hR hD hf h Metric.isOpen_ball (convex_ball p r) hball hSo hSa
        hqS (hsub hqb) (hsub hx)
      show antiDefect (fderiv ℝ f x) (x - q) = 0
      rw [antiDefect_apply, this, neg_add_cancel]
    have hopen : IsOpen ((fun q => x - q) '' O) := (Homeomorph.subLeft x).isOpenMap O hOo
    have hq₀O : q₀ ∈ O := ⟨hq₀S, by rw [Metric.mem_ball, dist_comm]; exact hq₀p⟩
    have hint : (interior (K : Set E)).Nonempty :=
      ⟨x - q₀, interior_maximal hKO hopen ⟨q₀, hq₀O, rfl⟩⟩
    have hKtop : K = ⊤ := Submodule.eq_top_of_nonempty_interior' K hint
    exact (isAntiCLinear_iff_antiDefect _).mpr hKtop
  have hDS := hDc.subset_of_closure_inter_subset hSo hSne hclosed
  exact fun p hp => hSa p (hDS hp)

/-- **Corollary 10, dense version.** It suffices that `f'(p)` is `ℂ`-linear or
anti-`ℂ`-linear for `p` in a dense subset `S` of `D`. -/
theorem corollary10_of_dense (hR : RadoTheorem) {D : Set E} (hD : IsOpen D)
    (hDc : IsPreconnected D) {f : E → F} (hf : ContDiffOn ℝ 1 f D) {S : Set E}
    (hS : D ⊆ closure S)
    (h : ∀ p ∈ S ∩ D, IsCLinear (fderiv ℝ f p) ∨ IsAntiCLinear (fderiv ℝ f p)) :
    (∀ p ∈ D, IsCLinear (fderiv ℝ f p)) ∨ (∀ p ∈ D, IsAntiCLinear (fderiv ℝ f p)) := by
  refine corollary10 hR hD hDc hf fun p hpD => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨hnl, hna⟩ := hcon
  simp only [IsCLinear, IsAntiCLinear, not_forall] at hnl hna
  obtain ⟨w₁, hw₁⟩ := hnl
  obtain ⟨w₂, hw₂⟩ := hna
  have hcontD : ContinuousOn (fderiv ℝ f) D := hf.continuousOn_fderiv_of_isOpen hD le_rfl
  set g₁ : E → F := fun s => fderiv ℝ f s (I • w₁) - I • fderiv ℝ f s w₁
  set g₂ : E → F := fun s => fderiv ℝ f s (I • w₂) + I • fderiv ℝ f s w₂
  have hg₁ : ContinuousOn g₁ D :=
    (hcontD.clm_apply continuousOn_const).sub ((hcontD.clm_apply continuousOn_const).const_smul I)
  have hg₂ : ContinuousOn g₂ D :=
    (hcontD.clm_apply continuousOn_const).add ((hcontD.clm_apply continuousOn_const).const_smul I)
  set U := (D ∩ g₁ ⁻¹' {0}ᶜ) ∩ g₂ ⁻¹' {0}ᶜ with hU
  have hUo : IsOpen U :=
    (hg₂.mono inter_subset_left).isOpen_inter_preimage
      (hg₁.isOpen_inter_preimage hD isOpen_compl_singleton) isOpen_compl_singleton
  have hpU : p ∈ U :=
    ⟨⟨hpD, fun h0 => hw₁ (sub_eq_zero.mp h0)⟩, fun h0 => hw₂ (eq_neg_of_add_eq_zero_left h0)⟩
  obtain ⟨s, hsU, hsS⟩ := mem_closure_iff.mp (hS hpD) U hUo hpU
  rcases h s ⟨hsS, hsU.1.1⟩ with hl | ha
  · exact hsU.1.2 (sub_eq_zero.mpr (hl w₁))
  · exact hsU.2 (by
      show fderiv ℝ f s (I • w₂) + I • fderiv ℝ f s w₂ = 0
      rw [ha w₂, neg_add_cancel])

/-- **Lemma 9** of the paper (scalar-valued case of Corollary 10). -/
theorem lemma9 (hR : RadoTheorem) {D : Set E} (hD : IsOpen D) (hDc : IsPreconnected D)
    {f : E → ℂ} (hf : ContDiffOn ℝ 1 f D)
    (h : ∀ p ∈ D, IsCLinear (fderiv ℝ f p) ∨ IsAntiCLinear (fderiv ℝ f p)) :
    (∀ p ∈ D, IsCLinear (fderiv ℝ f p)) ∨ (∀ p ∈ D, IsAntiCLinear (fderiv ℝ f p)) :=
  corollary10 hR hD hDc hf h

end SeveralVariables

/-- A `C¹` map whose real derivative is `ℂ`-linear on an open set is holomorphic there. -/
theorem differentiableOn_of_isCLinear {D : Set E} (hD : IsOpen D) {f : E → F}
    (hf : ContDiffOn ℝ 1 f D) (h : ∀ p ∈ D, IsCLinear (fderiv ℝ f p)) :
    DifferentiableOn ℂ f D := fun p hp =>
  (differentiableAt_complex_of_isCLinear
    ((hf.differentiableOn one_ne_zero p hp).differentiableAt (hD.mem_nhds hp))
    (h p hp)).differentiableWithinAt

end ChavanRigidity
