/-
Formalization of A. Chavan, "Rigidity of Kobayashi isometries of a class of 2-dimensional
Lempert manifolds", Arch. Math. 127 (2026), 71–81.  Lemma 5.
-/
import ChavanRigidity.Basic

/-!
# Lemma 5: real-linear maps of `ℂ` sending a circle to a circle

**Lemma 5.** If `A : ℂ → ℂ` is `ℝ`-linear and `A(∂D_{r₁}) ⊆ ∂D_{r₂}` (`r₁, r₂ > 0`), then
`A z = (r₂/r₁) ω z` or `A z = (r₂/r₁) ω z̄` for a unimodular constant `ω`.

(The paper assumes `A(∂D_{r₁}) = ∂D_{r₂}`; only the inclusion is used.)

The proof here differs slightly from the paper's (which expands `|a z + b z̄|²`): we use that
`|A 1| = |A i| = c` and `|A 1 + A i| = c√2`, which forces `A i = ± i A 1`.
-/

open Complex ComplexConjugate

namespace ChavanRigidity

/-- Core of Lemma 5: an `ℝ`-linear map of `ℂ` multiplying all moduli by `c > 0` is
`z ↦ A(1) z` or `z ↦ A(1) z̄`. -/
theorem eq_mul_or_eq_mul_conj_of_norm_eq {A : ℂ →ₗ[ℝ] ℂ} {c : ℝ} (hc : 0 < c)
    (hA : ∀ z, ‖A z‖ = c * ‖z‖) :
    (∀ z, A z = A 1 * z) ∨ (∀ z, A z = A 1 * conj z) := by
  set u := A 1 with hu_def
  set w := A I with hw_def
  have hu : ‖u‖ = c := by simpa using hA 1
  have hw : ‖w‖ = c := by simpa using hA I
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; linarith
  -- `‖u + w‖ = c ‖1 + i‖`
  have huw : ‖u + w‖ = c * ‖1 + I‖ := by
    have := hA (1 + I)
    rwa [map_add] at this
  set q := w / u with hq_def
  have hwq : w = q * u := by rw [hq_def, div_mul_cancel₀ _ hu0]
  have hq : ‖q‖ = 1 := by rw [hq_def, norm_div, hw, hu, div_self hc.ne']
  have h1q : ‖1 + q‖ = ‖1 + I‖ := by
    have h' : u + w = u * (1 + q) := by rw [hwq]; ring
    rw [h', norm_mul, hu] at huw
    exact mul_left_cancel₀ hc.ne' huw
  -- Compute with real and imaginary parts.
  have hq2 : q.re * q.re + q.im * q.im = 1 := by
    have : Complex.normSq q = 1 := by
      rw [Complex.normSq_eq_norm_sq, hq]; norm_num
    simpa [Complex.normSq_apply] using this
  have h1q2 : (1 + q.re) * (1 + q.re) + q.im * q.im = 2 := by
    have h' : Complex.normSq (1 + q) = Complex.normSq (1 + I) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h1q]
    simp [Complex.normSq_apply] at h'
    linarith
  have hre : q.re = 0 := by nlinarith
  have him : q.im = 1 ∨ q.im = -1 := by
    have : q.im * q.im = 1 := by rw [hre] at hq2; linarith
    have h' : (q.im - 1) * (q.im + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h' with h | h
    · left; linarith
    · right; linarith
  -- `A z = re z • u + im z • w`.
  have hdecomp : ∀ z : ℂ, A z = z.re • u + z.im • w := by
    intro z
    conv_lhs => rw [complex_eq_re_smul_add_im_smul z]
    rw [map_add, map_smul, map_smul]
  rcases him with him | him
  · -- `q = i`
    have hqI : q = I := Complex.ext (by simp [hre]) (by simp [him])
    left
    intro z
    rw [hdecomp, hwq, hqI, Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im z]
    ring
  · -- `q = -i`
    have hqI : q = -I := Complex.ext (by simp [hre]) (by simp [him])
    right
    intro z
    rw [hdecomp, hwq, hqI, Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im z]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

/-- **Lemma 5** of the paper. -/
theorem lemma5 (A : ℂ →ₗ[ℝ] ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hA : Set.MapsTo A (Metric.sphere 0 r₁) (Metric.sphere 0 r₂)) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      ((∀ z, A z = ((r₂ / r₁ : ℝ) : ℂ) * ω * z) ∨
        (∀ z, A z = ((r₂ / r₁ : ℝ) : ℂ) * ω * conj z)) := by
  have hc : 0 < r₂ / r₁ := div_pos hr₂ hr₁
  -- Homogeneity: `‖A z‖ = (r₂ / r₁) ‖z‖`.
  have hnorm : ∀ z, ‖A z‖ = r₂ / r₁ * ‖z‖ := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set s : ℝ := r₁ / ‖z‖ with hs
    have hs0 : 0 < s := div_pos hr₁ hz'
    have hmem : s • z ∈ Metric.sphere (0 : ℂ) r₁ := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hs0.le, hs,
        div_mul_cancel₀ _ hz'.ne']
    have h := hA hmem
    rw [mem_sphere_zero_iff_norm, map_smul, norm_smul, Real.norm_of_nonneg hs0.le, hs] at h
    field_simp at h ⊢
    linarith
  have hc' : (((r₂ / r₁ : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨A 1 / ((r₂ / r₁ : ℝ) : ℂ), ?_, ?_⟩
  · rw [norm_div, hnorm 1, Complex.norm_real, Real.norm_of_nonneg hc.le]
    simp [hc.ne']
  · have key : ((r₂ / r₁ : ℝ) : ℂ) * (A 1 / ((r₂ / r₁ : ℝ) : ℂ)) = A 1 := by
      field_simp
    rcases eq_mul_or_eq_mul_conj_of_norm_eq hc hnorm with h | h
    · left; intro z; rw [key, h]
    · right; intro z; rw [key, h]

end ChavanRigidity
