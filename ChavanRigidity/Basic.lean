/-
Formalization of A. Chavan, "Rigidity of Kobayashi isometries of a class of 2-dimensional
Lempert manifolds", Arch. Math. 127 (2026), 71–81.  Basic notions.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Complex-linear and anti-complex-linear real-linear maps

In the paper an `ℝ`-linear map `T : ℂⁿ → ℂᵐ` is `ℂ`-linear iff `[T][J] = [J][T]` and
anti-`ℂ`-linear iff `[T][J] = -[J][T]`, where `J` is multiplication by `i`.
We phrase both conditions directly in terms of multiplication by `i`.

Throughout, a complex vector space `V` is also given a real structure `[Module ℝ V]`
compatible with it (`[IsScalarTower ℝ ℂ V]`); for complex normed spaces this is the
standard real structure `NormedSpace.complexToReal`.
-/

open Complex ComplexConjugate

namespace ChavanRigidity

section Defs

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- `T` commutes with multiplication by `i` (`[T][J] = [J][T]`): for `ℝ`-linear `T`, this
means that `T` is `ℂ`-linear. -/
def IsCLinear (T : V → W) : Prop := ∀ x, T (I • x) = I • T x

/-- `T` anticommutes with multiplication by `i` (`[T][J] = -[J][T]`): for `ℝ`-linear `T`,
this means that `T` is anti-`ℂ`-linear (conjugate linear). -/
def IsAntiCLinear (T : V → W) : Prop := ∀ x, T (I • x) = -(I • T x)

/-- `T` is `ℂ`-linear on the set `L` or anti-`ℂ`-linear on the set `L`. -/
def IsCOrAntiCLinearOn (T : V → W) (L : Set V) : Prop :=
  (∀ x ∈ L, T (I • x) = I • T x) ∨ (∀ x ∈ L, T (I • x) = -(I • T x))

theorem IsCOrAntiCLinearOn.mono {T : V → W} {L L' : Set V} (h : IsCOrAntiCLinearOn T L')
    (hL : L ⊆ L') : IsCOrAntiCLinearOn T L := by
  rcases h with h | h
  · exact Or.inl fun x hx => h x (hL hx)
  · exact Or.inr fun x hx => h x (hL hx)

end Defs

section RealStructure

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

theorem ofReal_smul_eq (r : ℝ) (x : V) : (r : ℂ) • x = r • x := by
  rw [← algebraMap_smul ℂ r x]
  rfl

theorem smul_eq_re_im (c : ℂ) (x : V) : c • x = c.re • x + c.im • (I • x) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, ofReal_smul_eq, ofReal_smul_eq]

theorem I_smul_real_smul (r : ℝ) (x : V) : I • (r • x) = r • (I • x) := by
  rw [← ofReal_smul_eq, ← ofReal_smul_eq, smul_smul, smul_smul, mul_comm]

theorem IsCLinear.map_smul {T : V →ₗ[ℝ] W} (hT : IsCLinear T) (c : ℂ) (x : V) :
    T (c • x) = c • T x := by
  rw [smul_eq_re_im c x, smul_eq_re_im c (T x), map_add, _root_.map_smul, _root_.map_smul, hT x]

theorem IsAntiCLinear.map_smul {T : V →ₗ[ℝ] W} (hT : IsAntiCLinear T) (c : ℂ) (x : V) :
    T (c • x) = conj c • T x := by
  rw [smul_eq_re_im c x, smul_eq_re_im (conj c) (T x), map_add, _root_.map_smul,
    _root_.map_smul, hT x,
    Complex.conj_re, Complex.conj_im, neg_smul, smul_neg]

/-- A real-linear map commuting with `i`, viewed as a complex-linear map. -/
def IsCLinear.toCLinearMap {T : V →ₗ[ℝ] W} (hT : IsCLinear T) : V →ₗ[ℂ] W where
  toFun := T
  map_add' := T.map_add
  map_smul' := hT.map_smul

@[simp] theorem IsCLinear.toCLinearMap_apply {T : V →ₗ[ℝ] W} (hT : IsCLinear T) (x : V) :
    hT.toCLinearMap x = T x := rfl

/-- A complex number as a real linear combination of `1` and `I`. -/
theorem complex_eq_re_smul_add_im_smul (z : ℂ) : z = z.re • (1 : ℂ) + z.im • I := by
  apply Complex.ext <;> simp

/-- An `ℝ`-linear map on `ℂ` is `ℂ`-linear iff `T i = i T 1`. -/
theorem isCLinear_iff_of_complex (T : ℂ →ₗ[ℝ] W) : IsCLinear T ↔ T I = I • T 1 := by
  constructor
  · intro h
    simpa using h 1
  · intro h z
    have hz : I • z = (-z.im) • (1 : ℂ) + z.re • I := by
      apply Complex.ext <;> simp
    have hz' : T z = z.re • T 1 + z.im • T I := by
      conv_lhs => rw [complex_eq_re_smul_add_im_smul z]
      rw [map_add, map_smul, map_smul]
    rw [hz, hz', map_add, map_smul, map_smul, h]
    simp only [smul_add, smul_neg, I_smul_real_smul, smul_smul, I_mul_I, neg_smul, one_smul]
    abel

/-- An `ℝ`-linear map on `ℂ` is anti-`ℂ`-linear iff `T i = -i T 1`. -/
theorem isAntiCLinear_iff_of_complex (T : ℂ →ₗ[ℝ] W) : IsAntiCLinear T ↔ T I = -(I • T 1) := by
  constructor
  · intro h
    simpa using h 1
  · intro h z
    have hz : I • z = (-z.im) • (1 : ℂ) + z.re • I := by
      apply Complex.ext <;> simp
    have hz' : T z = z.re • T 1 + z.im • T I := by
      conv_lhs => rw [complex_eq_re_smul_add_im_smul z]
      rw [map_add, map_smul, map_smul]
    rw [hz, hz', map_add, map_smul, map_smul, h]
    simp only [smul_add, smul_neg, I_smul_real_smul, smul_smul, I_mul_I, neg_smul, one_smul,
      neg_neg]
    abel

end RealStructure

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A continuous real-linear map commuting with `i`, viewed as a continuous complex-linear
map. -/
def IsCLinear.toCLM {T : E →L[ℝ] F} (hT : IsCLinear T) : E →L[ℂ] F where
  toFun := T
  map_add' := T.map_add
  map_smul' := IsCLinear.map_smul (T := (T : E →ₗ[ℝ] F)) hT
  cont := T.continuous

@[simp] theorem IsCLinear.toCLM_apply {T : E →L[ℝ] F} (hT : IsCLinear T) (x : E) :
    hT.toCLM x = T x := rfl

theorem IsCLinear.restrictScalars_toCLM {T : E →L[ℝ] F} (hT : IsCLinear T) :
    hT.toCLM.restrictScalars ℝ = T := by
  ext x; rfl

/-- If the real Fréchet derivative of `f` at `x` commutes with `i`, then `f` is complex
differentiable at `x`. -/
theorem hasFDerivAt_complex_of_isCLinear {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x)
    (h : IsCLinear (fderiv ℝ f x)) : HasFDerivAt f h.toCLM x :=
  hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt h.restrictScalars_toCLM

theorem differentiableAt_complex_of_isCLinear {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x)
    (h : IsCLinear (fderiv ℝ f x)) : DifferentiableAt ℂ f x :=
  (hasFDerivAt_complex_of_isCLinear hf h).differentiableAt

end Normed

end ChavanRigidity
