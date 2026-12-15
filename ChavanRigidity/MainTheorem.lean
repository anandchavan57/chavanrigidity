/-
Formalization of A. Chavan, "Rigidity of Kobayashi isometries of a class of 2-dimensional
Lempert manifolds", Arch. Math. 127 (2026), 71–81.  Theorem 2 and Corollary 3.
-/
import ChavanRigidity.Faces
import ChavanRigidity.Rado
import ChavanRigidity.InvariantMetrics

/-!
# Theorem 2 and Corollary 3

**Theorem 2.** Let `M, N` be 2-dimensional Lempert manifolds whose Carathéodory universal
sets are finite with at least three elements. Then every `C¹` Kobayashi metric isometry
`F : M → N` is holomorphic or antiholomorphic.

We formalize Theorem 2 for domains `M ⊂ E`, `N ⊂ E'` in 2-dimensional complex normed spaces
(e.g. `ℂ²`), with the following explicit hypotheses:

* `hR : RadoTheorem` — Radó's theorem in one variable (not in Mathlib; see
  `ChavanRigidity.Rado`);
* `hmin : ∀ p ∈ M, IsMinimalAt 𝓕 p` — at every point, no element of the universal set can be
  omitted from the formula for the Kobayashi metric. The proof in the paper uses this when it
  asserts that, at every point, the boundary of the indicatrix has at least three faces;
  it is not derived there from the (global) minimality of the universal set.

`theorem2_general` proves a stronger statement: only `κ = γ` (not the full Lempert property)
is used, no lower bound on the size of `N`'s universal set is needed, and pointwise minimality
is only required on a dense subset of `M`. `theorem2` is the statement with the paper's
hypotheses.

## Proof (as in the paper)

At `p ∈ M`, `κ_M(p; X) = maxᵢ |Lᵢ(X)|` with `Lᵢ = Fᵢ'(p)/(1 - |Fᵢ(p)|²)` (formula (*)), and
likewise at `F(p) ∈ N`. Since `F'(p)` is an isometry for these norms, by the faces argument
(Lemma 7) and Lemma 6 it is `ℂ`-linear or anti-`ℂ`-linear
(`isCLinear_or_isAntiCLinear_of_maxNorm`). Corollary 10 then makes `F` holomorphic or
antiholomorphic.
-/

open Complex ComplexConjugate Module Set

namespace ChavanRigidity

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- The functionals `L_F = F'(p) / (1 - |F(p)|²)`, `F ∈ 𝓕`, of formula (*). -/
noncomputable def universalFunctionals (𝓕 : Finset (E → ℂ)) (p : E) : 𝓕 → (E →ₗ[ℂ] ℂ) :=
  fun F => (((1 - ‖(F : E → ℂ) p‖ ^ 2)⁻¹ : ℝ) : ℂ) • (fderiv ℂ (F : E → ℂ) p : E →ₗ[ℂ] ℂ)

theorem norm_universalFunctionals {D : Set E} {𝓕 : Finset (E → ℂ)}
    (h𝓕 : ∀ F ∈ 𝓕, IsHolomorphicToDisc D F) {p : E} (hp : p ∈ D) (F : 𝓕) (X : E) :
    ‖universalFunctionals 𝓕 p F X‖ =
      poincareMetric ((F : E → ℂ) p) (fderiv ℂ (F : E → ℂ) p X) := by
  have hF : (F : E → ℂ) p ∈ unitDisc := (h𝓕 F F.2).2 hp
  have hlt : ‖(F : E → ℂ) p‖ < 1 := by simpa using hF
  have hpos : 0 < 1 - ‖(F : E → ℂ) p‖ ^ 2 := by nlinarith [norm_nonneg ((F : E → ℂ) p)]
  simp only [universalFunctionals, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    poincareMetric]
  rw [div_eq_inv_mul]

/-- **Formula (*)**: on a domain with `κ = γ` and a finite universal set `𝓕`,
`κ(p; X) = max_{F ∈ 𝓕} |F'(p) X| / (1 - |F(p)|²)`. -/
theorem kobayashiMetric_eq_maxNorm {D : Set E}
    (hDl : ∀ p ∈ D, ∀ X, kobayashiMetric D p X = caratheodoryMetric D p X)
    {𝓕 : Finset (E → ℂ)} (h𝓕 : IsInfCaratheodoryUniversalSet D 𝓕) {p : E} (hp : p ∈ D)
    (X : E) : kobayashiMetric D p X = maxNorm (universalFunctionals 𝓕 p) X := by
  rw [hDl p hp X, h𝓕.formula p hp X, maxNorm]
  exact iSup_congr fun F => (norm_universalFunctionals h𝓕.holo hp F X).symm

/-- **Pointwise step of Theorem 2**: the real derivative of a Kobayashi metric isometry is
`ℂ`-linear or anti-`ℂ`-linear at every point where the universal set is minimal. -/
theorem isCLinear_or_isAntiCLinear_fderiv (hE : finrank ℂ E = 2) (hE' : finrank ℂ E' = 2)
    {M : Set E} {N : Set E'}
    (hMl : ∀ p ∈ M, ∀ X, kobayashiMetric M p X = caratheodoryMetric M p X)
    (hNl : ∀ p ∈ N, ∀ X, kobayashiMetric N p X = caratheodoryMetric N p X)
    {𝓕 : Finset (E → ℂ)} {𝓖 : Finset (E' → ℂ)} (h𝓕 : IsInfCaratheodoryUniversalSet M 𝓕)
    (h𝓖 : IsInfCaratheodoryUniversalSet N 𝓖) (h3 : 3 ≤ 𝓕.card)
    {F : E → E'} (hF : IsKobayashiMetricIsometry M N F) {p : E} (hp : p ∈ M)
    (hmin : IsMinimalAt 𝓕 p) :
    IsCLinear (fderiv ℝ F p) ∨ IsAntiCLinear (fderiv ℝ F p) := by
  set ℓ := universalFunctionals 𝓕 p with hℓ
  set m := universalFunctionals 𝓖 (F p) with hm
  have hFp : F p ∈ N := hF.mapsTo hp
  have hT : ∀ X, maxNorm m (fderiv ℝ F p X) = maxNorm ℓ X := by
    intro X
    rw [← kobayashiMetric_eq_maxNorm hNl h𝓖 hFp, ← kobayashiMetric_eq_maxNorm hMl h𝓕 hp,
      hF.isometry p hp X]
  obtain ⟨G₁, hG₁, G₂, hG₂, G₃, hG₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < 𝓕.card)
  have hirr : ∀ G (hG : G ∈ 𝓕), IsIrredundant ℓ ⟨G, hG⟩ := by
    intro G hG
    obtain ⟨X, hX⟩ := hmin G hG
    have hX' : ∀ j ≠ (⟨G, hG⟩ : 𝓕), ‖ℓ j X‖ < ‖ℓ ⟨G, hG⟩ X‖ := by
      rintro ⟨H, hH⟩ hne
      rw [hℓ, norm_universalFunctionals h𝓕.holo hp, norm_universalFunctionals h𝓕.holo hp]
      exact hX H hH fun h => hne (Subtype.ext h)
    obtain ⟨H, hH, hHG⟩ : ∃ H ∈ 𝓕, H ≠ G := by
      by_contra hcon
      push Not at hcon
      have hsub : 𝓕 ⊆ {G} := fun H hH => Finset.mem_singleton.mpr (hcon H hH)
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
    have hpos : 0 < ‖ℓ ⟨G, hG⟩ X‖ :=
      lt_of_le_of_lt (norm_nonneg _) (hX' ⟨H, hH⟩ fun h => hHG (congrArg Subtype.val h))
    exact isIrredundant_of_strict hpos hX'
  exact isCLinear_or_isAntiCLinear_of_maxNorm hE hE' ℓ m
    (i₁ := ⟨G₁, hG₁⟩) (i₂ := ⟨G₂, hG₂⟩) (i₃ := ⟨G₃, hG₃⟩)
    (fun h => h12 (congrArg Subtype.val h)) (fun h => h13 (congrArg Subtype.val h))
    (fun h => h23 (congrArg Subtype.val h)) (hirr G₁ hG₁) (hirr G₂ hG₂) (hirr G₃ hG₃)
    (T := (fderiv ℝ F p : E →ₗ[ℝ] E')) hT

/-- **Theorem 2, general form.** Let `M ⊂ E`, `N ⊂ E'` be domains in 2-dimensional complex
normed spaces with `κ = γ`, having finite (infinitesimal) Carathéodory universal sets `𝓕, 𝓖`,
`#𝓕 ≥ 3`, with `𝓕` minimal at each point of a dense subset `S` of `M`. Then every `C¹`
Kobayashi metric isometry `F : M → N` is holomorphic or antiholomorphic. -/
theorem theorem2_general (hR : RadoTheorem) (hE : finrank ℂ E = 2) (hE' : finrank ℂ E' = 2)
    {M : Set E} {N : Set E'} (hMo : IsOpen M) (hMc : IsPreconnected M)
    (hMl : ∀ p ∈ M, ∀ X, kobayashiMetric M p X = caratheodoryMetric M p X)
    (hNl : ∀ p ∈ N, ∀ X, kobayashiMetric N p X = caratheodoryMetric N p X)
    {𝓕 : Finset (E → ℂ)} {𝓖 : Finset (E' → ℂ)} (h𝓕 : IsInfCaratheodoryUniversalSet M 𝓕)
    (h𝓖 : IsInfCaratheodoryUniversalSet N 𝓖) (h3 : 3 ≤ 𝓕.card)
    {S : Set E} (hS : M ⊆ closure S) (hmin : ∀ p ∈ S ∩ M, IsMinimalAt 𝓕 p)
    {F : E → E'} (hF : IsKobayashiMetricIsometry M N F) :
    DifferentiableOn ℂ F M ∨ IsAntiholomorphicOn F M := by
  have : FiniteDimensional ℂ E' := Module.finite_of_finrank_pos (by omega)
  have hpt : ∀ p ∈ S ∩ M, IsCLinear (fderiv ℝ F p) ∨ IsAntiCLinear (fderiv ℝ F p) :=
    fun p hp => isCLinear_or_isAntiCLinear_fderiv hE hE' hMl hNl h𝓕 h𝓖 h3 hF hp.2 (hmin p hp)
  rcases corollary10_of_dense hR hMo hMc hF.contDiffOn hS hpt with hl | ha
  · exact Or.inl (differentiableOn_of_isCLinear hMo hF.contDiffOn hl)
  · exact Or.inr fun p hp =>
      ⟨(hF.contDiffOn.differentiableOn one_ne_zero p hp).differentiableAt (hMo.mem_nhds hp),
        ha p hp⟩

/-- **Theorem 2** (for domains in 2-dimensional complex normed spaces such as `ℂ²`), with the
hypotheses of the paper plus Radó's theorem `hR` and pointwise minimality `hmin` of the
universal set (see the module docstring). The hypotheses `_h𝓖3` and the minimality of `𝓖`
are not needed. -/
theorem theorem2 (hR : RadoTheorem) (hE : finrank ℂ E = 2) (hE' : finrank ℂ E' = 2)
    {M : Set E} {N : Set E'} (hM : IsLempertDomain M) (hN : IsLempertDomain N)
    {𝓕 : Finset (E → ℂ)} {𝓖 : Finset (E' → ℂ)}
    (h𝓕 : IsMinimalInfCaratheodoryUniversalSet M 𝓕)
    (h𝓖 : IsMinimalInfCaratheodoryUniversalSet N 𝓖)
    (h𝓕3 : 3 ≤ 𝓕.card) (_h𝓖3 : 3 ≤ 𝓖.card)
    (hmin : ∀ p ∈ M, IsMinimalAt 𝓕 p)
    {F : E → E'} (hF : IsKobayashiMetricIsometry M N F) :
    DifferentiableOn ℂ F M ∨ IsAntiholomorphicOn F M :=
  theorem2_general hR hE hE' hM.isOpen hM.isConnected.isPreconnected hM.kobayashiMetric_eq
    hN.kobayashiMetric_eq h𝓕.1 h𝓖.1 h𝓕3 subset_closure (fun p hp => hmin p hp.2) hF

/-! ## Corollary 3: the domains `D_{a,b}` -/

/-- `D_{a,b} = {z ∈ 𝔻² : |a z₁ + b z₂ - z₁ z₂| < |b̄ z₁ + ā z₂ - 1|}`. -/
def Dab (a b : ℂ) : Set (ℂ × ℂ) :=
  {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 ∧
    ‖a * z.1 + b * z.2 - z.1 * z.2‖ < ‖conj b * z.1 + conj a * z.2 - 1‖}

/-- `|a|, |b|, 1` are the sides of a triangle. -/
def SatisfiesTriangle (a b : ℂ) : Prop :=
  ‖a‖ < ‖b‖ + 1 ∧ ‖b‖ < ‖a‖ + 1 ∧ 1 < ‖a‖ + ‖b‖

/-- `F₃(z) = (a z₁ + b z₂ - z₁ z₂) / (b̄ z₁ + ā z₂ - 1)`. (The paper prints the denominator
as `b̄ z₂ + ā z₁ - 1` in Section 1.2; solving the equation of `𝓜_(a,b,1)` for `z₃` gives
`b̄ z₁ + ā z₂ - 1`, matching the definition of `D_{a,b}`.) -/
noncomputable def Dab.F₃ (a b : ℂ) (z : ℂ × ℂ) : ℂ :=
  (a * z.1 + b * z.2 - z.1 * z.2) / (conj b * z.1 + conj a * z.2 - 1)

/-- The family `{z₁, z₂, F₃}`. -/
noncomputable def Dab.universalSet (a b : ℂ) : Finset (ℂ × ℂ → ℂ) := by
  classical exact {Prod.fst, Prod.snd, Dab.F₃ a b}

/-- The results of Kosiński–Zwonek [11] on `D_{a,b}` that Corollary 3 relies on. They are
not formalized here and enter Corollary 3 as a hypothesis. -/
structure KosinskiZwonekFacts (a b : ℂ) : Prop where
  lempert : IsLempertDomain (Dab a b)
  universal : IsMinimalInfCaratheodoryUniversalSet (Dab a b) (Dab.universalSet a b)
  card : (Dab.universalSet a b).card = 3

theorem finrank_complex_prod : finrank ℂ (ℂ × ℂ) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

/-- **Corollary 3**, conditional on the results of [11] (`KosinskiZwonekFacts`), Radó's
theorem, and pointwise minimality of `{z₁, z₂, F₃}` on `D_{a,b}`. -/
theorem corollary3 (hR : RadoTheorem) {a b c d : ℂ} (_hab : SatisfiesTriangle a b)
    (_hcd : SatisfiesTriangle c d) (hKZab : KosinskiZwonekFacts a b)
    (hKZcd : KosinskiZwonekFacts c d)
    (hmin : ∀ p ∈ Dab a b, IsMinimalAt (Dab.universalSet a b) p)
    {f : ℂ × ℂ → ℂ × ℂ} (hf : IsKobayashiMetricIsometry (Dab a b) (Dab c d) f) :
    DifferentiableOn ℂ f (Dab a b) ∨ IsAntiholomorphicOn f (Dab a b) :=
  theorem2 hR finrank_complex_prod finrank_complex_prod hKZab.lempert hKZcd.lempert
    hKZab.universal hKZcd.universal hKZab.card.ge hKZcd.card.ge hmin hf

end ChavanRigidity
