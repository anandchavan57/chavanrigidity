/-
Formalization of A. Chavan, "Rigidity of Kobayashi isometries of a class of 2-dimensional
Lempert manifolds", Arch. Math. 127 (2026), 71–81.  Section 2: definitions.
-/
import ChavanRigidity.Basic
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Invariant distances and metrics, Lempert domains, Carathéodory universal sets

Definitions from Section 2 of the paper, for domains `D` in a complex normed space `E`
(the paper works with complex manifolds; Theorem 2 is formalized for domains, see
`ChavanRigidity.MainTheorem`).

* `poincareDist`, `poincareMetric`: the Poincaré distance `ρ` and metric `γ_𝔻` of the disc.
* `caratheodoryDist`, `lempertFunction`, `kobayashiDist`: `c_D`, `l_D`, `k_D`.
* `kobayashiMetric`, `caratheodoryMetric`: `κ_D`, `γ_D`.
* `IsTaut`, `IsLempertDomain`.
* `IsInfCaratheodoryUniversalSet`: a finite family `𝓕 ⊂ O(D, 𝔻)` with
  `γ_D(p; X) = sup_{F ∈ 𝓕} γ_𝔻(F(p); F'(p)X)`; `IsMinimalInfCaratheodoryUniversalSet`.
* `IsKobayashiMetricIsometry`, `IsAntiholomorphicOn`.

As usual in Lean, `sSup`/`sInf` of sets of reals that are empty or unbounded take junk values;
none of the proofs depend on these values (the main theorem only uses the identities that the
Lempert property and the universal set provide).
-/

open Complex ComplexConjugate Set Filter Topology

namespace ChavanRigidity

/-- The unit disc `𝔻 ⊂ ℂ`. -/
noncomputable abbrev unitDisc : Set ℂ := Metric.ball 0 1

/-- The Poincaré distance on the unit disc, `ρ(z, w) = artanh |(z - w)/(1 - w̄ z)|`. -/
noncomputable def poincareDist (z w : ℂ) : ℝ := Real.artanh ‖(z - w) / (1 - conj w * z)‖

/-- The Poincaré metric of the unit disc, `γ_𝔻(z; v) = |v| / (1 - |z|²)`. -/
noncomputable def poincareMetric (z v : ℂ) : ℝ := ‖v‖ / (1 - ‖z‖ ^ 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `f ∈ O(𝔻, D)`. -/
def IsHolomorphicDisc (D : Set E) (f : ℂ → E) : Prop :=
  DifferentiableOn ℂ f unitDisc ∧ MapsTo f unitDisc D

/-- `F ∈ O(D, 𝔻)`. -/
def IsHolomorphicToDisc (D : Set E) (F : E → ℂ) : Prop :=
  DifferentiableOn ℂ F D ∧ MapsTo F D unitDisc

/-- The Carathéodory pseudodistance `c_D(z, w) = sup {ρ(F z, F w) : F ∈ O(D, 𝔻)}`. -/
noncomputable def caratheodoryDist (D : Set E) (z w : E) : ℝ :=
  sSup {r | ∃ F, IsHolomorphicToDisc D F ∧ r = poincareDist (F z) (F w)}

/-- The Lempert function
`l_D(z, w) = inf {ρ(σ, ζ) : f(σ) = z, f(ζ) = w, f ∈ O(𝔻, D)}`. -/
noncomputable def lempertFunction (D : Set E) (z w : E) : ℝ :=
  sInf {r | ∃ f, IsHolomorphicDisc D f ∧
    ∃ σ ∈ unitDisc, ∃ ζ ∈ unitDisc, f σ = z ∧ f ζ = w ∧ r = poincareDist σ ζ}

/-- `d` is a pseudodistance on `D`. -/
structure IsPseudodistanceOn (D : Set E) (d : E → E → ℝ) : Prop where
  refl : ∀ x ∈ D, d x x = 0
  symm : ∀ x ∈ D, ∀ y ∈ D, d x y = d y x
  triangle : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, d x z ≤ d x y + d y z

/-- The Kobayashi pseudodistance: the largest pseudodistance not greater than the Lempert
function. -/
noncomputable def kobayashiDist (D : Set E) (z w : E) : ℝ :=
  sSup {r | ∃ d, IsPseudodistanceOn D d ∧ (∀ x ∈ D, ∀ y ∈ D, d x y ≤ lempertFunction D x y) ∧
    r = d z w}

/-- The Kobayashi pseudometric
`κ_D(p; X) = inf {|α| : α f'(0) = X, f ∈ O(𝔻, D), f(0) = p}`. -/
noncomputable def kobayashiMetric (D : Set E) (p X : E) : ℝ :=
  sInf {r | ∃ (f : ℂ → E) (α : ℂ), IsHolomorphicDisc D f ∧ f 0 = p ∧ α • deriv f 0 = X ∧
    r = ‖α‖}

/-- The Carathéodory pseudometric
`γ_D(p; X) = sup {|F'(p)X| : F ∈ O(D, 𝔻), F(p) = 0}`. -/
noncomputable def caratheodoryMetric (D : Set E) (p X : E) : ℝ :=
  sSup {r | ∃ F, IsHolomorphicToDisc D F ∧ F p = 0 ∧ r = ‖fderiv ℂ F p X‖}

/-- Tautness: every sequence in `O(𝔻, D)` has a subsequence converging locally uniformly in
`O(𝔻, D)` or diverging compactly. -/
def IsTaut (D : Set E) : Prop :=
  ∀ f : ℕ → ℂ → E, (∀ n, IsHolomorphicDisc D (f n)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ g, IsHolomorphicDisc D g ∧
          TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop unitDisc) ∨
        (∀ K ⊆ unitDisc, IsCompact K → ∀ L ⊆ D, IsCompact L →
          ∀ᶠ n in atTop, ∀ z ∈ K, f (φ n) z ∉ L))

/-- A **Lempert domain** ([15], Section 2.1): a taut domain on which the conclusion of
Lempert's theorem holds, `l_D = k_D = c_D` and `κ_D = γ_D`. -/
structure IsLempertDomain (D : Set E) : Prop where
  isOpen : IsOpen D
  isConnected : IsConnected D
  taut : IsTaut D
  lempert_eq_kobayashi : ∀ z ∈ D, ∀ w ∈ D, lempertFunction D z w = kobayashiDist D z w
  kobayashi_eq_caratheodory : ∀ z ∈ D, ∀ w ∈ D, kobayashiDist D z w = caratheodoryDist D z w
  kobayashiMetric_eq : ∀ p ∈ D, ∀ X, kobayashiMetric D p X = caratheodoryMetric D p X

/-- A finite **(infinitesimal) Carathéodory universal set**: `𝓕 ⊂ O(D, 𝔻)` with
`γ_D(p; X) = sup_{F ∈ 𝓕} γ_𝔻(F(p); F'(p) X)` for all `p ∈ D`, `X`. -/
structure IsInfCaratheodoryUniversalSet (D : Set E) (𝓕 : Finset (E → ℂ)) : Prop where
  holo : ∀ F ∈ 𝓕, IsHolomorphicToDisc D F
  formula : ∀ p ∈ D, ∀ X,
    caratheodoryMetric D p X = ⨆ F : 𝓕, poincareMetric ((F : E → ℂ) p) (fderiv ℂ (F : E → ℂ) p X)

/-- A **minimal** (infinitesimal) Carathéodory universal set: no proper subfamily is a
universal set. (In the paper, "the Carathéodory universal set" always means a minimal one.) -/
def IsMinimalInfCaratheodoryUniversalSet (D : Set E) (𝓕 : Finset (E → ℂ)) : Prop :=
  IsInfCaratheodoryUniversalSet D 𝓕 ∧ ∀ 𝓖 ⊂ 𝓕, ¬ IsInfCaratheodoryUniversalSet D 𝓖

/-- **Minimality at a point** `p`: no element `G ∈ 𝓕` can be omitted from the formula
`sup_{F ∈ 𝓕} γ_𝔻(F(p); F'(p) X)` at `p`, i.e. for each `G ∈ 𝓕` there is a direction `X` in
which `G` is strictly needed.

The proof of Theorem 2 in the paper uses this at every point `p` ("the boundaries of the
indicatrix … have at least three affine faces"), i.e. that `k ≥ 3` is the minimal number of
functionals defining the indicatrix `I_M(p)` as in Lemma 7. -/
def IsMinimalAt (𝓕 : Finset (E → ℂ)) (p : E) : Prop :=
  ∀ G ∈ 𝓕, ∃ X, ∀ H ∈ 𝓕, H ≠ G →
    poincareMetric (H p) (fderiv ℂ H p X) < poincareMetric (G p) (fderiv ℂ G p X)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- A `C¹` **Kobayashi metric isometry** `F : M → N`: `κ_N(F(p); F'(p) X) = κ_M(p; X)`, where
`F'(p)` is the real Fréchet derivative. -/
structure IsKobayashiMetricIsometry (M : Set E) (N : Set E') (F : E → E') : Prop where
  contDiffOn : ContDiffOn ℝ 1 F M
  mapsTo : MapsTo F M N
  isometry : ∀ p ∈ M, ∀ X, kobayashiMetric N (F p) (fderiv ℝ F p X) = kobayashiMetric M p X

/-- `F` is **antiholomorphic** on `M`: it is real differentiable and its real derivative is
anti-`ℂ`-linear at every point (for maps into `ℂⁿ`: `F̄` is holomorphic). -/
def IsAntiholomorphicOn (F : E → E') (M : Set E) : Prop :=
  ∀ p ∈ M, DifferentiableAt ℝ F p ∧ IsAntiCLinear (fderiv ℝ F p)

end ChavanRigidity
