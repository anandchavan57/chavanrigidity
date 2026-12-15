# Lean 4 formalization of *Rigidity of Kobayashi isometries of a class of 2-dimensional Lempert manifolds*

A. Chavan, Arch. Math. 127 (2026), 71–81, https://doi.org/10.1007/s00013-026-02259-6

This is a Lean 4 + Mathlib formalization of the paper's results. Every result listed below is
proved in Lean with no `sorry` and no new axioms. Three things enter as explicit hypotheses
(see "What is assumed"): Radó's theorem and the results of [11] on `D_{a,b}`, which are
classical but not in Mathlib, and a pointwise minimality condition that the proof of Theorem 2
needs.

## Building

```
git clone <this repository>
cd ChavanRigidity
lake exe cache get   # download Mathlib's compiled files (a few minutes)
lake build
```

* Lean `v4.37.0-rc2` (`lean-toolchain`), installed automatically by `elan`
* Mathlib commit `81afe3a0946c01d15986110352287a067ed4f2e4` (`lakefile.toml`, `lake-manifest.json`)

## Verification

Every push is checked by GitHub Actions (`.github/workflows/ci.yml`):

1. **Build** with `leanprover/lean-action` (uses the Mathlib cache).
2. **Axiom audit**: `lake env lean AxiomCheck.lean` must report only `propext`,
   `Classical.choice` and `Quot.sound` for every main result. A `sorry` would show up here.
3. **Kernel replay**: `leanchecker` re-checks every compiled declaration of the project with
   Lean's kernel in a fresh process.

All three steps pass locally on the pinned versions.

## The main theorem in Lean

```lean
theorem theorem2 (hR : RadoTheorem) (hE : finrank ℂ E = 2) (hE' : finrank ℂ E' = 2)
    {M : Set E} {N : Set E'} (hM : IsLempertDomain M) (hN : IsLempertDomain N)
    {𝓕 : Finset (E → ℂ)} {𝓖 : Finset (E' → ℂ)}
    (h𝓕 : IsMinimalInfCaratheodoryUniversalSet M 𝓕)
    (h𝓖 : IsMinimalInfCaratheodoryUniversalSet N 𝓖)
    (h𝓕3 : 3 ≤ 𝓕.card) (_h𝓖3 : 3 ≤ 𝓖.card)
    (hmin : ∀ p ∈ M, IsMinimalAt 𝓕 p)
    {F : E → E'} (hF : IsKobayashiMetricIsometry M N F) :
    DifferentiableOn ℂ F M ∨ IsAntiholomorphicOn F M
```

## Paper → Lean

| Paper | Lean (namespace `ChavanRigidity`) | File |
|---|---|---|
| `[T][J] = ±[J][T]` (ℂ-linear / anti-ℂ-linear) | `IsCLinear`, `IsAntiCLinear` | `Basic.lean` |
| Lemma 5 | `lemma5` (core: `eq_mul_or_eq_mul_conj_of_norm_eq`) | `Lemma5.lean` |
| Lemma 6 | `lemma6`; general form `lemma6_abstract` | `Lemma6.lean` |
| Balanced domains, Minkowski functional | `balanced_of_isOpen`, `isCHomogeneous_gauge`, `gauge_pos_of_domain` | `Lemma6.lean` |
| Faces of the indicatrix, Lemma 7 | `flatDirectionsAt`, `flatDirections`, `lemma7`, `flatDirections_maxNorm_subset`, `flatDirections_image` | `Faces.lean` |
| Pointwise step of Theorem 2 ("`F'(p)` is (anti)ℂ-linear") | `isCLinear_or_isAntiCLinear_of_maxNorm` | `Faces.lean` |
| Theorem 8 (Radó) | `RadoTheorem` (hypothesis, one variable) and `RadoTheorem.vector` | `Rado.lean` |
| Lemma 9 | `lemma9` (and `lemma9_one_var`) | `Rado.lean` |
| Corollary 10 | `corollary10`; stronger `corollary10_of_dense` | `Rado.lean` |
| Section 2.1–2.2 definitions (`c_M, l_M, k_M, κ_M, γ_M`, tautness, Lempert manifolds, universal sets) | `caratheodoryDist`, `lempertFunction`, `kobayashiDist`, `kobayashiMetric`, `caratheodoryMetric`, `IsTaut`, `IsLempertDomain`, `IsInfCaratheodoryUniversalSet`, `IsMinimalInfCaratheodoryUniversalSet`, `IsKobayashiMetricIsometry` | `InvariantMetrics.lean` |
| Formula (*) | `kobayashiMetric_eq_maxNorm` | `MainTheorem.lean` |
| Theorem 2 | `theorem2`; stronger `theorem2_general` | `MainTheorem.lean` |
| Corollary 3, `D_{a,b}` | `corollary3`, `Dab`, `Dab.F₃` | `MainTheorem.lean` |

## What is assumed (explicit hypotheses, not axioms)

1. **Radó's theorem, one variable** (`hR : RadoTheorem`). This is a continuous function on an
   open set of ℂ that is holomorphic off its zero set is holomorphic. It is not in Mathlib.
   The paper uses the several-variable version. Mathlib also lacks the several-variable theory
   (holomorphic ⇒ analytic in ℂⁿ) that the paper's argument for Lemma 9 needs. So Corollary 10
   is proved differently: the paper's argument is run in **one** variable, using Mathlib's
   Cauchy theory and the identity theorem, and the several-variable case follows by restricting
   to complex lines. Only the one-variable scalar Radó theorem is assumed.
2. **The results of Kosiński–Zwonek [11] on `D_{a,b}`** (`KosinskiZwonekFacts a b`: `D_{a,b}`
   is a Lempert domain whose minimal universal set is `{z₁, z₂, F₃}`, with 3 elements). These
   are only used in Corollary 3.
3. **Pointwise minimality of the universal set** (`IsMinimalAt`, see the next section).

## Points that came up while formalizing

* **Pointwise minimality (needed by the proof of Theorem 2).** In the proof of Theorem 2 the
  paper says that at every point `p` the boundary of the indicatrix `I_M(p)` has at least three
  faces, i.e. three distinct complex lines. This needs every one of the ≥ 3 functions in the
  universal set to be actually needed at `p` (Lemma 7's assumption that `k ≥ 3` is minimal for
  `I_M(p)`). The universal set's minimality is global, though: it holds over all points
  together. I could not derive the pointwise statement from it. The formalization therefore
  states it as a hypothesis, `IsMinimalAt 𝓕 p`. In `theorem2_general` it is only needed on a
  **dense** subset of `M`, because Corollary 10 is proved in that stronger form. For `D_{a,b}`
  at the origin it follows from the triangle inequality (checked by hand, not in Lean). Either
  a proof that global minimality implies pointwise minimality (perhaps on a dense set), or a
  check for `D_{a,b}` at every point, would remove this hypothesis.
* **Typo in `F₃`.** §1.2 prints `F₃ = (az₁ + bz₂ − z₁z₂)/(b̄z₂ + āz₁ − 1)`. Solving the equation of
  `𝓜_(a,b,1)` for `z₃` gives the denominator `b̄z₁ + āz₂ − 1`, which matches the definition of
  `D_{a,b}` after Corollary 3. The Lean code uses the latter.
* **Typo in the proof of Lemma 6.** The last display should read `(0, 2i b₁ v₂)` (not `b₂`).
* **Some hypotheses are stronger than needed.** Lemma 5 only uses `A(∂D_{r₁}) ⊆ ∂D_{r₂}`.
  Lemma 6 does not need `D₂` to be bounded, nor the target lines to be distinct or exactly
  three: it is enough that `T` maps three distinct complex lines into some finite union of
  complex lines (`lemma6_abstract`). Theorem 2 only uses `κ = γ` (not tautness or `l = k = c`),
  and puts no size condition on `N`'s universal set.

## Other differences from the paper

* **Domains instead of manifolds.** Theorem 2 is stated for domains `M, N` in 2-dimensional
  complex normed spaces (which include `ℂ²`), as Corollary 3 needs. The paper's proof is local,
  so extending to manifolds is routine but needs Mathlib's manifold API.
* **Faces.** Instead of general affine faces of convex sets, the formalization uses *flat
  directions*: `v` is flat at a boundary point `q` if the segment `q + tv`, `|t| < ε`, stays on
  `{κ = 1}`. These are exactly the linear faces through `q`. `lemma7` is Lemma 7 in this
  language. `flatDirections_maxNorm_subset` covers boundary points where more than one functional
  is active.
* **Antiholomorphic** maps are those whose real derivative is anti-ℂ-linear at every point (for
  maps into `ℂⁿ`, the same as `f̄` being holomorphic).
* `sSup`/`sInf` in the definitions of the invariant metrics take Lean's default values on
  empty or unbounded sets. The proofs never use those values; they only use the identities
  provided by the Lempert property and the universal set.

## Axiom check

`AxiomCheck.lean` (run with `lake env lean AxiomCheck.lean`) prints, for each of
`lemma5`, `lemma6`, `lemma6_abstract`, `lemma7`, `isCLinear_or_isAntiCLinear_of_maxNorm`,
`lemma9`, `corollary10`, `corollary10_of_dense`, `theorem2`, `theorem2_general`, `corollary3`:

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. There is no `sorry`. Radó's theorem appears only as
a hypothesis in the statements, not as an axiom.

`lake build` prints harmless warnings suggesting that the files opt into Mathlib's new
`module` system; nothing else.

## License

Apache License 2.0 (the same license as Mathlib); see `LICENSE`.
